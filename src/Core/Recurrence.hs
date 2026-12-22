{-# LANGUAGE ViewPatterns #-}
-- | Universal bounds for traversals. Work on the same Code that the
-- predictor translates, including its choice of arithmetic intrinsics.
module Core.Recurrence
  ( Formula(..), atSize, within, render, bounds, timeBound, timeLowerBound, select
  , upperUsage, upperUsageAt, lowerUsage
  , Contract, inferContract, cachedContract, contractBounds, boundsWith
  , Bounds, extractionEstimate, extractionOrder, paretoOrder
  ) where

import Control.Monad (unless)
import Control.Monad.Except (MonadError, catchError, liftEither, throwError)
import qualified Data.ByteString.Char8 as B
import Data.Function (on)
import Data.List (intercalate, minimumBy, nubBy, partition, sortOn, stripPrefix)
import Data.Maybe (listToMaybe)
import Data.Ord (comparing)
import Numeric.Natural (Natural)
import Text.Read (readMaybe)
import Core.Content
import Core.Cost (Model(..),modelName)
import Core.Library (Code(..), CodeF(..), CodePlan, Prim(..), compilePlan, memoPlan, planCode, planId, planOp)
import Core.LowerBound (timeLowerBound,lowerUsage)
import Core.Potential (Side(..), Destination(..), Transfer(..), transferPlan)
import Core.Report (Field(..),Usage(..))
import qualified Core.Symbolic as S
import Core.Term (Term)
import Core.Value (digits)

-- a + bD + cL + dLD where L is the whole boundary size and D = digits L.
data Formula = Formula !Natural !Natural !Natural !Natural deriving (Eq,Read,Show)

atSize :: Natural -> Formula -> Natural
atSize l (Formula a b c d) = a + b*w + l*(c+d*w)
  where w = digits l

-- Let x = D-2, y = L-3. Then 0 <= x <= y because increasing L by
-- one adds at most one digit. Compare in the basis 1, x, y-x, xy.
within :: Formula -> Formula -> Bool
within x y = and (zipWith (<=) (shift x) (shift y))
  where shift (Formula a b c d) = [a+2*b+3*c+6*d,b+c+5*d,c+2*d,d]

render :: Formula -> String
render (Formula 0 0 0 0) = "0"
render (Formula a b c d) = intercalate "+"
  [ (if n == 1 && suffix /= "" then "" else show n) ++ suffix
  | (n,suffix) <- [(a,""),(b,"D"),(c,"L"),(d,"LD")], n /= 0 ]

-- Constant and three nonnegative variables. Contracts use logical height,
-- outer spine length and descriptor magnitude. A whole-step analysis may
-- instead use state size, input size and initial descriptor magnitude.
data Line = Line !Natural !Natural !Natural !Natural deriving (Eq,Ord,Show,Read)

constant :: Natural -> Line
constant a = Line a 0 0 0

input, zero, unit :: Line
input = Line 0 1 0 0
zero = constant 0
unit = constant 1

add, cover :: Line -> Line -> Line
add (Line a b c d) (Line e f g h) = Line (a+e) (b+f) (c+g) (d+h)
cover (Line a b c d) (Line e f g h) = Line (max a e) (max b f) (max c g) (max d h)

scale :: Line -> Natural -> Line
scale (Line a b c d) k = Line (k*a) (k*b) (k*c) (k*d)

common :: Line -> (Natural,Natural)
common (Line a b c d) = (a,b+c+d)

substitute :: Line -> Line -> Line -> Line -> Line
substitute heightBound lengthBound magnitude (Line a b c d) =
  add (add (constant a) (scale heightBound b)) (add (scale lengthBound c) (scale magnitude d))

-- Logical structure is independent of predictor metadata. A leaf bounds
-- every spine in its value. A fork records both actual logical children,
-- even when the predictor has discarded their individual descriptions.
-- Pairs: both projections are numerals, as for a numeral itself or a
-- pair of numerals. Joining a stopped loop's numeral answer with a
-- running pair of numerals keeps that much. Numeral < Pairs < Arbitrary.
data Kind = Numeral | Pairs | Arbitrary deriving (Eq,Ord,Show,Read)
-- A leaf carries an all-spines bound and a possibly tighter outer length.
data Shape = Empty | Leaf Kind Line Line | Fork !Int Shape Shape deriving (Eq,Ord,Show,Read)

leaf :: Kind -> Line -> Shape
leaf k n = Leaf k n n

-- Repeatedly pairing a value with itself would otherwise make a join
-- visit exponentially many paths. Forget structure, keeping valid bounds.
fork :: Shape -> Shape -> Shape
fork a b
  | n <= 256 = Fork n a b
  | otherwise = Fork 3 (collapse a) (collapse b)
  where
    n = 1 + size a + size b
    size (Fork count _ _) = count
    size _ = 1
    collapse Empty = Empty
    collapse x = Leaf (kind x) (height x) (spine x)

kind :: Shape -> Kind
kind Empty = Numeral
kind (Leaf k _ _) = k
kind (Fork _ Empty r) | kind r == Numeral = Numeral
kind (Fork _ l r) | kind l == Numeral, kind r == Numeral = Pairs
kind Fork{} = Arbitrary

height, spine :: Shape -> Line
height Empty = zero
height (Leaf _ n _) = n
height (Fork _ l r) = cover (height l) (add unit (height r))
spine (Fork _ _ r) = add unit (spine r)
spine (Leaf _ _ n) = n
spine Empty = zero

first, second :: Shape -> Shape
first (Fork _ l _) = l
first (Leaf Numeral _ _) = Empty
first (Leaf Pairs h _) = leaf Numeral h
first (Leaf Arbitrary h _) = leaf Arbitrary h
first Empty = Empty
second (Fork _ _ r) = r
second (Leaf Pairs h n) = Leaf Numeral h n
second x = x

join :: Shape -> Shape -> Shape
join Empty Empty = Empty
join (Fork _ a b) (Fork _ c d) = fork (join a c) (join b d)
join x y = Leaf k (cover (height x) (height y)) (cover (spine x) (spine y))
  where k = max (kind x) (kind y)

-- A loop retains the common tuple prefix and any proven zero or numeral
-- fields. Use a fresh variable for the maximum height across its leaves.
rebase :: Line -> Shape -> Shape
rebase _ Empty = Empty
rebase n (Leaf k _ _) = leaf k n
rebase n (Fork count a b) = Fork count (rebase n a) (rebase n b)

-- Ignore only tuple nodes known to survive the loop. If a field lost
-- its own structure during closure, include that entire initial value.
fields :: Shape -> Shape -> Line
fields (Fork _ a b) (Fork _ l r) = cover (fields a l) (fields b r)
fields _ v = height v

-- Ordinary charges + wide charges times B + square charges times B*B.
-- B bounds the digits of
-- every intermediate magnitude and is fixed only after composition.
-- Square charges come from intrinsics whose digits price multiplies
-- the widths of both arguments (divmod); a+bD+cL+dLD cannot hold them.
data Charge = Charge !Line !Line !Line deriving (Show,Read)

data Summary = Summary
  { shape :: Shape, result :: !Line, peak :: !Line
  , work :: !Charge, allocation :: !Charge, uses :: [String] }

free, tick, wide, square :: Charge
free = Charge zero zero zero
tick = Charge unit zero zero
wide = Charge zero unit zero
square = Charge zero zero unit

infixl 6 <+>
(<+>) :: Charge -> Charge -> Charge
Charge a b e <+> Charge c d f = Charge (add a c) (add b d) (add e f)

identity :: Shape -> Line -> Summary
identity x m = Summary x m m free free []

-- All summaries in a sequence use the same size variable.
thenRun :: Summary -> Summary -> Summary
thenRun p q = q {peak = cover (peak p) (peak q),
                 work = work p <+> work q, allocation = allocation p <+> allocation q,
                 uses = uses p ++ uses q}

alternative :: Summary -> Summary -> Summary
alternative p q =
  let larger (Charge a b e) (Charge c d f) = Charge (cover a c) (cover b d) (cover e f)
  in Summary (join (shape p) (shape q)) (cover (result p) (result q))
       (cover (peak p) (peak q)) (larger (work p) (work q)) (larger (allocation p) (allocation q))
       (uses p ++ uses q)

-- A bounded right spine limits ordinary-prefix work. With a bounded
-- numeral on the left and a numeral accumulator on the right, addition
-- instead reads and produces at most B digits, regardless of spine length.
arithmetic :: Prim -> Shape -> Line -> Either String Summary
arithmetic p x m =
  let a = first x
      b = second x
      priced y out cost cells = Right (Summary y out (cover m out) (tick <+> cost <+> cells) cells [])
      fixed k = Charge (constant k) zero zero
      boolean k = priced (leaf Numeral unit) unit (fixed k) tick
      plusK n k = add n (constant k)
  in case (p,common (spine b)) of
    (PAdd,(k,0)) -> priced (Leaf (if kind a == Pairs && k > 0 then Arbitrary else kind a) (plusK (height a) k) (plusK (spine a) k)) (plusK m k)
                              (fixed k) (fixed k <+> wide)
    (PAdd,_) | (k,0) <- common (spine a), kind a == Numeral, kind b == Numeral ->
      priced (leaf Numeral (plusK (spine b) k)) (plusK m k) wide wide
    (PMonus,(k,0)) -> priced (Leaf (kind a) (height a) (spine a)) m (fixed (2*k)) wide
    (PLt,(k,0)) -> boolean k
    (PEq,(k,0)) -> boolean k
    -- Two numerals. The digits model keeps every zero-headed spine as a
    -- machine numeral (Cost.mkPair), so reading either costs at most B,
    -- and so does writing a result no larger than the magnitude bound,
    -- which covers numeral values. These need no bound on the spines.
    _ | kind a == Numeral, kind b == Numeral -> case p of
      -- w(b), plus the digits of the sum.
      PAdd -> priced (leaf Numeral (add (spine a) (spine b))) (add m (spine a)) wide wide
      -- w(b), plus the digits of the difference.
      PMonus -> priced (leaf Numeral (spine a)) m wide wide
      PLt -> priced (leaf Numeral unit) unit wide tick
      PEq -> priced (leaf Numeral unit) unit wide tick
      -- (a div b, a mod b), or (0, a) when b = 0: both parts at most a.
      -- w1(a)*w(b) <= B*B + B, or min(w(a),w(b)) <= B, to compute; the
      -- quotient, the remainder and the pair cell, at most 3B + 1, to
      -- write.
      PDivmod -> priced (fork (leaf Numeral (spine a)) (leaf Numeral (spine a))) (plusK m 1)
                   (square <+> wide) (tick <+> wide <+> wide <+> wide)
      PMul -> Left "multiplication without a supported spine bound"
    -- Any trees. w(v) counts the pairs on v's spine plus the digits of
    -- its terminal numeral, so w(b) <= spine b + B. add prepends spine b
    -- zero heads to a, one cell each unless a is a numeral (then the
    -- digits of the sum); monus walks at most spine b pairs of a.
    (PAdd,_) -> priced (Leaf (if kind a == Numeral then Numeral else Arbitrary)
                          (add (height a) (spine b)) (add (spine a) (spine b)))
                  (add m (spine b)) (Charge (spine b) unit zero) (Charge (spine b) unit zero)
    (PMonus,_) -> priced (Leaf (kind a) (height a) (spine a)) m
                    (Charge (scale (spine b) 2) (constant 2) zero) wide
    (PLt,_) -> priced (leaf Numeral unit) unit (Charge (spine b) unit zero) tick
    (PEq,_) -> priced (leaf Numeral unit) unit (Charge (spine b) unit zero) tick
    _ -> Left "arithmetic without a supported spine bound"

-- A contract is opaque. The complete compiled specialization, including
-- the unwind loop, must match before any of its guarantees are used.
data Seed = Argument | WithZero deriving Eq
data Contract = Contract Model Seed [CodePlan] Summary
type Contracts = [(String,Contract)]

-- Keep published contract charges and plan ranking stable. Admission
-- analyzes the complete step and can refine individual predictor prices.
data Analysis = Universal Contracts | Admission

-- Lowering supplies fuel from the same argument used to initialize
-- the payload. Recover the argument only when both copies agree.
entryArgument :: CodePlan -> Maybe (CodePlan,Seed)
entryArgument entry
  | Both fuel seed <- planOp entry
  , Both (planOp -> Constant) arg <- planOp fuel =
      case planOp seed of
        _ | planId seed == planId arg -> Just (arg,Argument)
        Both a (planOp -> Constant) | planId a == planId arg -> Just (arg,WithZero)
        _ -> Nothing
  | otherwise = Nothing

inferContract :: Model -> Term -> Either String Contract
inferContract model term = do
  (attach,proof) <- standalone model term
  attach <$> proof

-- Always recover the matching instructions from the current specialization.
-- The second component is lazy so a hit skips the standalone proof.
standalone :: Model -> Term -> Either String (Summary -> Contract,Either String Summary)
standalone model term
  | Sequence (entry:body@(loop:_)) <- planOp code
  , Trip{} <- planOp loop
  , Just (arg,seed) <- entryArgument entry
  , Sequence [] <- planOp arg =
      Right (Contract model seed body, summarize (Universal []) code
        (Leaf Arbitrary input (Line 0 0 1 0)) (Line 0 0 0 1))
  | otherwise = Left "expected a standalone unary spine traversal"
  where code = compilePlan (model == Digits) term

-- | Persist only successful open summaries in a trusted store. The
-- standalone proof has no callees. Names, caller ceilings and the final
-- digit-width substitution must never become part of this summary.
-- Bump the version for any change to pricing, instruction selection,
-- recurrence rules, summary representation or interpretation.
cachedContract :: FilePath -> Model -> Term -> IO (Either String Contract,Bool)
cachedContract dir model term = case standalone model term of
  Left reason -> pure (Left reason,False)
  Right (attach,proof) -> do
    source <- storeTerm dir term
    let key = artifactKey (B.pack ("contract/2/" ++ modelName model)) [source]
    record <- loadArtifact dir key
    case record >>= readMaybe . B.unpack of
      Just (x,m,h,t,a) -> pure (Right (attach (Summary x m h t a [])),True)
      Nothing -> case proof of
        Left reason -> pure (Left reason,False)
        Right s -> do
          let payload = (shape s,result s,peak s,work s,allocation s)
          storeArtifact dir key (B.pack (show payload))
          pure (Right (attach s),False)

-- For display only. Composition uses the open charges below, so all
-- callees share the caller's bound on intermediate digit widths.
contractBounds :: Contract -> [(Field,Formula)]
contractBounds (Contract _ _ _ s) = either (const []) id (finish s)

matchCall :: Contracts -> [CodePlan] -> Maybe (String,CodePlan,Summary,[CodePlan])
matchCall [] _ = Nothing
matchCall env (entry:cs) = do
  (arg,template) <- entryArgument entry
  listToMaybe [(name,arg,s,rest) | (name,Contract _ start body s) <- env,
                start == template, Just rest <- [stripPrefix body cs]]
matchCall _ [] = Nothing

-- Instantiate the argument's logical height separately from its
-- descriptor magnitude. The latter may include inherited parent width.
-- The two argument evaluations replace two free identities in the entry.
applyContract :: String -> Summary -> Summary -> Summary
applyContract name arg s =
  let sub = substitute (height (shape arg)) (spine (shape arg)) (result arg)
      value Empty = Empty
      value (Leaf k h n) = Leaf k (sub h) (sub n)
      value (Fork count a b) = Fork count (value a) (value b)
      cost (Charge a b c) = Charge (sub a) (sub b) (sub c)
  in thenRun (thenRun arg arg)
       (Summary (value (shape s)) (sub (result s)) (sub (peak s))
                (cost (work s)) (cost (allocation s)) [name])

-- CostProgram.price examines the first two heads. A known nonzero
-- head in either position rules out a numeral charge. A zero tail
-- leaves at most the one-digit numeral 1.
zeroPrice :: Shape -> Bool
zeroPrice Empty = True
zeroPrice (Fork _ Fork{} _) = True
zeroPrice (Fork _ _ (Fork _ Fork{} _)) = True
zeroPrice _ = False

-- Construction and KSnd cost at least one, even when the split inside
-- a conditional could be free.
cellCharge :: Analysis -> Shape -> Charge
cellCharge Admission v | zeroPrice v = tick
cellCharge Admission (Fork _ _ Empty) = tick
cellCharge _ _ = wide

splitCharge :: Analysis -> Shape -> Charge
splitCharge Admission x | zeroPrice (second x) = free
splitCharge env x = cellCharge env (second x)

-- One table per analysis mode and contract environment. An instruction
-- sees the logical shape and inherited descriptor magnitude independently.
-- Cache its local charges only. Each use still contributes to its caller.
summarize :: Analysis -> CodePlan -> Shape -> Line -> Either String Summary
summarize env root x m = memoPlan visit (\go -> go root (x,m))
  where
    visit query op (value,width) = instruction env go op value width
      where go c y n = query c (y,n)

type Summarize m = CodePlan -> Shape -> Line -> m Summary

instruction :: MonadError String m => Analysis -> Summarize m -> CodeF CodePlan
            -> Shape -> Line -> m Summary
instruction _ _ Constant _ m = pure (Summary Empty zero m tick free [])
instruction _ _ First x m = pure (identity (first x) m) {work = tick}
instruction env _ Second x m = case first x of
  Fork{} -> pure (identity (second x) m) {work = tick}
  _ -> let cost = cellCharge env (second x)
       in pure (identity (second x) m) {work = cost, allocation = cost}
instruction env go (Both f g) x m = do
  a <- go f x m
  b <- go g x m
  let out = cover (result a) (add unit (result b))
      value = fork (shape a) (shape b)
      cells = case shape a of Fork{} -> tick; _ -> cellCharge env value
  pure (Summary value out (cover out (cover (peak a) (peak b)))
          (work a <+> work b <+> cells) (allocation a <+> allocation b <+> cells)
          (uses a ++ uses b))
instruction env go (Sequence cs) x m = run cs (identity x m)
  where
    run [] acc = pure acc
    run codes acc | Universal contracts <- env, Just (name,arg,s,rest) <- matchCall contracts codes = do
      a <- go arg (shape acc) (result acc)
      run rest (thenRun acc (applyContract name a s))
    -- The transfer proof belongs to this entry and loop together. Only
    -- the body can share summaries with a loop reached by another entry.
    run (entry : (planOp -> Trip h) : rest) acc
      | Just proof <- transferPlan entry (planCode h) = do
          start <- advance entry acc
          loop <- traversal go (Just proof) h (shape start) (result start)
          run rest (thenRun start loop)
    -- Keep the branch flag correlated with the payload through the
    -- second test. Joining earlier can put a frame in the result slot.
    run ((planOp -> Trip h) : t : rest) acc
      | KPair KZero _ <- planCode h, KRepeat (KPair KZero _) <- planCode t = do
          paths <- once env go h (shape acc) (result acc) (advance t)
          run rest (thenRun acc paths)
    run (c:rest) acc = advance c acc >>= run rest
    advance c acc = thenRun acc <$> go c (shape acc) (result acc)
instruction _ _ (Primitive p) x m = liftEither (arithmetic p x m)
instruction env go (Trip h) x m
  | KPair KZero _ <- planCode h = once env go h x m pure
  | otherwise = traversal go Nothing h x m

-- An explicit stop flag allows at most one trip. With nonempty fuel
-- the first split is free. The body result can still cost B to split.
once :: Monad m => Analysis -> Summarize m -> CodePlan -> Shape -> Line
     -> (Summary -> m Summary) -> m Summary
once env go h x m continue = case first x of
  Empty -> continue skip
  Fork{} -> step
  Leaf{} -> alternative <$> continue skip <*> step
  where
    skip = let cost = splitCharge env x
           in Summary (second x) m m (tick <+> cost) cost []
    step = do
      s <- go h (second x) m
      let cost = splitCharge env (shape s)
      continue s {shape = second (shape s),work = tick <+> work s <+> cost,
                  allocation = allocation s <+> cost}

-- Only constrain the accumulator's outer length. A single element
-- may itself contain a much longer spine. Keep one entire upper bound
-- since taking coefficientwise minima need not be sound.
transferResult :: Transfer -> Shape -> Shape -> Shape
transferResult proof (Fork _ a b) out =
  let p = add (spine a) (spine b)
      rank n = let (c,d) = common n in (d,c)
      limit (Leaf k h n) | rank p < rank n = Leaf k h p
      limit other = other
      place OnLeft = fork (limit (first out)) Empty
      place OnRight = fork Empty (limit (second out))
  in case proof of
    Counted OnLeft -> place OnRight
    Counted OnRight -> place OnLeft
    Guarded _ Whole -> limit out
    Guarded _ (InField side) -> place side
transferResult _ _ out = out

traversal :: MonadError String m => Summarize m -> Maybe Transfer -> CodePlan
          -> Shape -> Line -> m Summary
traversal go proof body x m =
  symbolicTraversal go proof body x m `catchError` \why ->
    case concrete x m of
      Just (seed,trips) -> numericTraversal go proof body seed trips m
      Nothing -> throwError why

-- A loop whose seed and trip count are known numbers (the magnitude
-- may still be symbolic) arises when a record's two node counts are
-- substituted before the analysis (upperUsageAt).
concrete :: Shape -> Line -> Maybe (Shape,Natural)
concrete x _ = do
  let known l = case l of Line a 0 0 0 -> Just a; _ -> Nothing
      lines' Empty = []
      lines' (Leaf _ h n) = [h,n]
      lines' (Fork _ a b) = lines' a ++ lines' b
  trips <- known (spine (first x))
  mapM_ known (lines' (second x))
  pure (second x,trips)

-- Cap on the trips counted one at a time. A loop that reaches neither
-- its trip count nor a fixed point within it stays unproved.
numericLimit :: Natural
numericLimit = 20000

-- Two numeric loop rules, for loops whose trip count and seed are known
-- numbers. That happens once a record's two node counts replace the
-- size variables before the analysis (upperUsageAt); the magnitude may
-- still be symbolic. Both rules lean on what the symbolic rule above
-- assumes too: the analysis of a body is monotone in the shape and the
-- magnitude it is given, and joining covers every earlier exit.
--
-- The symbolic rule gives every leaf of the loop state and the magnitude
-- one variable v, so a field that grows by another field's height each
-- trip (a sum into an accumulator) looks like v -> 2v and is refused.
--
-- 1. Grouped. Give the leaves of the stable state shape two variables
--    instead of one (all leaves together, or one leaf apart: each is
--    tried), and the magnitude a third, z. One symbolic analysis of the
--    body says how each group's height, the magnitude and the trip's
--    charges depend on them. Heights must not depend on z, and the
--    magnitude at most once (coefficient <= 1), so with the result
--    g + x*b + y*c + k*z, k <= 1, a trip adds at most g + x*b + y*c + 1
--    to it. The rest are numbers: iterate
--
--      u(0) = seed, u(t+1) = max u(t) (heights of the body at u(t))
--
--    which bounds the state after t or fewer trips. Trip t is charged
--    the body's charges at u(t) and the magnitude so far. A fixed point
--    prices the remaining trips at once.
--
-- 2. Invariant. When the body cannot be analysed symbolically (a nested
--    loop then has symbolic trips), look for numbers U, one per leaf,
--    with the seed <= U and the body's heights at U again <= U, widening
--    U a few times. Then every trip runs on a state <= U, and the body
--    is analysed once, at U, with only the magnitude symbolic.
numericTraversal :: MonadError String m => Summarize m -> Maybe Transfer -> CodePlan
                 -> Shape -> Natural -> Line -> m Summary
numericTraversal go proof body seed trips m0 = do
  let close template = do
        h <- go body template input
        let next = rebase input (join template (second (shape h)))
        if next == template then pure template else close next
      fallback why = invariant (start (rebase zero seed)) (4::Int) `catchError` \_ -> throwError why
  closed <- (Right <$> close (rebase input seed)) `catchError` (pure . Left)
  case closed of
    Left why -> fallback why
    Right structure -> do
      let n = leafCount structure
          groupings = replicate n False : [[j == k | j <- [0..n-1]] | n > 1, k <- [0..n-1]]
          attempt g = (Right <$> grouped structure g) `catchError` (pure . Left)
      tries <- mapM attempt groupings
      case [s | Right s <- tries] of
        [] -> fallback (head ([e | Left e <- tries] ++ ["no grouping"]))
        ss -> pure (minimumBy (comparing price) ss)
  where
    price s = let Charge (Line f _ _ _) (Line w _ _ _) (Line q _ _ _) = work s
                  Line p _ _ _ = peak s
                  b = digits p
              in f + w * b + q * b * b
    zvar = Line 0 0 0 1
    -- Leaves at their seed heights, as numbers.
    start structure = (structure,map number (heightsAt structure seed))
    number (Line a _ _ _) = a
    overhead = wide <+> tick
    ending = case proof of
      Just Guarded{} -> (free,free)
      _ -> (tick <+> wide <+> wide,wide <+> wide)
    finish' structure leaves m high time cells =
      let final = assign (map constant leaves) structure
          out = maybe final (\p -> transferResult p seed final) proof
          (endTime,endCells) = ending
      in Summary out m (cover high m) (endTime <+> time) (endCells <+> cells) []
    magnitudeOnly l@(Line _ x y _) = if x == 0 && y == 0 then pure l
      else throwError "magnitude feeds a height under the numeric rule"
    grouped structure g = do
      let var apart = if apart then Line 0 1 0 0 else Line 0 0 1 0
          template = assign (map var g) structure
      h <- go body template zvar
      let out = second (shape h)
      unless (rebase zero (join template out) == rebase zero structure)
        (throwError "loop state changes shape under the numeric rule")
      let heights = heightsAt structure out
      unless (all (\(Line _ _ _ z) -> z == 0) heights)
        (throwError "height depends on magnitude under the numeric rule")
      let Line g0 gx gy gz = result h
      unless (gz <= 1) (throwError "loop body may grow magnitude multiplicatively")
      let members apart = [l | (a,l) <- zip g heights, a == apart]
          ev (b,c) (Line a x y _) = a + x*b + y*c
          zOf (Line _ _ _ z) = z
          seeds = start structure
          group apart = maximum (0 : [v | (a,v) <- zip g (snd seeds), a == apart])
          next u@(b,c) = ( max b (maximum (0 : map (ev u) (members True)))
                         , max c (maximum (0 : map (ev u) (members False))) )
          grow u = ev u (Line g0 gx gy 0) + 1
          -- A charge at u, with the magnitude m0 + extra: its numeric part.
          at u extra l = ev u l + zOf l * extra
          tripTime u e = let Charge f w q = work h in (at u e f + 2,at u e w + 1,at u e q)
          tripCells u e = let Charge f w q = allocation h in (at u e f + 1,at u e w + 1,at u e q)
          -- Strict: a long loop must not pile up sums still to be done.
          plus (a,b,c) (d,e,f) = let !x = a+d; !y = b+e; !z = c+f in (x,y,z)
          times k (a,b,c) = (k*a,k*b,k*c)
          loop !t u@(!_,!_) !extra time@(!_,!_,!_) cells@(!_,!_,!_) !high
            | t == trips = pure (u,extra,time,cells,high)
            | t >= numericLimit = throwError "loop exceeds the numeric trip limit"
            | otherwise =
                let u' = next u
                    high' = max high (at u extra (peak h))
                in if u' == u
                     then let k = trips - t
                              d = grow u
                              -- extra grows by d each remaining trip; charges
                              -- by zOf * d: price all of them at the last one.
                              last' = extra + k*d
                          in pure (u,last',time `plus` times k (tripTime u last'),
                                   cells `plus` times k (tripCells u last'),
                                   max high' (at u last' (peak h)))
                     else loop (t+1) u' (extra + grow u) (time `plus` tripTime u extra)
                            (cells `plus` tripCells u extra) high'
      ((b,c),extra,(tf,tw,tq),(cf,cw,cq),high) <- loop 0 (group True,group False) 0 (0,0,0) (0,0,0) 0
      -- The charges' terms in m0 itself, the same on every trip.
      let Charge wf ww wq = work h
          Charge af aw aq = allocation h
          withM k = scale m0 (k*trips)
          part n l = add (constant n) (withM (zOf l))
          time = Charge (part tf wf) (part tw ww) (part tq wq)
          cells = Charge (part cf af) (part cw aw) (part cq aq)
          m = add m0 (constant extra)
          high' = add (constant high) (scale m0 (zOf (peak h)))
      pure (finish' structure [if a then b else c | a <- g] m high' time cells) {uses = uses h}
    invariant (structure,leaves) rounds = do
      let template = assign (map constant leaves) structure
      h <- go body template zvar
      let out = second (shape h)
          joined = join template out
      bounds' <- mapM magnitudeOnly (heightsAt structure out)
      let wanted = zipWith max leaves (map number bounds')
          dependsOnZ = any (\(Line _ _ _ z) -> z /= 0) bounds'
      if dependsOnZ
        then throwError "height depends on magnitude under the numeric rule"
        else if rebase zero joined /= rebase zero structure
          then do
            -- A coarser shape: start again from the join.
            let coarser = rebase zero joined
            hs <- mapM magnitudeOnly (heightsAt coarser joined)
            if rounds <= 0 || any (\(Line _ _ _ z) -> z /= 0) hs
              then throwError "loop state changes shape under the numeric rule"
              else invariant (coarser,map number hs) (rounds - 1)
        else if wanted /= leaves
          then if rounds <= 0 then throwError "no numeric loop invariant"
               else invariant (structure,wanted) (rounds - 1)
          else do
            let Line g0 _ _ gz = result h
            unless (gz <= 1) (throwError "loop body may grow magnitude multiplicatively")
            let m = add m0 (constant (trips * (g0 + 1)))
                sub = substitute zero zero m
                times k (Charge a b q) = Charge (scale a k) (scale b k) (scale q k)
                Charge wf ww wq = work h
                Charge af aw aq = allocation h
                time = times trips (tick <+> Charge (sub wf) (sub ww) (sub wq) <+> overhead)
                cells = times trips (Charge (sub af) (sub aw) (sub aq) <+> overhead)
            pure (finish' structure leaves m (sub (peak h)) time cells) {uses = uses h}

-- Leaves in order, and each leaf's line. The bounds of another shape at
-- the leaves' positions, taking a whole subtree's height at a leaf.
leafCount :: Shape -> Int
leafCount Empty = 0
leafCount Leaf{} = 1
leafCount (Fork _ a b) = leafCount a + leafCount b

assign :: [Line] -> Shape -> Shape
assign ls s = fst (go' ls s)
  where
    go' xs Empty = (Empty,xs)
    go' (x:xs) (Leaf k _ _) = (leaf k x,xs)
    go' [] (Leaf k h n) = (Leaf k h n,[])
    go' xs (Fork count a b) =
      let (a',xs') = go' xs a
          (b',xs'') = go' xs' b
      in (Fork count a' b',xs'')

heightsAt :: Shape -> Shape -> [Line]
heightsAt Empty _ = []
heightsAt Leaf{} y = [height y]
heightsAt (Fork _ a b) y = heightsAt a (first y) ++ heightsAt b (second y)

symbolicTraversal :: MonadError String m => Summarize m -> Maybe Transfer -> CodePlan
                  -> Shape -> Line -> m Summary
symbolicTraversal go proof body x m = do
  let seed = second x
      trips = spine (first x)
      -- Each retry drops a fork, a known zero or a numeral fact. The
      -- stable shape covers both zero trips and all body exits.
      close template = do
        h <- go body template input
        let joined = join template (second (shape h))
            next = rebase input joined
        if next == template then pure (h,joined) else close next
  (h,inv) <- close (rebase input seed)
  let (g,k) = common (result h)
      (delta,slope) = common (fields inv inv)
  unless (k <= 1 && slope <= 1) (throwError "loop body may grow magnitude multiplicatively")
  -- Only payload fields persist. Tuple wrappers and the control flag
  -- do not add to the logical spine growth on each trip.
  let generic = rebase (add (fields inv seed) (scale trips delta)) inv
      out = maybe generic (\p -> transferResult p seed generic) proof
      repeatCharge (Charge x y z) | (a,0) <- common x, (b,0) <- common y, (c,0) <- common z =
        pure (Charge (scale trips a) (scale trips b) (scale trips c))
      repeatCharge _ = throwError "nested traversal has size-dependent work per trip"
      -- Positive fuel and a continue flag make both payload splits
      -- free. Dropping fuel costs at most B. Rebuilding costs one
      -- unless this was the last node. A stop costs only its split.
      overhead = wide <+> tick
  time <- repeatCharge (tick <+> work h <+> overhead)
  cells <- repeatCharge (allocation h <+> overhead)
  -- Descriptor widths can still inherit the whole pair after a trim.
  let final = add m (scale trips (g+1))
      high = cover final (substitute final final final (peak h))
      -- Pay once for a potentially compressed last rebuild and the
      -- empty-fuel test and split. A guarded transfer stops before both.
      (endTime,endCells) = case proof of
        Just Guarded{} -> (free,free)
        _ -> (tick <+> wide <+> wide,wide <+> wide)
  pure (Summary out final high (endTime <+> time) (endCells <+> cells) (uses h))

-- For L >= 3, a+bL <= qL where q = b+ceil(a/3).
-- Therefore digits(a+bL) <= D + ceil(log2 q).
-- A square charge (B*B) has no such form.
finish :: Summary -> Either String [(Field,Formula)]
finish s =
  let (a,b) = common (peak s)
      q = max 1 (b + (a+2) `div` 3)
      extra = digits (q-1)
      price (Charge x y _) =
        let (u,v) = common x
            (w,z) = common y
        in Formula (u+w*extra) w (v+z*extra) z
      squared (Charge _ _ sq) = sq /= zero
      cells = price (allocation s)
  in if squared (work s) || squared (allocation s)
       then Left "a charge in the square of the digits has no a+bD+cL+dLD form"
       else Right [(Time,price (work s)),(Space,cells),(Allocation,cells)]

-- Retain the more precise analysis of bounded computations. The
-- recurrence fallback bounds extra live space by total allocation.
bounds :: Model -> Term -> Either String [(Field,Formula)]
bounds model term = boundsFor model term (compilePlan (model == Digits) term)

boundsFor :: Model -> Term -> CodePlan -> Either String Bounds
boundsFor model term plan = case S.bounds model term of
  Right fs -> Right [(f,Formula a b 0 0) | (f,S.Affine a b) <- fs]
  Left reason -> case summarize (Universal []) plan (leaf Arbitrary input) input of
    Left why -> Left (reason ++ ", " ++ why)
    Right s -> finish s

-- A caller deciding one record knows both node counts. Keep them separate
-- in loop trip counts, while descriptions still inherit the full width.
-- Prepare the proof once. Only linear arithmetic and digit counts depend
-- on the record. Either analysis may succeed without the other.
timeBound :: Model -> Term -> Maybe (Natural -> Natural -> Natural)
timeBound model term = (\f s i -> timeUnits (f s i)) <$> upperUsage model term

-- Space is additional to the inherited reserve. The recurrence charges
-- cumulative allocation, which also covers peak fresh storage.
upperUsage :: Model -> Term -> Maybe (Natural -> Natural -> Usage)
upperUsage model term =
  let stateSize = Line 0 1 0 0
      inputSize = Line 0 0 1 0
      magnitude = Line 0 0 0 1
      fieldsOf k = fork (leaf k stateSize) (leaf k inputSize)
      boundary = fork (fieldsOf Numeral) (fieldsOf Arbitrary)
      plan = compilePlan (model == Digits) term
      precise = summarize Admission plan boundary magnitude
      general = do
        fs <- either (const Nothing) Just (boundsFor model term plan)
        t <- lookup Time fs
        s <- lookup Space fs
        a <- lookup Allocation fs
        pure $ \ns ni -> let at = atSize (size ns ni) in Usage (at t) (at s) (at a)
      size s i = 2*(s+i)+3
      price r s i =
        let at (Line a b c d) = a + b*s + c*i + d*size s i
            width = digits (at (peak r))
            cost (Charge fixed w sq) = at fixed + at w * width + at sq * width * width
            cells = cost (allocation r)
        in Usage (cost (work r)) cells cells
      tighter (Usage t s a) (Usage u p b) = Usage (min t u) (min s p) (min a b)
  in case precise of
    Left _ -> general
    Right r -> case general of
      Nothing -> Just (price r)
      Just f -> Just (\s i -> tighter (f s i) (price r s i))

-- | Like upperUsage, and where that has no bound, analyse the step once
-- more for each record, with its two node counts as numbers. Loops then
-- have numeric seeds and trip counts, and the numeric loop rule
-- (numericTraversal) can bound loops the symbolic rule refuses: a sum
-- into an accumulator, Euclid's remainders. The bound is again an upper
-- bound on every input with at most these node counts, since each rule
-- is monotone in the sizes. Nothing means no record can be certified;
-- a record whose analysis fails gets Nothing.
upperUsageAt :: Model -> Term -> Maybe (Natural -> Natural -> Maybe Usage)
upperUsageAt model term = case upperUsage model term of
  Just f -> Just (\s i -> Just (f s i))
  Nothing -> Just numeric
  where
    plan = compilePlan (model == Digits) term
    size s i = 2*(s+i)+3
    numeric s i =
      let fieldsOf k = fork (leaf k (constant s)) (leaf k (constant i))
          boundary = fork (fieldsOf Numeral) (fieldsOf Arbitrary)
          price r =
            let at (Line a _ _ _) = a
                width = digits (at (peak r))
                cost (Charge fixed w sq) = at fixed + at w * width + at sq * width * width
                cells = cost (allocation r)
            in Usage (cost (work r)) cells cells
      in either (const Nothing) (Just . price)
           (summarize Admission plan boundary (constant (size s i)))

analyze :: Model -> Contracts -> CodePlan -> Either String Summary
analyze model contracts =
  let env = [(name,c) | (name,c@(Contract m _ _ _)) <- contracts, m == model]
  in \plan -> summarize (Universal env) plan (leaf Arbitrary input) input

-- Try composition before expanding the whole cost program. A contract
-- can lose caller-specific facts, so retain the ordinary proof fallback.
boundsWith :: Model -> Contracts -> Term -> Either String ([(Field,Formula)],[String])
boundsWith model contracts term = case analyze model contracts plan of
  Right s | not (null (uses s)), Right fs <- finish s -> Right (fs,uses s)
  _ -> (,[]) <$> boundsFor model term plan
  where plan = compilePlan (model == Digits) term

type Bounds = [(Field,Formula)]
type Growth = (Natural,Natural,Natural,Natural)

coefficients :: Formula -> Growth
coefficients (Formula a b c d) = (d,c,b,a)

growth :: Bounds -> [Growth]
growth bs = [coefficients f | field <- [Time,Space,Allocation], Just f <- [lookup field bs]]

fits :: Bounds -> Bounds -> Bool
fits caps bs = all (\(field,limit) -> maybe False (`within` limit) (lookup field bs)) caps

-- Order whole callers without building predictors. The final analysis
-- can still succeed for unknown or over-budget estimates.
extractionEstimate :: Model -> Contracts -> Term -> Either String Bounds
extractionEstimate model contracts = (>>= finish) . analyze model contracts . compilePlan (model == Digits)

extractionOrder :: Model -> Contracts -> Bounds -> [(Term,a)] -> [a]
extractionOrder model contracts caps callers =
  paretoOrder caps [(extractionEstimate model contracts term,x) | (term,x) <- callers]

-- Estimates have the same three fields and arrive in size order.
-- Retain one representative per nondominated profile first, followed
-- by the remaining implementations as backups for later expansions.
paretoOrder :: Bounds -> [(Either String Bounds,a)] -> [a]
paretoOrder caps estimates = prioritize feasible ++ unknown ++ prioritize over
  where
    unknown = [x | (Left _,x) <- estimates]
    (feasible,over) = partition (fits caps . fst) [(bs,x) | (Right bs,x) <- estimates]
    prioritize xs =
      let (front,backups) = sweep [] (sortOn (growth . fst) xs)
      in map snd (spread front ++ backups)

    -- A strict improvement under 'within' sorts earlier by growth.
    -- Compare against the actual formulas, since bounds can cross.
    sweep _ [] = ([],[])
    sweep seen (entry@(bs,_):rest)
      | any (fits bs) seen = let (fs,bs') = sweep seen rest in (fs,entry:bs')
      | otherwise = let (fs,bs') = sweep (bs:seen) rest in (entry:fs,bs')

    -- A narrow beam gets the time leader, then the space and allocation
    -- leaders if distinct. Break ties by growth, then original size order.
    spread [] = []
    spread front =
      let best field = minimumBy (comparing (fmap coefficients . lookup field . fst)) front
      in nubBy ((==) `on` fst) (map best [Time,Space,Allocation] ++ front)

select :: [(Field,Formula)] -> [Either String [(Field,Formula)]] -> Maybe Int
select caps results =
  let feasible = [(i,bs) | (i,Right bs) <- zip [0..] results, fits caps bs]
  in case feasible of
       [] -> Nothing
       _ -> Just (fst (minimumBy (comparing (growth . snd)) feasible))
