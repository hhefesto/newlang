# The proofs of LAWS.bend. Nothing here is trusted: `bend PROOF.bend`
# checks every def, and `--verdict` again with BendTT's kernel.

import Base
import ./Core.bend as C
import ./LAWS.bend as Laws

def Laws.fst_pair(a, b):
  match a b:
    case C.N{0n} C.N{n}:
      {==}
    case C.N{1n+p} C.N{n}:
      {==}
    case C.N{0n} C.P{x, y}:
      {==}
    case C.N{1n+p} C.P{x, y}:
      {==}
    case C.P{x, y} b:
      {==}

def Laws.snd_pair(a, b):
  match a b:
    case C.N{0n} C.N{n}:
      {==}
    case C.N{1n+p} C.N{n}:
      {==}
    case C.N{0n} C.P{x, y}:
      {==}
    case C.N{1n+p} C.P{x, y}:
      {==}
    case C.P{x, y} b:
      {==}

def Laws.nodes_pair(a, b):
  match a b:
    case C.N{0n} C.N{n}:
      {==}
    case C.N{1n+p} C.N{n}:
      {==}
    case C.N{0n} C.P{x, y}:
      {==}
    case C.N{1n+p} C.P{x, y}:
      {==}
    case C.P{x, y} b:
      {==}

def Laws.cat_id(f):
  match f:
    case C.Id{}:
      {==}
    case C.S{x, r}:
      %Laws.cat_id(r) : {C.S{x, C.cat(r, C.Id{})} == C.S{x, _} : C.Ch}
      {==}

def Laws.cat_assoc(f, g, h):
  match f:
    case C.Id{}:
      {==}
    case C.S{x, r}:
      %Laws.cat_assoc(r, g, h) : {C.S{x, C.cat(C.cat(r, g), h)} == C.S{x, _} : C.Ch}
      {==}

def Laws.run_then(f, g, x):
  {==}

def Laws.run_id(x):
  {==}

def Laws.run_pair(f, g, x):
  {==}

def Laws.repeat_zero(h, s):
  match h:
    case C.KZero{}:
      {==}
    case C.KFst{}:
      {==}
    case C.KSnd{}:
      {==}
    case C.KId{}:
      {==}
    case C.KPair{f, g}:
      {==}
    case C.KThen{f, g}:
      {==}
    case C.KRepeat{b}:
      {==}
    case C.KPrim{p}:
      {==}

def Laws.add_2_3():
  {==}

def Laws.monus_5_3():
  {==}

def Laws.mul_3_4():
  {==}

def Laws.lt_2_3():
  {==}

def Laws.eq_3_3():
  {==}

def Laws.divmod_7_2():
  {==}

def Laws.add_is_prim():
  {==}

def Laws.lt_is_prim():
  {==}

def Laws.divmod_is_prim():
  {==}
