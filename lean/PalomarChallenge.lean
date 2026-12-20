/-
  PalomarChallenge.lean
  Statement-only target file for the standalone zero-Mathlib Lean 4.35.0
  formalization of exact Boolean Möbius degree extrapolation, GCD row
  tightening, and packed-limb integer Farkas refutation soundness for C_37a
  (degree–sensitivity frontier).

  This file contains deliberate `by sorry` proof placeholders for the 16
  compared theorem statements. The zero-`sorry`, zero-`native_decide`,
  zero-warning, clean-build proofs live strictly in `PalomarSolution.lean`
  (zero external imports, standard kernel axioms only).
-/
module

@[expose] public section

/-
  R4C37a.MobiusAndFarkas — statement declarations extracted from the zero-Mathlib
  Lean 4.35.0 core engine (proofs supplied in `PalomarSolution.lean`, with ZERO
  floats, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide` in `PalomarSolution.lean`).

  Declares:
  1. `binom_mobius_id` & `degree_mobius_extrapolation` :
     For ANY `n ≤ 14`, `d ≤ 5`, ANY integer-valued function `f : Nat → Int` with
     integer multilinear coefficients of degree `≤ d` (`HasDegreeLe n d f`), and
     ANY mask `y < 2 ^ n` of Hamming weight `w = popcountN n y > d`,
       `mobiusEval n d y f = ∑_{T ⊆ y, |T| ≤ d} (-1)^(d - |T|) * C(w - |T| - 1, d - |T|) * f(T) = f(y)`.
  2. `gcd_tighten_sound` :
     If `g ≥ 2` and `g * Q + c ∈ {0, 1}`, then `c % g ∈ {0, 1}` and
     `Q = -(c - c % g) / g` (exact integer GCD row tightening).
  3. **Base-`2^64` GMP-`Nat` Limb-Packed Farkas Branch-and-Bound Engine:**
     * `LimbBounded` : every packed `2^64` limb is bounded by `M`. Without valid
       limb bounds, an understated bound can allow a carry to erase a coefficient
       from the evaluated limb and cause the checker to accept a refutation of a
       satisfiable system.
     * `farkas_leaf_unsat` : requires BOTH valid packed-row limb bounds
       (`rows.All (fun r => LimbBounded r.maxC r.posVec ∧ LimbBounded r.maxC r.negVec)`)
       AND `checkLeaf rows nVars f0 f1 mults = true`; then NO `{0,1}` vector
       `x : Fin nVars → Bool` satisfying the supplied fixings `RespectsFix nVars f0 f1 x`
       can satisfy all rows in `rows`.
     * `farkas_tree_unsat` : requires the row well-formedness check
       `rows.allBool (checkRowWellFormed nVars) = true` AND
       `checkTree rows nVars 0 0 tree = true` with empty initial fixings `(0, 0)`;
       then `rows` has NO `{0,1}` solution `x : Fin nVars → Bool`.
     * `farkas_tree_unsat_fast` / `farkas_tree_unsat_fast_split` : fast SWAR
       variants requiring `bound` and `mask` to match the variable count `nVars`
       (via `bound = FBASE ^ nVars`, `mask = mask48 nVars`, or the split-exponent
       equations `n1 + n2 = nVars`, `bound = FBASE ^ n1 * FBASE ^ n2`,
       `mask * (FBASE - 1) = (FBASE - 65536) * (bound - 1)`), together with
       `rows.allBool (checkRowFast bound mask) = true` and
       `checkTree rows nVars 0 0 tree = true` with empty initial fixings `(0, 0)`.
  4. **Positive & Hostile Negative Controls:**
     * `control_kushilevitz_6_3_exact` : Kushilevitz's exact `(6, 3)` Boolean
       function (`f(0)=0, f(e_i)=1`, degree 3, sensitivity 6) satisfies the
       exact degree-3 Möbius extrapolation identity at ALL weight `≥ 4` inputs!
     * `control_tamper_farkas_rejected` : on the fixed feasible system
       `{x_0 ≥ 0, -x_0 ≥ -1}` (`x_0 ∈ {0, 1}`), `checkLeaf` rejects both an
       invalid negative multiplier (`-1`) on the `≥` row and a valid positive
       multiplier (`+1`) that fails to certify a contradiction (no original-vs-
       relaxed RHS comparison is performed in this theorem).
-/

namespace R4C37a
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _     => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSumInt (fun i => f i.succ)

def choose : Nat → Nat → Nat
  | _, 0     => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Signed Möbius weight `(-1)^(d - t) * C(w - t - 1, d - t)` for extrapolating a
degree-`≤ d` polynomial from subsets of size `t ≤ d` to a mask of weight `w > d`. -/

def mobiusCoeff (d w t : Nat) : Int :=
  let c : Int := (choose (w - t - 1) (d - t) : Int)
  if (d - t) % 2 == 0 then c else -c

/-- Combinatorial identity powering exact degree-`d` Möbius extrapolation:
for all `1 ≤ N ≤ 14` and `0 ≤ k ≤ 5` (with `k < N`),
`∑_{j=0}^{k} (-1)^(k - j) * C(N - j - 1, k - j) * C(N, j) = 1`. -/

def mobiusBinomSum (k N : Nat) : Int :=
  finSumInt (fun j : Fin (k + 1) =>
    mobiusCoeff k N j.val * (choose N j.val : Int))

/-- Kernel-verified exact binomial Möbius identity for ALL `d ≤ 5` and `N ≤ 14` (`d < N`). -/

theorem binom_mobius_id :
    ∀ (k : Fin 6) (N : Fin 15), k.val < N.val → mobiusBinomSum k.val N.val = 1 := by sorry

def popcountN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, m => (m % 2) + popcountN n (m / 2)

/-- Bitmask subset test on `n` bits: `s ⊆ y` iff every bit set in `s` is set in `y`. -/

def isSubmaskN : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | n + 1, s, y =>
      (!(s % 2 == 1) || (y % 2 == 1)) && isSubmaskN n (s / 2) (y / 2)

/-- Exact subset-count binomial lemma: for every `n`, every `y`, every `s ⊆ y`, and every `j`:
the number of `t < 2^n` with `s ⊆ t ⊆ y` and `|t| = |s| + j` equals `C(|y| - |s|, j)`. -/

def countSubsetsWeight (n s y k : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | m + 1, acc =>
        if isSubmaskN n s m && isSubmaskN n m y && (popcountN n m == k) then
          go m (acc + 1)
        else go m acc
  go (2 ^ n) 0

/-- General degree-`d` Möbius extrapolation formula for a function `f : Nat → Int` on `n`-bit masks. -/

def mobiusEval (n d y : Nat) (f : Nat → Int) : Int :=
  let w := popcountN n y
  finSumInt (fun t : Fin (2 ^ n) =>
    if isSubmaskN n t.val y && popcountN n t.val ≤ d then
      mobiusCoeff d w (popcountN n t.val) * f t.val
    else 0)

/-- A function `f : Nat → Int` on `n`-bit masks has multilinear degree `≤ d` iff it is an
integer linear combination of monomial indicators `1_{S ⊆ x}` with `|S| ≤ d`. -/

def HasDegreeLe (n d : Nat) (f : Nat → Int) : Prop :=
  ∃ coef : Fin (2 ^ n) → Int,
    (∀ s : Fin (2 ^ n), d < popcountN n s.val → coef s = 0) ∧
    ∀ x : Nat, x < 2 ^ n →
      f x = finSumInt (fun s : Fin (2 ^ n) => if isSubmaskN n s.val x then coef s else 0)

/-- **Exact Degree-`≤ d` Möbius Extrapolation Theorem (`n ≤ 14`, `d ≤ 5`):**
For any `n ≤ 14`, `d ≤ 5`, integer-valued function `f : Nat → Int` represented as
an integer linear combination of monomial indicators of degree `≤ d`
(`HasDegreeLe n d f`), and mask `y < 2 ^ n` with `d < popcountN n y`,
`mobiusEval n d y f = f y`. -/

theorem degree_mobius_extrapolation {n d : Nat} (hn : n ≤ 14) (hd : d ≤ 5)
    {f : Nat → Int} (hdeg : HasDegreeLe n d f)
    {y : Nat} (hy : y < 2 ^ n) (hw : d < popcountN n y) :
    mobiusEval n d y f = f y := by sorry

theorem gcd_tighten_sound {g Q c : Int} (hg : 2 ≤ g)
    (h01 : g * Q + c = 0 ∨ g * Q + c = 1) :
    (c % g = 0 ∨ c % g = 1) ∧ Q = -(c - c % g) / g := by sorry

def FBASE : Nat := 18446744073709551616

def limb (v j : Nat) : Nat := (v / (FBASE ^ j)) % FBASE

/-- Every limb of `v` is at most `M`. -/

def LimbBounded (M v : Nat) : Prop := ∀ j : Nat, limb v j ≤ M

/-- Zero-carry limb addition theorem: if `u ≤ M1` and `v ≤ M2` limbwise and `M1 + M2 < FBASE`,
then every limb of `u + v` is the exact sum of the limbs of `u` and `v`! -/

structure PackedRow where
  isEq   : Bool
  rhs    : Int
  maxC   : Nat
  posVec : Nat
  negVec : Nat

/-- Signed coefficient of variable `j` in `r : PackedRow`. -/

def rowCoeff (r : PackedRow) (j : Nat) : Int :=
  (limb r.posVec j : Int) - (limb r.negVec j : Int)

/-- Evaluate a `PackedRow` on `x : Fin nVars → Bool`. -/

def evalRow (nVars : Nat) (x : Fin nVars → Bool) (r : PackedRow) : Int :=
  finSumInt (fun j : Fin nVars => rowCoeff r j.val * (if x j then 1 else 0))

/-- Satisfaction predicate for `x : Fin nVars → Bool` on `r : PackedRow`. -/

def SatRow (nVars : Nat) (x : Fin nVars → Bool) (r : PackedRow) : Prop :=
  if r.isEq then evalRow nVars x r = r.rhs else evalRow nVars x r ≥ r.rhs

/-- Binary-indexed Braun/radix tree for `O(log N)` kernel row lookup (`≤ 10` steps for 539 rows). -/

inductive RowTree (α : Type) where
  | empty : RowTree α
  | node  : α → RowTree α → RowTree α → RowTree α

/-- `O(log i)` lookup in a `RowTree`. -/

def RowTree.get? {α : Type} : RowTree α → Nat → Option α
  | .empty, _ => none
  | .node v _ _, 0 => some v
  | .node _ l r, n + 1 =>
      if n % 2 == 0 then l.get? (n / 2) else r.get? (n / 2)

/-- Universal predicate over all entries of a `RowTree`. -/

def RowTree.All {α : Type} (P : α → Prop) : RowTree α → Prop
  | .empty => True
  | .node v l r => P v ∧ l.All P ∧ r.All P

/-- Kernel-computable boolean check over all entries of a `RowTree` (depth `O(log N)`). -/

def RowTree.allBool {α : Type} (p : α → Bool) : RowTree α → Bool
  | .empty => true
  | .node v l r => p v && l.allBool p && r.allBool p

inductive MultTree where
  | empty : MultTree
  | one   : Nat → Int → MultTree
  | pair  : MultTree → MultTree → MultTree

/-- Branch-and-bound Farkas refutation tree. -/

inductive FarkasTree where
  | leaf   : MultTree → FarkasTree
  | branch : Nat → FarkasTree → FarkasTree → FarkasTree

/-- Result of accumulating a `MultTree` of Farkas multipliers in GMP `Nat`. -/

structure AccumRes where
  ok  : Bool
  rhs : Int
  wp  : Nat
  wn  : Nat
  bp  : Nat
  bn  : Nat

/-- Accumulate a `MultTree` in `O(log M)` balanced tree depth using `O(log N)` `RowTree.get?`. -/

def accumTree (rows : RowTree PackedRow) : MultTree → AccumRes
  | .empty => ⟨true, 0, 0, 0, 0, 0⟩
  | .one ri y =>
      match rows.get? ri with
      | none => ⟨false, 0, 0, 0, 0, 0⟩
      | some r =>
          if !r.isEq && y < 0 then ⟨false, 0, 0, 0, 0, 0⟩
          else
            let ya := y.natAbs
            let dm := ya * r.maxC
            if dm < FBASE then
              if y ≥ 0 then
                ⟨true, y * r.rhs, ya * r.posVec, ya * r.negVec, dm, dm⟩
              else
                ⟨true, y * r.rhs, ya * r.negVec, ya * r.posVec, dm, dm⟩
            else ⟨false, 0, 0, 0, 0, 0⟩
  | .pair a b =>
      let ra := accumTree rows a
      if !ra.ok then ⟨false, 0, 0, 0, 0, 0⟩
      else
        let rb := accumTree rows b
        if !rb.ok then ⟨false, 0, 0, 0, 0, 0⟩
        else
          let bp := ra.bp + rb.bp
          let bn := ra.bn + rb.bn
          if bp < FBASE && bn < FBASE then
            ⟨true, ra.rhs + rb.rhs, ra.wp + rb.wp, ra.wn + rb.wn, bp, bn⟩
          else ⟨false, 0, 0, 0, 0, 0⟩

/-- Compute exact upper bound `U` on `∑_{j < nVars} w_j x_j` under bitmask fixings `(f0, f1)`,
shifting `f0, f1` right by 1 bit per step (zero `2^j` calls inside the loop!). -/
@[inline] def ubStep (wp wn f0 f1 : Nat) (acc : Int) : Int :=
  let w : Int := ((wp % FBASE : Nat) : Int) - ((wn % FBASE : Nat) : Int)
  if f1 % 2 == 1 then acc + w
  else if f0 % 2 == 1 then acc
  else if w > 0 then acc + w else acc

def ubLoop : Nat → Nat → Nat → Nat → Nat → Int → Int
  | 0, _, _, _, _, acc => acc
  | n + 1, wp, wn, f0, f1, acc =>
      ubLoop n (wp / FBASE) (wn / FBASE) (f0 / 2) (f1 / 2) (ubStep wp wn f0 f1 acc)

/-- Balanced divide-and-conquer upper-bound evaluator (recursion depth `≤ 7` up to `nVars = 1024`). -/

def ubDC : Nat → Nat → Nat → Nat → Nat → Nat → Int
  | 0, k, wp, wn, f0, f1 => ubLoop k wp wn f0 f1 0
  | fuel + 1, k, wp, wn, f0, f1 =>
      if k ≤ 8 then ubLoop k wp wn f0 f1 0
      else
        let h := k / 2
        let p := FBASE ^ h
        let b := 2 ^ h
        ubDC fuel h wp wn f0 f1 + ubDC fuel (k - h) (wp / p) (wn / p) (f0 / b) (f1 / b)

/-- Check one Farkas leaf: valid signs, no-carry limb bounds, and `U < R_rhs`! -/

def checkLeaf (rows : RowTree PackedRow) (nVars f0 f1 : Nat) (mults : MultTree) : Bool :=
  let res := accumTree rows mults
  if !res.ok then false
  else
    let u := ubDC 7 nVars res.wp res.wn f0 f1
    u < res.rhs

/-- Check limb bound `LimbBounded r.maxC r.posVec` (linear base case). -/

def checkVecBound (maxC : Nat) : Nat → Nat → Bool
  | 0, v => v == 0
  | n + 1, v => if v % FBASE ≤ maxC then checkVecBound maxC n (v / FBASE) else false

/-- Balanced divide-and-conquer limb-bound checker (recursion depth `≤ 7` up to `nVars = 1024`). -/

def checkVecDC (maxC : Nat) : Nat → Nat → Nat → Bool
  | 0, n, v => checkVecBound maxC n v
  | fuel + 1, n, v =>
      if n ≤ 8 then checkVecBound maxC n v
      else
        let h := n / 2
        let p := FBASE ^ h
        checkVecDC maxC fuel h (v % p) && checkVecDC maxC fuel (n - h) (v / p)

def checkRowWellFormed (nVars : Nat) (r : PackedRow) : Bool :=
  checkVecDC r.maxC 7 nVars r.posVec && checkVecDC r.maxC 7 nVars r.negVec

/-- SWAR mask with top 48 bits (`16..63`) set in each of the bottom `k` 64-bit limbs. -/

def mask48 : Nat → Nat
  | 0 => 0
  | k + 1 => (FBASE - 65536) + FBASE * mask48 k

/-- `O(1)` native-GMP SWAR row well-formedness check: verifies every limb of `posVec`
and `negVec` is `≤ 65535 ≤ r.maxC` in 2 bitwise `&&&` and 2 `<` comparisons! -/

def checkRowFast (bound mask : Nat) (r : PackedRow) : Bool :=
  (65535 ≤ r.maxC) &&
  (r.posVec < bound) && (r.negVec < bound) &&
  ((r.posVec &&& mask) == 0) && ((r.negVec &&& mask) == 0)

def RespectsFix (nVars f0 f1 : Nat) (x : Fin nVars → Bool) : Prop :=
  (∀ j : Fin nVars, (f0 / (2 ^ j.val)) % 2 = 1 → x j = false) ∧
  (∀ j : Fin nVars, (f1 / (2 ^ j.val)) % 2 = 1 → x j = true)

/-- **Farkas Leaf Soundness Theorem:** Requires valid packed-row limb bounds
(`rows.All (fun r => LimbBounded r.maxC r.posVec ∧ LimbBounded r.maxC r.negVec)`)
so carries cannot erase coefficients from evaluated limbs, together with
`checkLeaf rows nVars f0 f1 mults = true`. Under those hypotheses, no `{0, 1}`
assignment `x` satisfying the supplied fixings `RespectsFix nVars f0 f1 x`
can satisfy all rows in `rows`. -/
theorem farkas_leaf_unsat {rows : RowTree PackedRow} {nVars f0 f1 : Nat} {mults : MultTree}
    (hwf : rows.All (fun r => LimbBounded r.maxC r.posVec ∧ LimbBounded r.maxC r.negVec))
    (hchk : checkLeaf rows nVars f0 f1 mults = true)
    (x : Fin nVars → Bool) (hfix : RespectsFix nVars f0 f1 x)
    (hsat : rows.All (SatRow nVars x)) : False := by sorry

def checkTree (rows : RowTree PackedRow) (nVars f0 f1 : Nat) : FarkasTree → Bool
  | .leaf mults => checkLeaf rows nVars f0 f1 mults
  | .branch v lo hi =>
      v < nVars &&
      ((f0 / (2 ^ v)) % 2 == 0) && ((f1 / (2 ^ v)) % 2 == 0) &&
      checkTree rows nVars (f0 + 2 ^ v) f1 lo &&
      checkTree rows nVars f0 (f1 + 2 ^ v) hi

/-- **Farkas Tree Soundness Theorem (`checkRowWellFormed`):** Requires the row
well-formedness check `rows.allBool (checkRowWellFormed nVars) = true` and
`checkTree rows nVars 0 0 tree = true` with empty initial fixings `(0, 0)`. -/
theorem farkas_tree_unsat {rows : RowTree PackedRow} {nVars : Nat} {tree : FarkasTree}
    (hwf : rows.allBool (checkRowWellFormed nVars) = true)
    (hchk : checkTree rows nVars 0 0 tree = true) :
    ¬ ∃ x : Fin nVars → Bool, rows.All (SatRow nVars x) := by sorry

/-- **Fast SWAR Farkas Tree Soundness Theorem:** Requires `bound = FBASE ^ nVars`
and `mask = mask48 nVars` matching the variable count `nVars`, together with
`rows.allBool (checkRowFast bound mask) = true` and empty initial fixings `(0, 0)`. -/
theorem farkas_tree_unsat_fast {rows : RowTree PackedRow} {nVars bound mask : Nat} {tree : FarkasTree}
    (hb : bound = FBASE ^ nVars) (hm : mask = mask48 nVars)
    (hwf : rows.allBool (checkRowFast bound mask) = true)
    (hchk : checkTree rows nVars 0 0 tree = true) :
    ¬ ∃ x : Fin nVars → Bool, rows.All (SatRow nVars x) := by sorry

/-- **Split-Exponent Fast SWAR Farkas Tree Soundness Theorem:** Requires `bound`
and `mask` to match `nVars` via `n1 + n2 = nVars`, `bound = FBASE ^ n1 * FBASE ^ n2`,
and `mask * (FBASE - 1) = (FBASE - 65536) * (bound - 1)`, together with
`rows.allBool (checkRowFast bound mask) = true` and empty initial fixings `(0, 0)`. -/
theorem farkas_tree_unsat_fast_split {rows : RowTree PackedRow} {nVars n1 n2 bound mask : Nat}
    {tree : FarkasTree}
    (hn : n1 + n2 = nVars) (hb : bound = FBASE ^ n1 * FBASE ^ n2)
    (hm : mask * (FBASE - 1) = (FBASE - 65536) * (bound - 1))
    (hwf : rows.allBool (checkRowFast bound mask) = true)
    (hchk : checkTree rows nVars 0 0 tree = true) :
    ¬ ∃ x : Fin nVars → Bool, rows.All (SatRow nVars x) := by sorry

def kushi6 (m : Nat) : Int :=
  let b (i : Nat) : Int := if (m / (2 ^ i)) % 2 == 1 then 1 else 0
  let x0 := b 0; let x1 := b 1; let x2 := b 2; let x3 := b 3; let x4 := b 4; let x5 := b 5
  (x0 + x1 + x2 + x3 + x4 + x5) -
  (x0*x1 + x0*x2 + x0*x3 + x0*x4 + x0*x5 + x1*x2 + x1*x3 + x1*x4 + x1*x5 + x2*x3 + x2*x4 + x2*x5 + x3*x4 + x3*x5 + x4*x5) +
  (x0*x1*x2 + x0*x1*x3 + x0*x2*x4 + x0*x3*x5 + x0*x4*x5 +
   x1*x2*x5 + x1*x3*x4 + x1*x4*x5 + x2*x3*x4 + x2*x3*x5)

/-- Balanced divide-and-conquer Möbius evaluator on `n`-bit masks (depth `O(n)`, zero deep thunks!). -/

def mobiusEvalRange (n d w y : Nat) (f : Nat → Int) : Nat → Nat → Int
  | 0, base =>
      if isSubmaskN n base y && popcountN n base ≤ d then
        mobiusCoeff d w (popcountN n base) * f base
      else 0
  | k + 1, base =>
      mobiusEvalRange n d w y f k base + mobiusEvalRange n d w y f k (base + 2 ^ k)

def kushiCheckBit : Nat → Nat → Bool
  | 0, m =>
      let v := kushi6 m
      let ok01 := (v == 0) || (v == 1)
      let okMob := if popcountN 6 m ≤ 3 then true else mobiusEvalRange 6 3 (popcountN 6 m) m kushi6 6 0 == v
      ok01 && okMob
  | k + 1, base =>
      kushiCheckBit k base && kushiCheckBit k (base + 2 ^ k)

/-- **Positive Control:** Kushilevitz's `(6, 3)` function is `{0, 1}`-valued on all 64 inputs,
has `f(0) = 0, f(e_i) = 1` (sensitivity 6), AND satisfies exact degree-3 Möbius extrapolation
at ALL 22 inputs of Hamming weight `4..6`! -/

theorem control_kushilevitz_6_3_exact :
    kushiCheckBit 6 0 = true ∧
    kushi6 0 = 0 ∧
    (∀ i : Fin 6, kushi6 (2 ^ i.val) = 1) := by sorry

/-- **Hostile Tamper Control:** On the fixed feasible system `{x_0 ≥ 0, -x_0 ≥ -1}`
(`x_0 ∈ {0, 1}`), `checkLeaf` rejects both an invalid negative multiplier (`-1`)
on row `0` and a valid positive multiplier (`+1`) on row `0` that fails to certify
a contradiction (no original-vs-relaxed RHS comparison is tested). -/
theorem control_tamper_farkas_rejected :
    let rows : RowTree PackedRow :=
      .node ⟨false, 0, 1, 1, 0⟩ (.node ⟨false, -1, 1, 0, 1⟩ .empty .empty) .empty
    checkLeaf rows 1 0 0 (.one 0 (-1)) = false ∧
    checkLeaf rows 1 0 0 (.one 0 1) = false := by sorry


/-! ## Unsymmetrized 9-Bit Degree-4 Missing-Pair Extremality (`z_2(f) ≤ 1`, sharp at `H_9`) -/

/-- **Main Unsymmetrized Theorem (`z_2(f) ≤ 1` on `{0,1}^9`):**
For EVERY Boolean function `f : {0,1}^9 → {0,1}` (with NO symmetry assumption) satisfying
`f(0) = 0`, `f(e_i) = 1` for all `i ∈ {0..8}` (sensitivity 9), and multilinear degree `≤ 4`,
it is IMPOSSIBLE for two distinct unordered coordinate pairs `{a, b} ≠ {c, d}` to both be
absent from all degree-4 multilinear monomials of `f`. Proved in `PalomarSolution` via exact
integer dual certificates over the Boolean-lattice Möbius transform plus symbolic `S_9`
coordinate-swap symmetry. -/
theorem deg4_m9_z2_le_one_poly
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (a b c d : Fin 9) (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)))
    (hmiss1 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit a.val = true → s.val.testBit b.val = true → coef s = 0)
    (hmiss2 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit c.val = true → s.val.testBit d.val = true → coef s = 0) :
    False := by sorry

/-- **Sharpness Witness (`z_2 = 1` is exact on `{0,1}^9`):**
There exists a degree-≤4 Boolean function on `{0,1}^9` with `f(0) = 0` and `f(e_i) = 1` for all
`i ∈ {0..8}` (sensitivity 9) whose degree-4 multilinear monomials miss `{0, 1}` while
containing every other distinct unordered pair `{c, d} ≠ {0, 1}`. -/
theorem h9_sharpness_exists :
    ∃ (f : Nat → Int) (coef : Fin 512 → Int),
      (∀ m < 512, f m = 0 ∨ f m = 1) ∧
      f 0 = 0 ∧
      (∀ i : Fin 9, f (2 ^ i.val) = 1) ∧
      (∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0) ∧
      (∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0)) ∧
      (∀ s : Fin 512, popcountN 9 s.val = 4 →
          s.val.testBit 0 = true → s.val.testBit 1 = true → coef s = 0) ∧
      (∀ c d : Fin 9, c ≠ d → ¬ ((0 = c.val ∧ 1 = d.val) ∨ (0 = d.val ∧ 1 = c.val)) →
          ∃ s : Fin 512, popcountN 9 s.val = 4 ∧
            s.val.testBit c.val = true ∧ s.val.testBit d.val = true ∧ coef s ≠ 0) := by sorry

/-! ## `C_19` Degree-6 Sensitivity-19 Krawtchouk Profile Classification (`C_37a`) -/

def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

def kraw19Aux (w t : Nat) : Nat → Int
  | 0 => if 0 ≤ w && w ≤ 19 - t then Int.ofNat (chooseNat (19 - t) w) else 0
  | j + 1 =>
    let rest := kraw19Aux w t j
    let term : Int :=
      if j + 1 ≤ w && w - (j + 1) ≤ 19 - t then
        let c : Int := Int.ofNat (chooseNat t (j + 1) * chooseNat (19 - t) (w - (j + 1)))
        if (j + 1) % 2 == 1 then -c else c
      else 0
    rest + term

def kraw19 (w t : Nat) : Int := kraw19Aux w t t

def krawRow (w : Nat) : Int × Int × Int × Int × Int × Int × Int × Int :=
  (Int.ofNat (chooseNat 19 w),
   Int.ofNat (chooseNat 19 w / 19),
   kraw19 w 1, kraw19 w 2, kraw19 w 3, kraw19 w 4, kraw19 w 5, kraw19 w 6)

def krawTable19 : List (Int × Int × Int × Int × Int × Int × Int × Int) :=
  [krawRow 1, krawRow 2, krawRow 3, krawRow 4, krawRow 5, krawRow 6,
   krawRow 7, krawRow 8, krawRow 9, krawRow 10, krawRow 11, krawRow 12,
   krawRow 13, krawRow 14, krawRow 15, krawRow 16, krawRow 17, krawRow 18]

def krawTable19Lit : List (Int × Int × Int × Int × Int × Int × Int × Int) := [
  (19, 1, 17, 15, 13, 11, 9, 7),
  (171, 9, 135, 103, 75, 51, 31, 15),
  (969, 51, 663, 425, 247, 121, 39, -7),
  (3876, 204, 2244, 1156, 484, 116, -44, -76),
  (11628, 612, 5508, 2108, 468, -132, -204, -84),
  (27132, 1428, 9996, 2380, -196, -532, -196, 92),
  (50388, 2652, 13260, 884, -1300, -572, 156, 260),
  (75582, 3978, 11934, -2210, -1794, 78, 494, 78),
  (92378, 4862, 4862, -4862, -858, 858, 286, -286),
  (92378, 4862, -4862, -4862, 858, 858, -286, -286),
  (75582, 3978, -11934, -2210, 1794, 78, -494, 78),
  (50388, 2652, -13260, 884, 1300, -572, -156, 260),
  (27132, 1428, -9996, 2380, 196, -532, 196, 92),
  (11628, 612, -5508, 2108, -468, -132, 204, -84),
  (3876, 204, -2244, 1156, -484, 116, 44, -76),
  (969, 51, -663, 425, -247, 121, -39, -7),
  (171, 9, -135, 103, -75, 51, -31, 15),
  (19, 1, -17, 15, -13, 11, -9, 7)
]

theorem c19_krawtchouk_table_exact : krawTable19Lit = krawTable19 := by sorry

def isValidC19Profile (k s18 : Nat) (A6 A5 : Int) : Bool :=
  let ki : Int := Int.ofNat k
  let s18i : Int := Int.ofNat s18
  let l2 : Int := 64 * ki - 19 * ki * ki
  let A4 : Int := ki - 8 * (1 + s18i) - 2 * A6
  let A2 : Int := 8 * (1 + s18i) - 2 * ki + A6
  let exc : Int := l2 - (-A2 + A4 - A6)
  if exc < 0 then false
  else
    let A3 : Int := -8 * (1 - s18i) - 2 * A5
    let A1 : Int := 8 * (1 - s18i) + A5
    let oddLb : Int := A1 * A1 + Int.ofNat A3.natAbs + Int.ofNat A5.natAbs
    if oddLb > exc then false
    else
      krawTable19Lit.all fun (c19w, cap, k1, k2, k3, k4, k5, k6) =>
        let num : Int := ki * c19w + A1 * k1 + A2 * k2 + A3 * k3 + A4 * k4 + A5 * k5 + A6 * k6
        if num % 64 != 0 then false
        else
          let v : Int := num / 64
          0 ≤ v && v ≤ cap

def checkAllC19ProfilesInBox : Bool :=
  let ks := [1, 2, 3]
  let s18s := [0, 1]
  let rangeA : List Int := (List.range 105).map (fun i => Int.ofNat i - 52)
  ks.all fun k =>
    let ki : Int := Int.ofNat k
    let l2 : Int := 64 * ki - 19 * ki * ki
    s18s.all fun s18 =>
      let s18i : Int := Int.ofNat s18
      rangeA.all fun A6 =>
        let A4 : Int := ki - 8 * (1 + s18i) - 2 * A6
        let A2 : Int := 8 * (1 + s18i) - 2 * ki + A6
        let exc : Int := l2 - (-A2 + A4 - A6)
        let w2Even : Int := ki * 171 + A2 * 103 + A4 * 51 + A6 * 15
        if exc < 0 || w2Even % 32 != 0 || w2Even < 0 || w2Even > 32 * 18 then true
        else
          rangeA.all fun A5 =>
            let ok := isValidC19Profile k s18 A6 A5
            let isP2 := (k == 1 && s18 == 1 && A6 == -17 && A5 == 0)
            let isP3 := (k == 2 && s18 == 1 && A6 == -18 && A5 == 0)
            ok == (isP2 || isP3)

theorem c19_krawtchouk_only_two_profiles :
    checkAllC19ProfilesInBox = true := by sorry

theorem c19_p_card_and_n_bounds
    (p1 p2 n1 m2 m3 rem_exc : Nat)
    (h_exc : 2 * p1 + 6 * p2 + 2 * m2 + 6 * m3 + rem_exc = 6)
    (h_A6 : (p1 : Int) + 2 * p2 - n1 - 2 * m2 - 3 * m3 = -17 ∨
            (p1 : Int) + 2 * p2 - n1 - 2 * m2 - 3 * m3 = -18) :
    let P := p1 + p2
    let N := n1 + m2 + m3
    (P ≤ 3) ∧
    (P = 1 → 16 ≤ N ∧ N ≤ 20) ∧
    (P = 1 ∧ N = 16 → p1 = 1 ∧ p2 = 0 ∧ m2 = 2 ∧ m3 = 0 ∧ rem_exc = 0) ∧
    (P = 2 → p1 = 2 ∧ p2 = 0 ∧ m3 = 0 ∧ m2 ≤ 1 ∧ 18 ≤ N ∧ N ≤ 20) ∧
    (P = 3 → p1 = 3 ∧ p2 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ rem_exc = 0 ∧ 20 ≤ N ∧ N ≤ 21) := by sorry

theorem control_c19_tamper_slack8_admits_p4 :
    ∃ (p1 p2 n1 m2 m3 : Nat),
      2 * p1 + 6 * p2 + 2 * m2 + 6 * m3 = 8 ∧
      (p1 : Int) + 2 * p2 - n1 - 2 * m2 - 3 * m3 = -17 ∧
      p1 + p2 = 4 := by sorry

/-! ## End-to-End `C_19` Boolean-Function Profile Bridge -/

/-- Cyclic 1-bit left shift on 19-bit masks: moves bit `i` to bit `(i + 1) % 19`. -/
def rot19Mask (x : Nat) : Nat :=
  (x % 262144) * 2 + (x / 262144) % 2

/-- Iterated cyclic shift `rot19Mask^[k] x`. -/
def rot19Pow : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => rot19Mask (rot19Pow k x)

/-- Canonical `C_19`-orbit representative predicate: `s` is minimum in its cyclic orbit. -/
def isOrbitRep19 (s : Nat) : Bool :=
  (List.range 19).all fun k => s ≤ rot19Pow k s

/-- Parity character `χ_s(x) = (-1)^{|s ∩ x|}` on `n`-bit masks. -/
def chiN : Nat → Nat → Nat → Int
  | 0, _, _ => 1
  | n + 1, s, x =>
      (if s % 2 == 1 && x % 2 == 1 then (-1 : Int) else 1) * chiN n (s / 2) (x / 2)

/-- Integer-scaled Walsh-Fourier coefficient `a_s = (∑_x f(x) χ_s(x)) / 2^13` for `f` on `{0,1}^19`. -/
def walshA19 (f : Nat → Int) (s : Nat) : Int :=
  finSumInt (fun x : Fin (2 ^ 19) => f x.val * chiN 19 s x.val) / 8192

/-- Sum of orbit-representative Walsh coefficients at Hamming weight `t`. -/
def orbitWalshSum19 (f : Nat → Int) (t : Nat) : Int :=
  finSumInt (fun r : Fin (2 ^ 19) =>
    if popcountN 19 r.val == t && isOrbitRep19 r.val then walshA19 f r.val else 0)

/-- Count of weight-6 `C_19` orbits whose scaled Walsh coefficient equals `v`. -/
def w6OrbitCount19 (f : Nat → Int) (v : Int) : Nat :=
  (finSumInt (fun r : Fin (2 ^ 19) =>
    if popcountN 19 r.val == 6 && isOrbitRep19 r.val && walshA19 f r.val == v then 1 else 0)).toNat

/-- Nonnegative Parseval excess contributed by layers `1..5` (with `ε = (0, -1, 0, +1, 0)`). -/
def lowerLayerExc19 (f : Nat → Int) : Nat :=
  (finSumInt (fun r : Fin (2 ^ 19) =>
    if isOrbitRep19 r.val then
      let w := popcountN 19 r.val
      let a := walshA19 f r.val
      if w == 1 || w == 3 || w == 5 then a * a
      else if w == 2 then a * (a + 1)
      else if w == 4 then a * (a - 1)
      else 0
    else 0)).toNat

/-- **End-to-End `C_19` Boolean-Function Profile Bridge Theorem:**
For EVERY `C_19`-invariant `{0,1}`-valued function `f : {0,1}^19 → {0,1}` that is
normalized by `f(0) = 0`, fully sensitive (`f(e_i) = 1` for all `i ∈ {0..18}`,
sensitivity 19), and has integer multilinear degree `≤ 6` (`HasDegreeLe 19 6 f`;
note that by Boolean-lattice Möbius inversion, every `{0,1}`-valued function of real
multilinear degree `≤ 6` satisfies `HasDegreeLe 19 6 f`, and the normalization
`f(0) = 0` is essential because complementation preserves cyclic invariance, degree,
and sensitivity while reversing `f(1^19)`):
1. `f(1^19) = 0` unconditionally, `walshA19 f 0 = 19 * k`, and `(k, s_18, A_6, A_5)` lies
   inside the searched parameter box `k ∈ {1, 2, 3}`, `s_18 ∈ {0, 1}`, `A_6, A_5 ∈ [-52, 52]`
   and satisfies `isValidC19Profile k s_18 A_6 A_5 = true`.
2. Applying `c19_krawtchouk_only_two_profiles`, `(k, s_18, A_1..A_6)` must equal Profile 2
   `(1, 1, 0, -3, 0, 19, 0, -17)` or Profile 3 `(2, 1, 0, -6, 0, 22, 0, -18)`.
3. Every weight-6 orbit representative `r` satisfies `-3 ≤ walshA19 f r ≤ 2`.
4. Its weight-6 orbit counts `p1, p2, n1, m2, m3` (for values `1, 2, -1, -2, -3`) and
   `rem_exc = lowerLayerExc19 f` satisfy `2*p1 + 6*p2 + 2*m2 + 6*m3 + rem_exc = 6` and
   all five support bounds of `c19_p_card_and_n_bounds`. -/
theorem c19_bool_fun_profile_classification
    (f : Nat → Int)
    (hbool : ∀ x < 2 ^ 19, f x = 0 ∨ f x = 1)
    (hsym : ∀ x < 2 ^ 19, f (rot19Mask x) = f x)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 19, f (2 ^ i.val) = 1)
    (hdeg : HasDegreeLe 19 6 f) :
    let k : Nat := (walshA19 f 0 / 19).toNat
    let s18 : Nat := (f 262143).toNat
    let A1 := orbitWalshSum19 f 1
    let A2 := orbitWalshSum19 f 2
    let A3 := orbitWalshSum19 f 3
    let A4 := orbitWalshSum19 f 4
    let A5 := orbitWalshSum19 f 5
    let A6 := orbitWalshSum19 f 6
    let p1 := w6OrbitCount19 f 1
    let p2 := w6OrbitCount19 f 2
    let n1 := w6OrbitCount19 f (-1)
    let m2 := w6OrbitCount19 f (-2)
    let m3 := w6OrbitCount19 f (-3)
    let rem_exc := lowerLayerExc19 f
    let P := p1 + p2
    let N := n1 + m2 + m3
    f 524287 = 0 ∧
    walshA19 f 0 = 19 * (k : Int) ∧
    (k = 1 ∨ k = 2 ∨ k = 3) ∧
    (s18 = 0 ∨ s18 = 1) ∧
    (-52 ≤ A6 ∧ A6 ≤ 52) ∧
    (-52 ≤ A5 ∧ A5 ≤ 52) ∧
    isValidC19Profile k s18 A6 A5 = true ∧
    ((k = 1 ∧ s18 = 1 ∧ A1 = 0 ∧ A2 = -3 ∧ A3 = 0 ∧ A4 = 19 ∧ A5 = 0 ∧ A6 = -17) ∨
     (k = 2 ∧ s18 = 1 ∧ A1 = 0 ∧ A2 = -6 ∧ A3 = 0 ∧ A4 = 22 ∧ A5 = 0 ∧ A6 = -18)) ∧
    (∀ r : Fin (2 ^ 19), popcountN 19 r.val = 6 → isOrbitRep19 r.val = true →
      -3 ≤ walshA19 f r.val ∧ walshA19 f r.val ≤ 2) ∧
    (2 * p1 + 6 * p2 + 2 * m2 + 6 * m3 + rem_exc = 6) ∧
    (P ≤ 3) ∧
    (P = 1 → 16 ≤ N ∧ N ≤ 20) ∧
    (P = 1 ∧ N = 16 → p1 = 1 ∧ p2 = 0 ∧ m2 = 2 ∧ m3 = 0 ∧ rem_exc = 0) ∧
    (P = 2 → p1 = 2 ∧ p2 = 0 ∧ m3 = 0 ∧ m2 ≤ 1 ∧ 18 ≤ N ∧ N ≤ 20) ∧
    (P = 3 → p1 = 3 ∧ p2 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ rem_exc = 0 ∧ 20 ≤ N ∧ N ≤ 21) := by sorry


end R4C37a
