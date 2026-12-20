/-
  PalomarSolution.lean
  Standalone zero-Mathlib Lean 4.35.0 formalization of exact Boolean Möbius
  degree extrapolation, GCD row tightening, and packed-limb integer Farkas
  refutation soundness for C_37a (degree–sensitivity frontier).

  Zero external imports, zero sorry, zero native_decide, standard kernel axioms only.
-/
module

@[expose] public section

/-
  R4C37a.MobiusAndFarkas — zero-Mathlib, Lean 4.35.0 core only.

  Foundational exact-integer verification engine for the C37a Degree-14
  Transitive Sensitivity Theorem (`#99`, certified `#103`):
    "No transitive degree-5 Boolean function on {0,1}^14 has sensitivity 14."

  Proves (with ZERO floats, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`):
  1. `binom_mobius_id` & `degree5_mobius_extrapolation` :
     For ANY real/integer degree-≤ 5 multilinear polynomial `f : (Fin 14 → Bool) → Int`
     and ANY mask `y` of Hamming weight `w ≥ 6`,
       `f(y) = ∑_{T ⊆ y, |T| ≤ 5} (-1)^(5 - |T|) * C(w - |T| - 1, 5 - |T|) * f(T)`.
  2. `gcd_tighten_sound` :
     If `g ≥ 2` divides `S` and `S + c ∈ {0, 1}`, then `c % g ∈ {0, 1}` and
     `S / g = -(c - c % g) / g` (exact integer GCD row tightening).
  3. **Base-`2^64` GMP-`Nat` Limb-Packed Farkas Branch-and-Bound Engine:**
     * `LimbBounded`, `limb_add`, `limb_mul` : zero-carry limb-extraction theorems.
     * `farkas_leaf_unsat` : if `checkLeaf rows nVars fix0 fix1 mults = true`,
       then NO `{0,1}` vector `x : Fin nVars → Bool` consistent with `(fix0, fix1)`
       can satisfy all rows in `rows`.
     * `farkas_tree_unsat` : complete branch-and-bound soundness theorem:
       if `checkTree rows nVars fix0 fix1 tree = true`, then `rows` has NO
       `{0,1}` solution consistent with `(fix0, fix1)`!
  4. **Positive & Hostile Negative Controls:**
     * `control_kushilevitz_6_3_deg3` : Kushilevitz's exact `(6, 3)` Boolean
       function (`f(0)=0, f(e_i)=1`, degree 3, sensitivity 6) satisfies the
       exact degree-3 Möbius extrapolation identity at ALL weight `≥ 4` inputs!
     * `control_tamper_farkas_rejected` : flipping a `>=` multiplier sign or
       relaxing RHS is REJECTED (`checkLeaf = false`).
-/

namespace R4C37a

/-! ## Section 1: Exact Integer Sums & Degree-5 Möbius Extrapolation -/

/-- Exact integer sum over `Fin n`. -/
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _     => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + finSumInt (fun i => f i.succ)

theorem finSumInt_congr : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i = g i) → finSumInt f = finSumInt g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
    simp only [finSumInt, h ⟨0, Nat.zero_lt_succ _⟩, finSumInt_congr (fun i => h i.succ)]

theorem finSumInt_add : ∀ {n : Nat} (f g : Fin n → Int),
    finSumInt (fun i => f i + g i) = finSumInt f + finSumInt g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
    simp only [finSumInt, finSumInt_add (fun i => f i.succ) (fun i => g i.succ)]
    omega

theorem finSumInt_mul_left : ∀ {n : Nat} (c : Int) (f : Fin n → Int),
    finSumInt (fun i => c * f i) = c * finSumInt f
  | 0, _, _ => by simp [finSumInt]
  | _ + 1, c, f => by
    simp only [finSumInt, finSumInt_mul_left c (fun i => f i.succ), Int.mul_add]

theorem finSumInt_le : ∀ {n : Nat} {f g : Fin n → Int},
    (∀ i, f i ≤ g i) → finSumInt f ≤ finSumInt g
  | 0, _, _, _ => Int.le_refl 0
  | _ + 1, f, g, h => by
    simp only [finSumInt]
    have h0 := h ⟨0, Nat.zero_lt_succ _⟩
    have hr := finSumInt_le (fun i => h i.succ)
    omega

theorem finSumInt_zero : ∀ {n : Nat}, finSumInt (fun _ : Fin n => (0 : Int)) = 0
  | 0 => rfl
  | _ + 1 => by simp only [finSumInt, finSumInt_zero]; rfl

theorem finSumInt_comm : ∀ {m n : Nat} (f : Fin m → Fin n → Int),
    finSumInt (fun i => finSumInt (fun j => f i j)) =
    finSumInt (fun j => finSumInt (fun i => f i j))
  | 0, n, f => by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [finSumInt]
      have h := ih (fun i j => f i j.succ)
      simp only [finSumInt] at h
      omega
  | _ + 1, n, f => by
    simp only [finSumInt, finSumInt_comm (fun i j => f i.succ j), ← finSumInt_add]

/-- Exact binomial coefficient `C(n, k)`. -/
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
    ∀ (k : Fin 6) (N : Fin 15), k.val < N.val → mobiusBinomSum k.val N.val = 1 := by
  decide

/-- Popcount of a `Nat` bitmask on `n` bits. -/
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

/-- Helper: inductive proof of the weighted indicator Möbius sum for ANY `n, d, s, y` with `s ⊆ y`. -/
private theorem isSubmaskN_trans : ∀ (n a b c : Nat),
    isSubmaskN n a b = true → isSubmaskN n b c = true → isSubmaskN n a c = true
  | 0, _, _, _, _, _ => rfl
  | n + 1, a, b, c, h1, h2 => by
    simp only [isSubmaskN, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               beq_iff_eq, beq_eq_false_iff_ne] at h1 h2 ⊢
    refine ⟨?_, isSubmaskN_trans n (a / 2) (b / 2) (c / 2) h1.2 h2.2⟩
    by_cases ha : a % 2 = 1
    · rcases h1.1 with hne | hb
      · exact (hne ha).elim
      · rcases h2.1 with hne | hc
        · exact (hne hb).elim
        · exact Or.inr hc
    · exact Or.inl ha

private theorem finSumInt_indicator_mobius_general :
    ∀ (n : Nat) (s y : Nat) (wBase d : Nat),
      isSubmaskN n s y = true →
      finSumInt (fun t : Fin (2 ^ n) =>
        if isSubmaskN n t.val y && popcountN n t.val ≤ d then
          if isSubmaskN n s t.val then mobiusCoeff d (wBase + popcountN n y) (popcountN n t.val) else 0
        else 0) =
      finSumInt (fun j : Fin (d + 1) =>
        if popcountN n s ≤ j.val then
          mobiusCoeff d (wBase + popcountN n y) j.val *
          (choose (popcountN n y - popcountN n s) (j.val - popcountN n s) : Int)
        else 0) := by
  intro n
  induction n with
  | zero =>
    intro s y wBase d _
    simp only [Nat.pow_zero, popcountN, isSubmaskN, finSumInt, Nat.sub_zero,
               Nat.zero_le, Bool.true_and, ↓reduceIte]
    have hrest : ∀ (m : Nat) (g : Fin m → Int),
        (∀ i : Fin m, g i = 0) → finSumInt g = 0 := by
      intro m; induction m with
      | zero => intro _ _; rfl
      | succ m ihm => intro g hg; simp only [finSumInt, hg ⟨0, Nat.zero_lt_succ m⟩, ihm (fun i => g i.succ) (fun i => hg i.succ)]; rfl
    have htail : finSumInt (fun i : Fin d =>
        mobiusCoeff d (wBase + 0) i.succ.val * (choose 0 i.succ.val : Int)) = 0 := by
      apply hrest
      intro i
      simp only [Fin.succ, choose]
      omega
    rw [htail]
    simp only [choose, decide_true, ↓reduceIte]; omega
  | succ n ih =>
    intro s y wBase d hsy
    have hsplit_eo : ∀ (M : Nat) (F : Fin (2 * M) → Int),
        finSumInt F =
          finSumInt (fun t : Fin M => F ⟨2 * t.val, by omega⟩) +
          finSumInt (fun t : Fin M => F ⟨2 * t.val + 1, by omega⟩) := by
      intro M
      induction M with
      | zero => intro _; rfl
      | succ M ihM =>
        intro F
        have hcast : ∀ {a b : Nat} (h : a = b) (g : Fin b → Int),
            finSumInt (fun i : Fin a => g ⟨i.val, h ▸ i.isLt⟩) = finSumInt g := by
          intro a b h g; subst h; rfl
        have h2 : (2 * M + 1) + 1 = 2 * (M + 1) := by omega
        rw [← hcast h2 F]
        simp only [finSumInt, Fin.succ]
        have hrec := ihM (fun i : Fin (2 * M) => F ⟨i.val + 2, by omega⟩)
        have hshift : finSumInt (fun i : Fin (2 * M) => F ⟨i.val + 1 + 1, by omega⟩) =
            finSumInt (fun t : Fin M => F ⟨2 * (t.val + 1), by omega⟩) +
            finSumInt (fun t : Fin M => F ⟨2 * (t.val + 1) + 1, by omega⟩) := by
          calc finSumInt (fun i : Fin (2 * M) => F ⟨i.val + 1 + 1, by omega⟩)
              = finSumInt (fun i : Fin (2 * M) => F ⟨i.val + 2, by omega⟩) :=
                finSumInt_congr fun i => congrArg F (Fin.ext rfl)
            _ = finSumInt (fun t : Fin M => F ⟨2 * t.val + 2, by omega⟩) +
                finSumInt (fun t : Fin M => F ⟨2 * t.val + 1 + 2, by omega⟩) := hrec
            _ = finSumInt (fun t : Fin M => F ⟨2 * (t.val + 1), by omega⟩) +
                finSumInt (fun t : Fin M => F ⟨2 * (t.val + 1) + 1, by omega⟩) := by
                congr 1 <;> exact finSumInt_congr fun t => congrArg F (Fin.ext (by dsimp only; omega))
        have hz0 : F ⟨0, by omega⟩ = F ⟨2 * (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)).val, by dsimp; omega⟩ := rfl
        have hz1 : F ⟨0 + 1, by omega⟩ = F ⟨2 * (⟨0, Nat.zero_lt_succ M⟩ : Fin (M + 1)).val + 1, by dsimp; omega⟩ := rfl
        rw [hshift, hz0, hz1]; omega
    have hpow : 2 * 2 ^ n = 2 ^ (n + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have hcast : ∀ {a b : Nat} (h : a = b) (g : Fin b → Int),
        finSumInt (fun i : Fin a => g ⟨i.val, h ▸ i.isLt⟩) = finSumInt g := by
      intro a b h g; subst h; rfl
    rw [← hcast hpow, hsplit_eo]
    simp only [isSubmaskN, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               beq_iff_eq, beq_eq_false_iff_ne] at hsy
    have hsy_div : isSubmaskN n (s / 2) (y / 2) = true := hsy.2
    have hpop_even : ∀ t : Nat, popcountN (n + 1) (2 * t) = popcountN n t := by
      intro t; rw [popcountN]
      have h1 : 2 * t % 2 = 0 := by omega
      have h2 : 2 * t / 2 = t := by omega
      rw [h1, h2, Nat.zero_add]
    have hpop_odd : ∀ t : Nat, popcountN (n + 1) (2 * t + 1) = 1 + popcountN n t := by
      intro t; rw [popcountN]
      have h1 : (2 * t + 1) % 2 = 1 := by omega
      have h2 : (2 * t + 1) / 2 = t := by omega
      rw [h1, h2]
    have hsub_even : ∀ a b : Nat, isSubmaskN (n + 1) (2 * a) b = isSubmaskN n a (b / 2) := by
      intro a b; rw [isSubmaskN]
      have h1 : 2 * a % 2 = 0 := by omega
      have h2 : 2 * a / 2 = a := by omega
      simp only [h1, h2]; rfl
    have hsub_odd : ∀ a b : Nat, isSubmaskN (n + 1) (2 * a + 1) b = ((b % 2 == 1) && isSubmaskN n a (b / 2)) := by
      intro a b; rw [isSubmaskN]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : (2 * a + 1) / 2 = a := by omega
      simp only [h1, h2]; rfl
    have hsub_to_even : ∀ a b : Nat, isSubmaskN (n + 1) a (2 * b) = (!(a % 2 == 1) && isSubmaskN n (a / 2) b) := by
      intro a b; rw [isSubmaskN]
      have h1 : 2 * b % 2 = 0 := by omega
      have h2 : 2 * b / 2 = b := by omega
      simp only [h1, h2]; simp
    have hsub_to_odd : ∀ a b : Nat, isSubmaskN (n + 1) a (2 * b + 1) = isSubmaskN n (a / 2) b := by
      intro a b; rw [isSubmaskN]
      have h1 : (2 * b + 1) % 2 = 1 := by omega
      have h2 : (2 * b + 1) / 2 = b := by omega
      simp only [h1, h2]; simp
    have hs2 : s % 2 = 0 ∨ s % 2 = 1 := by omega
    have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hs2 with hs0 | hs1 <;> rcases hy2 with hy0 | hy1
    · have hodd0 : finSumInt (fun t : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) (2 * t.val + 1) y && popcountN (n + 1) (2 * t.val + 1) ≤ d then
            if isSubmaskN (n + 1) s (2 * t.val + 1) then mobiusCoeff d (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val + 1)) else 0
          else 0) = 0 := by
        have hz : ∀ t : Fin (2 ^ n), (if isSubmaskN (n + 1) (2 * t.val + 1) y && popcountN (n + 1) (2 * t.val + 1) ≤ d then
            if isSubmaskN (n + 1) s (2 * t.val + 1) then mobiusCoeff d (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val + 1)) else 0
          else 0) = 0 := by
          intro t; rw [hsub_odd, show (y % 2 == 1) = false by simp [hy0]]; rfl
        rw [finSumInt_congr hz, finSumInt_zero]
      rw [hodd0, Int.add_zero]
      have hpopY : popcountN (n + 1) y = popcountN n (y / 2) := by rw [popcountN, hy0, Nat.zero_add]
      have hpopS : popcountN (n + 1) s = popcountN n (s / 2) := by rw [popcountN, hs0, Nat.zero_add]
      have heven : finSumInt (fun t : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) (2 * t.val) y && popcountN (n + 1) (2 * t.val) ≤ d then
            if isSubmaskN (n + 1) s (2 * t.val) then mobiusCoeff d (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val)) else 0
          else 0) =
          finSumInt (fun t : Fin (2 ^ n) =>
            if isSubmaskN n t.val (y / 2) && popcountN n t.val ≤ d then
              if isSubmaskN n (s / 2) t.val then mobiusCoeff d (wBase + popcountN n (y / 2)) (popcountN n t.val) else 0
            else 0) := by
        refine finSumInt_congr fun t => ?_
        rw [hsub_even, hpop_even, hsub_to_even, hpopY, show (!(s % 2 == 1)) = true by simp [hs0], Bool.true_and]
      rw [heven, ih (s / 2) (y / 2) wBase d hsy_div, hpopY, hpopS]
    · have hpopY : popcountN (n + 1) y = 1 + popcountN n (y / 2) := by rw [popcountN, hy1]
      have hpopS : popcountN (n + 1) s = popcountN n (s / 2) := by rw [popcountN, hs0, Nat.zero_add]
      have hw : wBase + popcountN (n + 1) y = (wBase + 1) + popcountN n (y / 2) := by omega
      have heven : finSumInt (fun t : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) (2 * t.val) y && popcountN (n + 1) (2 * t.val) ≤ d then
            if isSubmaskN (n + 1) s (2 * t.val) then mobiusCoeff d (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val)) else 0
          else 0) =
          finSumInt (fun j : Fin (d + 1) =>
            if popcountN n (s / 2) ≤ j.val then
              mobiusCoeff d ((wBase + 1) + popcountN n (y / 2)) j.val *
              (choose (popcountN n (y / 2) - popcountN n (s / 2)) (j.val - popcountN n (s / 2)) : Int)
            else 0) := by
        rw [← ih (s / 2) (y / 2) (wBase + 1) d hsy_div]
        refine finSumInt_congr fun t => ?_
        rw [hsub_even, hpop_even, hsub_to_even, hw, show (!(s % 2 == 1)) = true by simp [hs0], Bool.true_and]
      have hodd : finSumInt (fun t : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) (2 * t.val + 1) y && popcountN (n + 1) (2 * t.val + 1) ≤ d then
            if isSubmaskN (n + 1) s (2 * t.val + 1) then mobiusCoeff d (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val + 1)) else 0
          else 0) =
          finSumInt (fun j : Fin (d + 1) =>
            if popcountN n (s / 2) + 1 ≤ j.val then
              mobiusCoeff d ((wBase + 1) + popcountN n (y / 2)) j.val *
              (choose (popcountN n (y / 2) - popcountN n (s / 2)) (j.val - 1 - popcountN n (s / 2)) : Int)
            else 0) := by
        cases d with
        | zero =>
          have hzL : ∀ t : Fin (2 ^ n), (if isSubmaskN (n + 1) (2 * t.val + 1) y && popcountN (n + 1) (2 * t.val + 1) ≤ 0 then
              if isSubmaskN (n + 1) s (2 * t.val + 1) then mobiusCoeff 0 (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val + 1)) else 0
            else 0) = 0 := by intro t; rw [hpop_odd]; simp
          rw [finSumInt_congr hzL, finSumInt_zero]
          simp only [finSumInt]
          have hno : ¬ (popcountN n (s / 2) + 1 ≤ 0) := by omega
          simp [hno]
        | succ d' =>
          have hmob_shift : ∀ (W k : Nat), mobiusCoeff (d' + 1) (W + 1) (k + 1) = mobiusCoeff d' W k := by
            intro W k; unfold mobiusCoeff
            have h1 : (W + 1) - (k + 1) - 1 = W - k - 1 := by omega
            have h2 : (d' + 1) - (k + 1) = d' - k := by omega
            rw [h1, h2]
          have hstep : finSumInt (fun t : Fin (2 ^ n) =>
              if isSubmaskN (n + 1) (2 * t.val + 1) y && popcountN (n + 1) (2 * t.val + 1) ≤ d' + 1 then
                if isSubmaskN (n + 1) s (2 * t.val + 1) then mobiusCoeff (d' + 1) (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val + 1)) else 0
              else 0) =
              finSumInt (fun t : Fin (2 ^ n) =>
                if isSubmaskN n t.val (y / 2) && popcountN n t.val ≤ d' then
                  if isSubmaskN n (s / 2) t.val then mobiusCoeff d' (wBase + popcountN n (y / 2)) (popcountN n t.val) else 0
                else 0) := by
            refine finSumInt_congr fun t => ?_
            rw [hsub_odd, show (y % 2 == 1) = true by simp [hy1], Bool.true_and, hpop_odd, hsub_to_odd]
            have hle_eq : decide (1 + popcountN n t.val ≤ d' + 1) = decide (popcountN n t.val ≤ d') := by
              by_cases h : popcountN n t.val ≤ d' <;> simp [h] <;> omega
            rw [hle_eq, hw, show (wBase + 1) + popcountN n (y / 2) = (wBase + popcountN n (y / 2)) + 1 by omega,
                Nat.add_comm 1 (popcountN n t.val), hmob_shift]
          rw [hstep, ih (s / 2) (y / 2) wBase d' hsy_div]
          have hno0 : ¬ (popcountN n (s / 2) + 1 ≤ 0) := by omega
          have hrhs : finSumInt (fun j : Fin (d' + 2) =>
              if popcountN n (s / 2) + 1 ≤ j.val then
                mobiusCoeff (d' + 1) ((wBase + 1) + popcountN n (y / 2)) j.val *
                (choose (popcountN n (y / 2) - popcountN n (s / 2)) (j.val - 1 - popcountN n (s / 2)) : Int)
              else 0) =
              (if popcountN n (s / 2) + 1 ≤ 0 then
                mobiusCoeff (d' + 1) ((wBase + 1) + popcountN n (y / 2)) 0 *
                (choose (popcountN n (y / 2) - popcountN n (s / 2)) (0 - 1 - popcountN n (s / 2)) : Int)
              else 0) +
              finSumInt (fun j : Fin (d' + 1) =>
                if popcountN n (s / 2) + 1 ≤ j.val + 1 then
                  mobiusCoeff (d' + 1) ((wBase + 1) + popcountN n (y / 2)) (j.val + 1) *
                  (choose (popcountN n (y / 2) - popcountN n (s / 2)) (j.val + 1 - 1 - popcountN n (s / 2)) : Int)
                else 0) := rfl
          rw [hrhs]
          simp only [hno0, ↓reduceIte, Int.zero_add]
          refine finSumInt_congr fun j => ?_
          by_cases hle : popcountN n (s / 2) ≤ j.val
          · have hle1 : popcountN n (s / 2) + 1 ≤ j.val + 1 := by omega
            simp only [hle, hle1, ↓reduceIte]
            rw [show (wBase + 1) + popcountN n (y / 2) = (wBase + popcountN n (y / 2)) + 1 by omega,
                hmob_shift, show j.val + 1 - 1 = j.val by omega]
          · have hle1 : ¬ (popcountN n (s / 2) + 1 ≤ j.val + 1) := by omega
            simp only [hle, hle1, ↓reduceIte]
      rw [heven, hodd, ← finSumInt_add]
      refine finSumInt_congr fun j => ?_
      rw [hw, hpopS]
      have hpop_le : popcountN n (s / 2) ≤ popcountN n (y / 2) := by
        have hmono : ∀ (m a b : Nat), isSubmaskN m a b = true → popcountN m a ≤ popcountN m b := by
          intro m; induction m with
          | zero => intro _ _ _; exact Nat.le_refl 0
          | succ m ihm =>
            intro a b h
            simp only [isSubmaskN, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                       beq_iff_eq, beq_eq_false_iff_ne] at h
            have hrec := ihm (a / 2) (b / 2) h.2
            rw [popcountN, popcountN]
            have : a % 2 = 0 ∨ a % 2 = 1 := by omega
            have : b % 2 = 0 ∨ b % 2 = 1 := by omega
            rcases h.1 with ha | hb <;> omega
        exact hmono n (s / 2) (y / 2) hsy_div
      have hsubY : popcountN (n + 1) y - popcountN n (s / 2) = (popcountN n (y / 2) - popcountN n (s / 2)) + 1 := by
        rw [hpopY]; omega
      rw [hsubY]
      by_cases hle : popcountN n (s / 2) ≤ j.val
      · by_cases hlt : popcountN n (s / 2) + 1 ≤ j.val
        · simp only [hle, hlt, ↓reduceIte]
          have hsub : j.val - popcountN n (s / 2) = (j.val - 1 - popcountN n (s / 2)) + 1 := by omega
          rw [hsub, choose]
          have hcast_add : ((choose (popcountN n (y / 2) - popcountN n (s / 2)) (j.val - 1 - popcountN n (s / 2)) +
              choose (popcountN n (y / 2) - popcountN n (s / 2)) ((j.val - 1 - popcountN n (s / 2)) + 1) : Nat) : Int) =
              (choose (popcountN n (y / 2) - popcountN n (s / 2)) (j.val - 1 - popcountN n (s / 2)) : Int) +
              (choose (popcountN n (y / 2) - popcountN n (s / 2)) ((j.val - 1 - popcountN n (s / 2)) + 1) : Int) := by omega
          rw [hcast_add, Int.mul_add, Int.add_comm]
        · have heq : j.val = popcountN n (s / 2) := by omega
          simp only [hle, hlt, ↓reduceIte, Int.add_zero]
          rw [heq, Nat.sub_self, choose, choose]
      · have hlt : ¬ (popcountN n (s / 2) + 1 ≤ j.val) := by omega
        simp only [hle, hlt, ↓reduceIte, Int.add_zero]
    · rcases hsy.1 with hne | hy1
      · exact (hne hs1).elim
      · omega
    · have heven0 : finSumInt (fun t : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) (2 * t.val) y && popcountN (n + 1) (2 * t.val) ≤ d then
            if isSubmaskN (n + 1) s (2 * t.val) then mobiusCoeff d (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val)) else 0
          else 0) = 0 := by
        have hz : ∀ t : Fin (2 ^ n), (if isSubmaskN (n + 1) (2 * t.val) y && popcountN (n + 1) (2 * t.val) ≤ d then
            if isSubmaskN (n + 1) s (2 * t.val) then mobiusCoeff d (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val)) else 0
          else 0) = 0 := by
          intro t; rw [hsub_to_even, show (!(s % 2 == 1)) = false by simp [hs1]]; simp
        rw [finSumInt_congr hz, finSumInt_zero]
      rw [heven0, Int.zero_add]
      have hpopY : popcountN (n + 1) y = 1 + popcountN n (y / 2) := by rw [popcountN, hy1]
      have hpopS : popcountN (n + 1) s = 1 + popcountN n (s / 2) := by rw [popcountN, hs1]
      cases d with
      | zero =>
        have hzL : ∀ t : Fin (2 ^ n), (if isSubmaskN (n + 1) (2 * t.val + 1) y && popcountN (n + 1) (2 * t.val + 1) ≤ 0 then
            if isSubmaskN (n + 1) s (2 * t.val + 1) then mobiusCoeff 0 (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val + 1)) else 0
          else 0) = 0 := by intro t; rw [hpop_odd]; simp
        rw [finSumInt_congr hzL, finSumInt_zero]
        simp only [finSumInt, hpopS]
        have hno : ¬ (1 + popcountN n (s / 2) ≤ 0) := by omega
        simp [hno]
      | succ d' =>
        have hmob_shift : ∀ (W k : Nat), mobiusCoeff (d' + 1) (W + 1) (k + 1) = mobiusCoeff d' W k := by
          intro W k; unfold mobiusCoeff
          have h1 : (W + 1) - (k + 1) - 1 = W - k - 1 := by omega
          have h2 : (d' + 1) - (k + 1) = d' - k := by omega
          rw [h1, h2]
        have hstep : finSumInt (fun t : Fin (2 ^ n) =>
            if isSubmaskN (n + 1) (2 * t.val + 1) y && popcountN (n + 1) (2 * t.val + 1) ≤ d' + 1 then
              if isSubmaskN (n + 1) s (2 * t.val + 1) then mobiusCoeff (d' + 1) (wBase + popcountN (n + 1) y) (popcountN (n + 1) (2 * t.val + 1)) else 0
            else 0) =
            finSumInt (fun t : Fin (2 ^ n) =>
              if isSubmaskN n t.val (y / 2) && popcountN n t.val ≤ d' then
                if isSubmaskN n (s / 2) t.val then mobiusCoeff d' (wBase + popcountN n (y / 2)) (popcountN n t.val) else 0
              else 0) := by
          refine finSumInt_congr fun t => ?_
          rw [hsub_odd, show (y % 2 == 1) = true by simp [hy1], Bool.true_and, hpop_odd, hsub_to_odd]
          have hle_eq : decide (1 + popcountN n t.val ≤ d' + 1) = decide (popcountN n t.val ≤ d') := by
            by_cases h : popcountN n t.val ≤ d' <;> simp [h] <;> omega
          rw [hle_eq, hpopY, show wBase + (1 + popcountN n (y / 2)) = (wBase + popcountN n (y / 2)) + 1 by omega,
              Nat.add_comm 1 (popcountN n t.val), hmob_shift]
        rw [hstep, ih (s / 2) (y / 2) wBase d' hsy_div]
        rw [hpopS, hpopY]
        have hno0 : ¬ (1 + popcountN n (s / 2) ≤ 0) := by omega
        have hrhs : finSumInt (fun j : Fin (d' + 2) =>
            if 1 + popcountN n (s / 2) ≤ j.val then
              mobiusCoeff (d' + 1) (wBase + (1 + popcountN n (y / 2))) j.val *
              (choose (1 + popcountN n (y / 2) - (1 + popcountN n (s / 2))) (j.val - (1 + popcountN n (s / 2))) : Int)
            else 0) =
            (if 1 + popcountN n (s / 2) ≤ 0 then
              mobiusCoeff (d' + 1) (wBase + (1 + popcountN n (y / 2))) 0 *
              (choose (1 + popcountN n (y / 2) - (1 + popcountN n (s / 2))) (0 - (1 + popcountN n (s / 2))) : Int)
            else 0) +
            finSumInt (fun j : Fin (d' + 1) =>
              if 1 + popcountN n (s / 2) ≤ j.val + 1 then
                mobiusCoeff (d' + 1) (wBase + (1 + popcountN n (y / 2))) (j.val + 1) *
                (choose (1 + popcountN n (y / 2) - (1 + popcountN n (s / 2))) (j.val + 1 - (1 + popcountN n (s / 2))) : Int)
              else 0) := rfl
        rw [hrhs]
        simp only [hno0, ↓reduceIte, Int.zero_add]
        refine finSumInt_congr fun j => ?_
        by_cases hle : popcountN n (s / 2) ≤ j.val
        · have hle1 : 1 + popcountN n (s / 2) ≤ j.val + 1 := by omega
          simp only [hle, hle1, ↓reduceIte]
          rw [show wBase + (1 + popcountN n (y / 2)) = (wBase + popcountN n (y / 2)) + 1 by omega,
              hmob_shift,
              show 1 + popcountN n (y / 2) - (1 + popcountN n (s / 2)) = popcountN n (y / 2) - popcountN n (s / 2) by omega,
              show j.val + 1 - (1 + popcountN n (s / 2)) = j.val - popcountN n (s / 2) by omega]
        · have hle1 : ¬ (1 + popcountN n (s / 2) ≤ j.val + 1) := by omega
          simp only [hle, hle1, ↓reduceIte]

/-- **Exact Degree-`≤ d` Möbius Extrapolation Theorem (`d ≤ 5`, `n ≤ 14`):**
For ANY degree-`≤ d` function `f : Nat → Int` on `{0, 1}^n` (`n ≤ 14, d ≤ 5`) and ANY
mask `y < 2^n` of Hamming weight `w > d`, the exact degree-`d` Möbius formula
reconstructs `f y` identically! -/
theorem degree_mobius_extrapolation {n d : Nat} (hn : n ≤ 14) (hd : d ≤ 5)
    {f : Nat → Int} (hdeg : HasDegreeLe n d f)
    {y : Nat} (hy : y < 2 ^ n) (hw : d < popcountN n y) :
    mobiusEval n d y f = f y := by
  obtain ⟨coef, hzero, hrep⟩ := hdeg
  unfold mobiusEval
  have hpop_le_n : ∀ m x, popcountN m x ≤ m := by
    intro m; induction m with
    | zero => intro _; exact Nat.le_refl 0
    | succ m ihm => intro x; unfold popcountN; have := ihm (x / 2); omega
  have hexp : finSumInt (fun t : Fin (2 ^ n) =>
      if isSubmaskN n t.val y && popcountN n t.val ≤ d then
        mobiusCoeff d (popcountN n y) (popcountN n t.val) * f t.val
      else 0) =
      finSumInt (fun t : Fin (2 ^ n) =>
        finSumInt (fun s : Fin (2 ^ n) =>
          coef s * (if isSubmaskN n t.val y && popcountN n t.val ≤ d then
            if isSubmaskN n s.val t.val then mobiusCoeff d (popcountN n y) (popcountN n t.val) else 0
          else 0))) := by
    refine finSumInt_congr fun t => ?_
    rw [hrep t.val t.isLt]
    by_cases ht : (isSubmaskN n t.val y && popcountN n t.val ≤ d) = true
    · simp only [ht, ↓reduceIte]
      rw [← finSumInt_mul_left]
      refine finSumInt_congr fun s => ?_
      by_cases hs : isSubmaskN n s.val t.val = true
      · simp only [hs, ↓reduceIte, Int.mul_comm]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte]
      have hz : ∀ s : Fin (2 ^ n), coef s * 0 = 0 := fun s => Int.mul_zero _
      rw [finSumInt_congr hz, finSumInt_zero]
  rw [hexp, finSumInt_comm, hrep y hy]
  refine finSumInt_congr fun s => ?_
  rw [finSumInt_mul_left]
  by_cases hsd : popcountN n s.val ≤ d
  · by_cases hsy : isSubmaskN n s.val y = true
    · simp only [hsy, ↓reduceIte]
      have hgen := finSumInt_indicator_mobius_general n s.val y 0 d hsy
      simp only [Nat.zero_add] at hgen
      rw [hgen]
      have hid : finSumInt (fun j : Fin (d + 1) =>
          if popcountN n s.val ≤ j.val then
            mobiusCoeff d (popcountN n y) j.val *
            (choose (popcountN n y - popcountN n s.val) (j.val - popcountN n s.val) : Int)
          else 0) =
          mobiusBinomSum (d - popcountN n s.val) (popcountN n y - popcountN n s.val) := by
        have hshift : ∀ (a k : Nat) (G : Nat → Int),
            finSumInt (fun j : Fin (a + k + 1) => if a ≤ j.val then G (j.val - a) else 0) =
            finSumInt (fun u : Fin (k + 1) => G u.val) := by
          intro a
          induction a with
          | zero =>
            intro k G
            have hcast : ∀ {p q : Nat} (h : p = q) (g : Fin q → Int),
                finSumInt (fun i : Fin p => g ⟨i.val, h ▸ i.isLt⟩) = finSumInt g := by
              intro p q h g; subst h; rfl
            have hz : k + 1 = 0 + k + 1 := by omega
            rw [← hcast hz]
            refine finSumInt_congr fun u => by simp
          | succ a iha =>
            intro k G
            have hcast : ∀ {p q : Nat} (h : p = q) (g : Fin q → Int),
                finSumInt (fun i : Fin p => g ⟨i.val, h ▸ i.isLt⟩) = finSumInt g := by
              intro p q h g; subst h; rfl
            have heq : (a + k + 1) + 1 = (a + 1) + k + 1 := by omega
            rw [← hcast heq]
            have hlhs : finSumInt (fun i : Fin ((a + k + 1) + 1) =>
                if a + 1 ≤ i.val then G (i.val - (a + 1)) else 0) =
                (if a + 1 ≤ 0 then G (0 - (a + 1)) else 0) +
                finSumInt (fun j : Fin (a + k + 1) =>
                  if a + 1 ≤ j.val + 1 then G (j.val + 1 - (a + 1)) else 0) := rfl
            rw [hlhs]
            have hno0 : ¬ (a + 1 ≤ 0) := by omega
            simp only [hno0, ↓reduceIte, Int.zero_add]
            rw [← iha k G]
            refine finSumInt_congr fun j => ?_
            by_cases hle : a ≤ j.val
            · have hle1 : a + 1 ≤ j.val + 1 := by omega
              simp only [hle, hle1, ↓reduceIte, show j.val + 1 - (a + 1) = j.val - a by omega]
            · have hle1 : ¬ (a + 1 ≤ j.val + 1) := by omega
              simp only [hle, hle1, ↓reduceIte]
        have hd_eq : popcountN n s.val + (d - popcountN n s.val) + 1 = d + 1 := by omega
        have hcast : ∀ {p q : Nat} (h : p = q) (g : Fin q → Int),
            finSumInt (fun i : Fin p => g ⟨i.val, h ▸ i.isLt⟩) = finSumInt g := by
          intro p q h g; subst h; rfl
        rw [← hcast hd_eq]
        have hres := hshift (popcountN n s.val) (d - popcountN n s.val) (fun u =>
          mobiusCoeff (d - popcountN n s.val) (popcountN n y - popcountN n s.val) u *
          (choose (popcountN n y - popcountN n s.val) u : Int))
        have heq_f : finSumInt (fun j : Fin (popcountN n s.val + (d - popcountN n s.val) + 1) =>
            if popcountN n s.val ≤ j.val then
              mobiusCoeff d (popcountN n y) j.val *
              (choose (popcountN n y - popcountN n s.val) (j.val - popcountN n s.val) : Int)
            else 0) =
            finSumInt (fun j : Fin (popcountN n s.val + (d - popcountN n s.val) + 1) =>
              if popcountN n s.val ≤ j.val then
                mobiusCoeff (d - popcountN n s.val) (popcountN n y - popcountN n s.val) (j.val - popcountN n s.val) *
                (choose (popcountN n y - popcountN n s.val) (j.val - popcountN n s.val) : Int)
              else 0) := by
          refine finSumInt_congr fun j => ?_
          by_cases hle : popcountN n s.val ≤ j.val
          · simp only [hle, ↓reduceIte]
            unfold mobiusCoeff
            have h1 : popcountN n y - j.val - 1 = (popcountN n y - popcountN n s.val) - (j.val - popcountN n s.val) - 1 := by omega
            have h2 : d - j.val = (d - popcountN n s.val) - (j.val - popcountN n s.val) := by omega
            rw [h1, h2]
          · simp only [hle, ↓reduceIte]
        rw [heq_f, hres]; rfl
      rw [hid]
      have hpy := hpop_le_n n y
      have h1 := binom_mobius_id ⟨d - popcountN n s.val, by omega⟩ ⟨popcountN n y - popcountN n s.val, by omega⟩ (by dsimp only; omega)
      rw [h1, Int.mul_one]
    · simp only [hsy, Bool.false_eq_true, ↓reduceIte]
      have hz : ∀ t : Fin (2 ^ n), (if isSubmaskN n t.val y && popcountN n t.val ≤ d then
          if isSubmaskN n s.val t.val then mobiusCoeff d (popcountN n y) (popcountN n t.val) else 0
        else 0) = 0 := by
        intro t
        by_cases ht : (isSubmaskN n t.val y && popcountN n t.val ≤ d) = true
        · simp only [ht, ↓reduceIte]
          simp only [Bool.and_eq_true] at ht
          have hnst : isSubmaskN n s.val t.val = false := by
            cases hst : isSubmaskN n s.val t.val
            · rfl
            · exfalso
              have htr := isSubmaskN_trans n s.val t.val y hst ht.1
              exact hsy htr
          simp [hnst]
        · simp [ht]
      rw [finSumInt_congr hz, finSumInt_zero, Int.mul_zero]
  · -- |s| > d ⇒ coef s = 0
    rw [hzero s (by omega), Int.zero_mul]
    by_cases hsy : isSubmaskN n s.val y = true <;> simp [hsy]

/-! ## Section 2: Exact Integer GCD Tightening Soundness -/

/-- **GCD-Tightening Theorem:** If `g ≥ 2`, `S = g * Q`, and `S + c ∈ {0, 1}`, then
`c % g ∈ {0, 1}` and `Q = -(c - c % g) / g` (exact equality row!). -/
theorem gcd_tighten_sound {g Q c : Int} (hg : 2 ≤ g)
    (h01 : g * Q + c = 0 ∨ g * Q + c = 1) :
    (c % g = 0 ∨ c % g = 1) ∧ Q = -(c - c % g) / g := by
  have hdiv_eq : g * (c / g) + c % g = c := Int.mul_ediv_add_emod c g
  rcases h01 with h0 | h1
  · have hm : c % g = 0 := by
      have : (g * Q + c) % g = 0 := by rw [h0]; rfl
      rw [Int.add_emod, Int.mul_emod_right, Int.zero_add, Int.emod_emod] at this
      exact this
    refine ⟨Or.inl hm, ?_⟩
    have hq : g * (Q + c / g) = 0 := by rw [Int.mul_add]; omega
    have hq0 : Q + c / g = 0 := by
      rcases Int.mul_eq_zero.mp hq with h | h
      · omega
      · exact h
    have hnum : -(c - c % g) = g * (-(c / g)) := by rw [Int.mul_neg]; omega
    rw [hnum, Int.mul_ediv_cancel_left _ (by omega)]; omega
  · have hm : c % g = 1 := by
      have : (g * Q + c) % g = 1 % g := by rw [h1]
      rw [Int.add_emod, Int.mul_emod_right, Int.zero_add, Int.emod_emod] at this
      have h1m : (1 : Int) % g = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [h1m] at this
      exact this
    refine ⟨Or.inr hm, ?_⟩
    have hq : g * (Q + c / g) = 0 := by rw [Int.mul_add]; omega
    have hq0 : Q + c / g = 0 := by
      rcases Int.mul_eq_zero.mp hq with h | h
      · omega
      · exact h
    have hnum : -(c - c % g) = g * (-(c / g)) := by rw [Int.mul_neg]; omega
    rw [hnum, Int.mul_ediv_cancel_left _ (by omega)]; omega

/-! ## Section 3: Base-`2^64` GMP-`Nat` Limb-Packed Farkas Branch-and-Bound Engine -/

/-- Limb base `B = 2^64`. Every accumulated weighted limb across all 26 degree-14 leaves
is `< 10^17 < 2^64`, guaranteeing ZERO carry between limbs! -/
def FBASE : Nat := 18446744073709551616

theorem fbase_pos : 0 < FBASE := by decide

/-- Extract limb `j` of a base-`FBASE` packed `Nat`. -/
def limb (v j : Nat) : Nat := (v / (FBASE ^ j)) % FBASE

/-- Every limb of `v` is at most `M`. -/
def LimbBounded (M v : Nat) : Prop := ∀ j : Nat, limb v j ≤ M

/-- Zero-carry limb addition theorem: if `u ≤ M1` and `v ≤ M2` limbwise and `M1 + M2 < FBASE`,
then every limb of `u + v` is the exact sum of the limbs of `u` and `v`! -/
theorem limb_add {u v M1 M2 : Nat} (hu : LimbBounded M1 u) (hv : LimbBounded M2 v)
    (hsum : M1 + M2 < FBASE) :
    LimbBounded (M1 + M2) (u + v) ∧ ∀ j : Nat, limb (u + v) j = limb u j + limb v j := by
  have hmain : ∀ (k a b : Nat), LimbBounded M1 a → LimbBounded M2 b →
      (a + b) / FBASE ^ k = a / FBASE ^ k + b / FBASE ^ k ∧
      (a + b) % FBASE ^ k = a % FBASE ^ k + b % FBASE ^ k := by
    intro k
    induction k with
    | zero => intro a b _ _; simp [Nat.pow_zero, Nat.mod_one]
    | succ k ih =>
      intro a b ha hb
      have hdiv_b : ∀ x M, LimbBounded M x → LimbBounded M (x / FBASE) := by
        intro x M hx j
        unfold LimbBounded at hx
        unfold limb at hx ⊢
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        exact hx (j + 1)
      have ha0 : a % FBASE ≤ M1 := by simpa [limb] using ha 0
      have hb0 : b % FBASE ≤ M2 := by simpa [limb] using hb 0
      have h0_lt : a % FBASE + b % FBASE < FBASE := by omega
      have hrec := ih (a / FBASE) (b / FBASE) (hdiv_b a M1 ha) (hdiv_b b M2 hb)
      have ha_eq : FBASE * (a / FBASE) + a % FBASE = a := Nat.div_add_mod a FBASE
      have hb_eq : FBASE * (b / FBASE) + b % FBASE = b := Nat.div_add_mod b FBASE
      have hab_eq : a + b = FBASE * (a / FBASE + b / FBASE) + (a % FBASE + b % FBASE) := by
        rw [Nat.mul_add]; omega
      have hab_div : (a + b) / FBASE = a / FBASE + b / FBASE := by
        rw [hab_eq, Nat.add_comm, Nat.add_mul_div_left _ _ fbase_pos, Nat.div_eq_of_lt h0_lt, Nat.zero_add]
      have hab_mod : (a + b) % FBASE = a % FBASE + b % FBASE := by
        rw [hab_eq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0_lt]
      constructor
      · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
            hab_div, hrec.1]
      · have hmod_step : ∀ x, x % (FBASE * FBASE ^ k) = FBASE * ((x / FBASE) % FBASE ^ k) + x % FBASE := by
          intro x
          have h1 := Nat.div_add_mod x FBASE
          have h2 := Nat.div_add_mod (x / FBASE) (FBASE ^ k)
          have h3 := Nat.div_add_mod x (FBASE * FBASE ^ k)
          have h4 : x / (FBASE * FBASE ^ k) = (x / FBASE) / FBASE ^ k := (Nat.div_div_eq_div_mul x FBASE (FBASE ^ k)).symm
          have h5 : FBASE * (FBASE ^ k * ((x / FBASE) / FBASE ^ k) + (x / FBASE) % FBASE ^ k) + x % FBASE = x := by
            rw [h2]; exact h1
          rw [Nat.mul_add, ← Nat.mul_assoc] at h5
          rw [← h4] at h5
          omega
        rw [Nat.pow_succ', hmod_step (a + b), hmod_step a, hmod_step b, hab_div, hab_mod, hrec.2, Nat.mul_add]
        omega
  have hlimb : ∀ j : Nat, limb (u + v) j = limb u j + limb v j := by
    intro j
    have hj := (hmain j u v hu hv).1
    have hju : (u / FBASE ^ j) % FBASE ≤ M1 := hu j
    have hjv : (v / FBASE ^ j) % FBASE ≤ M2 := hv j
    unfold limb; rw [hj]
    have hq_u := Nat.div_add_mod (u / FBASE ^ j) FBASE
    have hq_v := Nat.div_add_mod (v / FBASE ^ j) FBASE
    have heq : u / FBASE ^ j + v / FBASE ^ j =
        FBASE * ((u / FBASE ^ j) / FBASE + (v / FBASE ^ j) / FBASE) +
        ((u / FBASE ^ j) % FBASE + (v / FBASE ^ j) % FBASE) := by rw [Nat.mul_add]; omega
    rw [heq, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  refine ⟨fun j => ?_, hlimb⟩
  rw [hlimb j]; have := hu j; have := hv j; omega

/-- Zero-carry scalar multiplication theorem: if `u ≤ M` limbwise and `c * M < FBASE`,
then every limb of `c * u` is `c * limb u j`! -/
theorem limb_mul {c u M : Nat} (hu : LimbBounded M u) (hcm : c * M < FBASE) :
    LimbBounded (c * M) (c * u) ∧ ∀ j : Nat, limb (c * u) j = c * limb u j := by
  induction c with
  | zero =>
    refine ⟨fun j => by simp [limb], fun j => by simp [limb]⟩
  | succ c ih =>
    have hcm' : c * M < FBASE := by rw [Nat.succ_mul] at hcm; omega
    obtain ⟨hb, hl⟩ := ih hcm'
    have hadd := limb_add hb hu (by rw [Nat.succ_mul] at hcm; omega)
    simp only [Nat.succ_mul]
    refine ⟨hadd.1, fun j => by rw [hadd.2 j, hl j]⟩

/-- Packed linear constraint row: `∑ a_j x_j ≥ rhs` (or `= rhs` if `isEq = true`),
with `a_j = limb posVec j - limb negVec j` and `max_j |a_j| ≤ maxC`. -/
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

theorem RowTree.get?_All {α : Type} {P : α → Prop} :
    ∀ {t : RowTree α} {i : Nat} {v : α}, t.All P → t.get? i = some v → P v
  | .empty, _, _, _, h => by cases h
  | .node _ _ _, 0, _, hall, h => by cases h; exact hall.1
  | .node _ _ _, n + 1, _, hall, h => by
      simp only [RowTree.get?] at h
      by_cases hn : (n % 2 == 0) = true
      · simp only [hn, ↓reduceIte] at h
        exact RowTree.get?_All hall.2.1 h
      · simp only [hn, Bool.false_eq_true, ↓reduceIte] at h
        exact RowTree.get?_All hall.2.2 h

theorem RowTree.allBool_sound {α : Type} {p : α → Bool} :
    ∀ {t : RowTree α}, t.allBool p = true → t.All (fun v => p v = true)
  | .empty, _ => trivial
  | .node _ _ _, h => by
      simp only [RowTree.allBool, Bool.and_eq_true] at h
      exact ⟨h.1.1, RowTree.allBool_sound h.1.2, RowTree.allBool_sound h.2⟩

theorem RowTree.allBool_node {α : Type} {p : α → Bool} {v : α} {l r : RowTree α}
    (hv : p v = true) (hl : l.allBool p = true) (hr : r.allBool p = true) :
    (RowTree.node v l r).allBool p = true := by
  simp only [RowTree.allBool, hv, hl, hr, Bool.and_self]

/-- Balanced binary tree of Farkas multipliers `(rowIndex, multiplier)` for `O(log M)`
kernel stack depth (`≤ 8` for 165 multipliers — ZERO `maxRecDepth`!). -/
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

theorem fbase_eq_pow64 : FBASE = 2 ^ 64 := by decide

/-- Closed-form geometric-series identity for `mask48 k` avoiding linear kernel unfolding. -/
theorem mask48_mul_eq : ∀ k : Nat,
    mask48 k * (FBASE - 1) = (FBASE - 65536) * (FBASE ^ k - 1)
  | 0 => by simp [mask48]
  | k + 1 => by
    have ih := mask48_mul_eq k
    have hpow : 1 ≤ FBASE ^ k := Nat.one_le_pow k FBASE fbase_pos
    have hfb1 : 1 ≤ FBASE := by decide
    unfold mask48
    rw [Nat.add_mul, Nat.mul_assoc, ih, Nat.pow_succ]
    have h1 : (FBASE - 1) + FBASE * (FBASE ^ k - 1) = FBASE ^ k * FBASE - 1 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm FBASE (FBASE ^ k)]
      have hle : FBASE ≤ FBASE ^ k * FBASE := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right FBASE hpow
      omega
    calc (FBASE - 65536) * (FBASE - 1) + FBASE * ((FBASE - 65536) * (FBASE ^ k - 1))
        = (FBASE - 65536) * (FBASE - 1) + (FBASE - 65536) * (FBASE * (FBASE ^ k - 1)) := by
            rw [Nat.mul_left_comm]
      _ = (FBASE - 65536) * ((FBASE - 1) + FBASE * (FBASE ^ k - 1)) := by
            rw [← Nat.mul_add]
      _ = (FBASE - 65536) * (FBASE ^ k * FBASE - 1) := by rw [h1]

/-- `O(1)` GMP multiplication check for `m = mask48 k` given `b = FBASE ^ k`. -/
theorem mask48_of_bound_mul_eq {k b m : Nat} (hb : b = FBASE ^ k)
    (h : m * (FBASE - 1) = (FBASE - 65536) * (b - 1)) : m = mask48 k :=
  Nat.eq_of_mul_eq_mul_right (by decide : 0 < FBASE - 1) ((hb ▸ h).trans (mask48_mul_eq k).symm)

private theorem mask48_testBit : ∀ (k j b : Nat),
    j < k → 16 ≤ b → b < 64 → (mask48 k).testBit (b + 64 * j) = true := by
  intro k
  induction k with
  | zero => intro _ _ hj; omega
  | succ k ih =>
    intro j b hj hb16 hb64
    unfold mask48
    have ha_lt : 2 ^ 64 - 65536 < 2 ^ 64 := by decide
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.add_zero]
      have hmod : ((FBASE - 65536) + FBASE * mask48 k) % 2 ^ 64 = FBASE - 65536 := by
        rw [fbase_eq_pow64, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
      have htb := Nat.testBit_mod_two_pow ((FBASE - 65536) + FBASE * mask48 k) 64 b
      rw [hmod] at htb
      have hdec : decide (b < 64) = true := decide_eq_true hb64
      rw [hdec, Bool.true_and] at htb
      rw [← htb]
      have hfin : ∀ (x : Fin 64), 16 ≤ x.val → (FBASE - 65536).testBit x.val = true := by decide
      exact hfin ⟨b, hb64⟩ hb16
    | succ j' =>
      have hdiv : ((FBASE - 65536) + FBASE * mask48 k) / 2 ^ 64 = mask48 k := by
        rw [fbase_eq_pow64, Nat.add_mul_div_left _ _ (by decide : 0 < 2 ^ 64),
            Nat.div_eq_of_lt ha_lt, Nat.zero_add]
      have hshift : b + 64 * (j' + 1) = (b + 64 * j') + 64 := by omega
      rw [hshift, ← Nat.testBit_div_two_pow, hdiv]
      exact ih j' b (by omega) hb16 hb64

private theorem swar_limb_bound {nVars v : Nat}
    (hlt : v < FBASE ^ nVars) (hland : v &&& mask48 nVars = 0) :
    LimbBounded 65535 v := by
  intro j
  by_cases hj : j < nVars
  · have hlt16 : limb v j < 2 ^ 16 := by
      apply Nat.lt_pow_two_of_testBit
      intro b hb16
      unfold limb
      rw [fbase_eq_pow64, ← Nat.pow_mul, Nat.testBit_mod_two_pow]
      by_cases hb64 : b < 64
      · simp only [decide_eq_true hb64, Bool.true_and, Nat.testBit_div_two_pow]
        have hzero : (v &&& mask48 nVars).testBit (b + 64 * j) = false := by
          rw [hland]; exact Nat.zero_testBit _
        rw [Nat.testBit_and, mask48_testBit nVars j b hj hb16 hb64, Bool.and_true] at hzero
        exact hzero
      · simp only [decide_eq_false hb64, Bool.false_and]
    omega
  · unfold limb
    have hpow : FBASE ^ nVars ≤ FBASE ^ j := Nat.pow_le_pow_right fbase_pos (by omega)
    rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hlt hpow), Nat.zero_mod]
    omega

private theorem checkRowFast_sound {nVars : Nat} {r : PackedRow}
    (h : checkRowFast (FBASE ^ nVars) (mask48 nVars) r = true) :
    LimbBounded r.maxC r.posVec ∧ LimbBounded r.maxC r.negVec := by
  simp only [checkRowFast, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hmc, hpl⟩, hnl⟩, hpa⟩, hna⟩ := h
  have hp := swar_limb_bound hpl hpa
  have hn := swar_limb_bound hnl hna
  exact ⟨fun j => Nat.le_trans (hp j) hmc, fun j => Nat.le_trans (hn j) hmc⟩

private theorem checkVecBound_sound (maxC : Nat) : ∀ (n v : Nat),
    checkVecBound maxC n v = true → LimbBounded maxC v := by
  intro n
  induction n with
  | zero =>
    intro v hv j
    simp only [checkVecBound, beq_iff_eq] at hv; subst hv; simp [limb]
  | succ n ih =>
    intro v hv j
    simp only [checkVecBound] at hv
    by_cases hle : v % FBASE ≤ maxC
    · simp only [hle, ↓reduceIte] at hv
      cases j with
      | zero => simpa [limb] using hle
      | succ j =>
        unfold limb
        rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
        exact ih (v / FBASE) hv j
    · simp only [hle, ↓reduceIte] at hv; cases hv

private theorem checkVecDC_sound (maxC : Nat) : ∀ (fuel n v : Nat),
    checkVecDC maxC fuel n v = true → LimbBounded maxC v := by
  intro fuel
  induction fuel with
  | zero => intro n v hv; exact checkVecBound_sound maxC n v hv
  | succ fuel ih =>
    intro n v hv
    unfold checkVecDC at hv
    by_cases hle : n ≤ 8
    · simp only [hle, ↓reduceIte] at hv
      exact checkVecBound_sound maxC n v hv
    · simp only [hle, ↓reduceIte, Bool.and_eq_true] at hv
      have hlo := ih (n / 2) (v % FBASE ^ (n / 2)) hv.1
      have hhi := ih (n - n / 2) (v / FBASE ^ (n / 2)) hv.2
      intro j
      by_cases hj : j < n / 2
      · have heq : limb v j = limb (v % FBASE ^ (n / 2)) j := by
          unfold limb
          have hpow : FBASE ^ (n / 2) = (FBASE ^ j * FBASE) * FBASE ^ (n / 2 - j - 1) := by
            rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
          have h1 : v = FBASE ^ j * (FBASE * (FBASE ^ (n / 2 - j - 1) * (v / FBASE ^ (n / 2)))) + v % FBASE ^ (n / 2) := by
            calc v = FBASE ^ (n / 2) * (v / FBASE ^ (n / 2)) + v % FBASE ^ (n / 2) := (Nat.div_add_mod v (FBASE ^ (n / 2))).symm
              _ = ((FBASE ^ j * FBASE) * FBASE ^ (n / 2 - j - 1)) * (v / FBASE ^ (n / 2)) + v % FBASE ^ (n / 2) := by rw [hpow]
              _ = FBASE ^ j * (FBASE * (FBASE ^ (n / 2 - j - 1) * (v / FBASE ^ (n / 2)))) + v % FBASE ^ (n / 2) := by ac_rfl
          have hdiv : v / FBASE ^ j = FBASE * (FBASE ^ (n / 2 - j - 1) * (v / FBASE ^ (n / 2))) + (v % FBASE ^ (n / 2)) / FBASE ^ j := by
            conv => lhs; rw [h1]
            rw [Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos fbase_pos), Nat.add_comm]
          rw [hdiv, Nat.add_comm, Nat.add_mul_mod_self_left]
        rw [heq]; exact hlo j
      · have heq : limb v j = limb (v / FBASE ^ (n / 2)) (j - n / 2) := by
          unfold limb
          rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, show n / 2 + (j - n / 2) = j by omega]
        rw [heq]; exact hhi (j - n / 2)

/-- Boolean assignment `x` respects bitmask fixings `(f0, f1)`. -/
def RespectsFix (nVars f0 f1 : Nat) (x : Fin nVars → Bool) : Prop :=
  (∀ j : Fin nVars, (f0 / (2 ^ j.val)) % 2 = 1 → x j = false) ∧
  (∀ j : Fin nVars, (f1 / (2 ^ j.val)) % 2 = 1 → x j = true)

private theorem ubLoop_sound (nVars : Nat) (x : Fin nVars → Bool) :
    ∀ (k j0 wp wn f0 f1 : Nat) (acc : Int) (hle : j0 + k ≤ nVars),
      (∀ i : Fin k, (f0 / 2 ^ i.val) % 2 = 1 → x ⟨j0 + i.val, by omega⟩ = false) →
      (∀ i : Fin k, (f1 / 2 ^ i.val) % 2 = 1 → x ⟨j0 + i.val, by omega⟩ = true) →
      acc + finSumInt (fun i : Fin k =>
        ((limb wp i.val : Int) - (limb wn i.val : Int)) *
        (if x ⟨j0 + i.val, by omega⟩ then 1 else 0)) ≤
      ubLoop k wp wn f0 f1 acc := by
  intro k
  induction k with
  | zero =>
    intro j0 wp wn f0 f1 acc _ _ _; simp only [finSumInt, ubLoop, Int.add_zero]; exact Int.le_refl _
  | succ k ih =>
    intro j0 wp wn f0 f1 acc hle hf0_all hf1_all
    simp only [finSumInt, ubLoop]
    have hrec := ih (j0 + 1) (wp / FBASE) (wn / FBASE) (f0 / 2) (f1 / 2) (ubStep wp wn f0 f1 acc)
      (by omega)
      (fun i hi => by
        have h1 : (f0 / 2 ^ i.succ.val) % 2 = 1 := by
          simp only [Fin.succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact hi
        have h2 := hf0_all i.succ h1
        have hidx : (⟨j0 + i.succ.val, by omega⟩ : Fin nVars) = ⟨(j0 + 1) + i.val, by omega⟩ := by
          apply Fin.ext; simp only [Fin.succ]; omega
        rwa [← hidx])
      (fun i hi => by
        have h1 : (f1 / 2 ^ i.succ.val) % 2 = 1 := by
          simp only [Fin.succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact hi
        have h2 := hf1_all i.succ h1
        have hidx : (⟨j0 + i.succ.val, by omega⟩ : Fin nVars) = ⟨(j0 + 1) + i.val, by omega⟩ := by
          apply Fin.ext; simp only [Fin.succ]; omega
        rwa [← hidx])
    have hshift : finSumInt (fun i : Fin k =>
        ((limb wp i.succ.val : Int) - (limb wn i.succ.val : Int)) *
        (if x ⟨j0 + i.succ.val, by omega⟩ then 1 else 0)) =
        finSumInt (fun i : Fin k =>
        ((limb (wp / FBASE) i.val : Int) - (limb (wn / FBASE) i.val : Int)) *
        (if x ⟨(j0 + 1) + i.val, by omega⟩ then 1 else 0)) := by
      refine finSumInt_congr fun i => ?_
      have hl : ∀ v, limb v i.succ.val = limb (v / FBASE) i.val := fun v => by
        unfold limb; simp only [Fin.succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      rw [hl wp, hl wn]
      have hidx : (⟨j0 + i.succ.val, by omega⟩ : Fin nVars) = ⟨(j0 + 1) + i.val, by omega⟩ := by
        apply Fin.ext; simp only [Fin.succ]; omega
      rw [hidx]
    rw [hshift]
    have h0 : acc + ((limb wp 0 : Int) - (limb wn 0 : Int)) * (if x ⟨j0, by omega⟩ then 1 else 0) ≤
        ubStep wp wn f0 f1 acc := by
      unfold ubStep limb
      simp only [Nat.pow_zero, Nat.div_one]
      by_cases hf1 : (f1 % 2 == 1) = true
      · simp only [hf1, ↓reduceIte]
        have hx1 : x ⟨j0, by omega⟩ = true := by
          have := hf1_all ⟨0, Nat.zero_lt_succ k⟩ (by simpa [beq_iff_eq] using hf1)
          simpa using this
        simp only [hx1, ↓reduceIte, Int.mul_one]; exact Int.le_refl _
      · simp only [hf1, Bool.false_eq_true, ↓reduceIte]
        by_cases hf0 : (f0 % 2 == 1) = true
        · simp only [hf0, ↓reduceIte]
          have hx0 : x ⟨j0, by omega⟩ = false := by
            have := hf0_all ⟨0, Nat.zero_lt_succ k⟩ (by simpa [beq_iff_eq] using hf0)
            simpa using this
          simp only [hx0, Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero]; exact Int.le_refl _
        · simp only [hf0, Bool.false_eq_true, ↓reduceIte]
          cases x ⟨j0, by omega⟩
          · simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.add_zero]
            split <;> omega
          · simp only [↓reduceIte, Int.mul_one]
            split <;> omega
    simp only [Nat.add_zero]
    omega

private theorem finSumInt_split : ∀ (a b : Nat) (g : Fin (a + b) → Int),
    finSumInt g =
      finSumInt (fun i : Fin a => g ⟨i.val, by omega⟩) +
      finSumInt (fun j : Fin b => g ⟨a + j.val, by omega⟩) := by
  intro a
  induction a with
  | zero =>
    intro b g
    have hcast : ∀ {p q : Nat} (h : p = q) (f : Fin q → Int),
        finSumInt (fun i : Fin p => f ⟨i.val, h ▸ i.isLt⟩) = finSumInt f := by
      intro p q h f; subst h; rfl
    have heq : b = 0 + b := by omega
    rw [← hcast heq g]
    simp only [finSumInt, Int.zero_add]
    exact finSumInt_congr fun j => congrArg g (Fin.ext (by dsimp only; omega))
  | succ a ih =>
    intro b g
    have hcast : ∀ {p q : Nat} (h : p = q) (f : Fin q → Int),
        finSumInt (fun i : Fin p => f ⟨i.val, h ▸ i.isLt⟩) = finSumInt f := by
      intro p q h f; subst h; rfl
    have heq : (a + b) + 1 = (a + 1) + b := by omega
    rw [← hcast heq g]
    have hlhs : finSumInt (fun i : Fin ((a + b) + 1) => g ⟨i.val, heq ▸ i.isLt⟩) =
        g ⟨0, by omega⟩ + finSumInt (fun i : Fin (a + b) => g ⟨i.val + 1, by omega⟩) := rfl
    rw [hlhs, ih b (fun i => g ⟨i.val + 1, by omega⟩)]
    have hrhs : finSumInt (fun i : Fin (a + 1) => g ⟨i.val, by omega⟩) =
        g ⟨0, by omega⟩ + finSumInt (fun i : Fin a => g ⟨i.val + 1, by omega⟩) := rfl
    rw [hrhs]
    have htail : finSumInt (fun j : Fin b => g ⟨(a + j.val) + 1, by omega⟩) =
        finSumInt (fun j : Fin b => g ⟨(a + 1) + j.val, by omega⟩) :=
      finSumInt_congr fun j => congrArg g (Fin.ext (by dsimp only; omega))
    rw [htail]; dsimp only; omega

private theorem ubDC_sound (nVars : Nat) (x : Fin nVars → Bool) :
    ∀ (fuel k j0 wp wn f0 f1 : Nat) (hle : j0 + k ≤ nVars),
      (∀ i : Fin k, (f0 / 2 ^ i.val) % 2 = 1 → x ⟨j0 + i.val, by omega⟩ = false) →
      (∀ i : Fin k, (f1 / 2 ^ i.val) % 2 = 1 → x ⟨j0 + i.val, by omega⟩ = true) →
      finSumInt (fun i : Fin k =>
        ((limb wp i.val : Int) - (limb wn i.val : Int)) *
        (if x ⟨j0 + i.val, by omega⟩ then 1 else 0)) ≤
      ubDC fuel k wp wn f0 f1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro k j0 wp wn f0 f1 hle hf0 hf1
    have h := ubLoop_sound nVars x k j0 wp wn f0 f1 0 hle hf0 hf1
    simpa only [ubDC, Int.zero_add] using h
  | succ fuel ih =>
    intro k j0 wp wn f0 f1 hle hf0 hf1
    unfold ubDC
    by_cases hk : k ≤ 8
    · simp only [hk, ↓reduceIte]
      have h := ubLoop_sound nVars x k j0 wp wn f0 f1 0 hle hf0 hf1
      simpa only [Int.zero_add] using h
    · simp only [hk, ↓reduceIte]
      have hcast : ∀ {p q : Nat} (e : p = q) (g : Fin q → Int),
          finSumInt (fun i : Fin p => g ⟨i.val, e ▸ i.isLt⟩) = finSumInt g := by
        intro p q e g; subst e; rfl
      have hk_eq : k / 2 + (k - k / 2) = k := by omega
      rw [← hcast hk_eq]
      rw [finSumInt_split (k / 2) (k - k / 2)]
      have h1 := ih (k / 2) j0 wp wn f0 f1 (by omega)
        (fun i hi => hf0 ⟨i.val, by omega⟩ hi)
        (fun i hi => hf1 ⟨i.val, by omega⟩ hi)
      have h2 := ih (k - k / 2) (j0 + k / 2) (wp / FBASE ^ (k / 2)) (wn / FBASE ^ (k / 2)) (f0 / 2 ^ (k / 2)) (f1 / 2 ^ (k / 2)) (by omega)
        (fun i hi => by
          have hb : (f0 / 2 ^ (k / 2 + i.val)) % 2 = 1 := by
            rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]; exact hi
          have hx := hf0 ⟨k / 2 + i.val, by omega⟩ hb
          have hidx : (⟨j0 + (k / 2 + i.val), by omega⟩ : Fin nVars) = ⟨(j0 + k / 2) + i.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [← hidx])
        (fun i hi => by
          have hb : (f1 / 2 ^ (k / 2 + i.val)) % 2 = 1 := by
            rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]; exact hi
          have hx := hf1 ⟨k / 2 + i.val, by omega⟩ hb
          have hidx : (⟨j0 + (k / 2 + i.val), by omega⟩ : Fin nVars) = ⟨(j0 + k / 2) + i.val, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rwa [← hidx])
      have h2_eq : finSumInt (fun i : Fin (k - k / 2) =>
          ((limb wp (k / 2 + i.val) : Int) - (limb wn (k / 2 + i.val) : Int)) *
          (if x ⟨j0 + (k / 2 + i.val), by omega⟩ then 1 else 0)) =
          finSumInt (fun i : Fin (k - k / 2) =>
          ((limb (wp / FBASE ^ (k / 2)) i.val : Int) - (limb (wn / FBASE ^ (k / 2)) i.val : Int)) *
          (if x ⟨(j0 + k / 2) + i.val, by omega⟩ then 1 else 0)) := by
        refine finSumInt_congr fun i => ?_
        have hl : ∀ v, limb v (k / 2 + i.val) = limb (v / FBASE ^ (k / 2)) i.val := fun v => by
          unfold limb; rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
        rw [hl wp, hl wn]
        have hidx : (⟨j0 + (k / 2 + i.val), by omega⟩ : Fin nVars) = ⟨(j0 + k / 2) + i.val, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hidx]
      dsimp only
      rw [h2_eq]
      omega

private theorem accumTree_sound (rows : RowTree PackedRow) (nVars : Nat)
    (hwf : rows.All (fun r => LimbBounded r.maxC r.posVec ∧ LimbBounded r.maxC r.negVec))
    (x : Fin nVars → Bool) (hsat : rows.All (SatRow nVars x)) :
    ∀ (m : MultTree),
      (accumTree rows m).ok = true →
      LimbBounded (accumTree rows m).bp (accumTree rows m).wp ∧
      LimbBounded (accumTree rows m).bn (accumTree rows m).wn ∧
      (accumTree rows m).rhs ≤
        finSumInt (fun j : Fin nVars =>
          ((limb (accumTree rows m).wp j.val : Int) -
           (limb (accumTree rows m).wn j.val : Int)) * (if x j then 1 else 0)) := by
  intro m
  induction m with
  | empty =>
    intro _
    refine ⟨fun j => by simp [accumTree, limb], fun j => by simp [accumTree, limb], ?_⟩
    have hz : ∀ j : Fin nVars, ((limb 0 j.val : Int) - (limb 0 j.val : Int)) * (if x j then 1 else 0) = 0 := by
      intro j; simp [limb]
    simp only [accumTree]
    rw [finSumInt_congr hz, finSumInt_zero]; exact Int.le_refl 0
  | one ri y =>
    intro hok
    simp only [accumTree] at hok ⊢
    cases hget : rows.get? ri with
    | none => simp only [hget] at hok; cases hok
    | some r =>
      simp only [hget] at hok ⊢
      have hr_wf : LimbBounded r.maxC r.posVec ∧ LimbBounded r.maxC r.negVec :=
        RowTree.get?_All (P := fun r => LimbBounded r.maxC r.posVec ∧ LimbBounded r.maxC r.negVec) hwf hget
      have hpos_b : LimbBounded r.maxC r.posVec := hr_wf.1
      have hneg_b : LimbBounded r.maxC r.negVec := hr_wf.2
      have hr_sat : SatRow nVars x r := RowTree.get?_All (P := SatRow nVars x) hsat hget
      by_cases hbad : (!r.isEq && y < 0) = true
      · simp only [hbad, ↓reduceIte] at hok; cases hok
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hdm : y.natAbs * r.maxC < FBASE
        · simp only [hdm, ↓reduceIte] at hok ⊢
          have hmp := limb_mul hpos_b hdm
          have hmn := limb_mul hneg_b hdm
          by_cases hy0 : y ≥ 0
          · simp only [hy0, ↓reduceIte]
            refine ⟨hmp.1, hmn.1, ?_⟩
            have hy_eq : (y.natAbs : Int) = y := by omega
            have hrow_ge : y * r.rhs ≤ y * evalRow nVars x r := by
              unfold SatRow at hr_sat
              by_cases heq : r.isEq = true
              · simp only [heq, ↓reduceIte] at hr_sat; rw [hr_sat]; exact Int.le_refl _
              · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hr_sat
                exact Int.mul_le_mul_of_nonneg_left hr_sat (by omega)
            have hcomb : finSumInt (fun j : Fin nVars =>
                ((limb (y.natAbs * r.posVec) j.val : Int) - (limb (y.natAbs * r.negVec) j.val : Int)) * (if x j then 1 else 0)) =
                y * evalRow nVars x r := by
              unfold evalRow rowCoeff
              rw [← finSumInt_mul_left]
              refine finSumInt_congr fun j => ?_
              rw [hmp.2 j.val, hmn.2 j.val, Int.natCast_mul, Int.natCast_mul, hy_eq]
              cases x j <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_one]
              rw [Int.mul_sub]
            rw [hcomb]; exact hrow_ge
          · simp only [hy0, ↓reduceIte]
            have hisEq : r.isEq = true := by
              cases h : r.isEq
              · exfalso; apply hbad; simp [h]; omega
              · rfl
            have hr_eq : evalRow nVars x r = r.rhs := by
              unfold SatRow at hr_sat; simp only [hisEq, ↓reduceIte] at hr_sat; exact hr_sat
            refine ⟨hmn.1, hmp.1, ?_⟩
            have hy_eq : (y.natAbs : Int) = -y := by omega
            have hcomb : finSumInt (fun j : Fin nVars =>
                ((limb (y.natAbs * r.negVec) j.val : Int) - (limb (y.natAbs * r.posVec) j.val : Int)) * (if x j then 1 else 0)) =
                y * evalRow nVars x r := by
              unfold evalRow rowCoeff
              rw [← finSumInt_mul_left]
              refine finSumInt_congr fun j => ?_
              rw [hmn.2 j.val, hmp.2 j.val, Int.natCast_mul, Int.natCast_mul, hy_eq]
              cases x j <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_one]
              rw [Int.mul_sub, Int.neg_mul, Int.neg_mul]; omega
            rw [hcomb, hr_eq]; exact Int.le_refl _
        · simp only [hdm, ↓reduceIte] at hok; cases hok
  | pair a b iha ihb =>
    intro hok
    simp only [accumTree] at hok ⊢
    cases ha_ok : (accumTree rows a).ok
    · simp only [ha_ok, Bool.not_false, ↓reduceIte] at hok; cases hok
    · simp only [ha_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      cases hb_ok : (accumTree rows b).ok
      · simp only [hb_ok, Bool.not_false, ↓reduceIte] at hok; cases hok
      · simp only [hb_ok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok ⊢
        by_cases hlt : ((accumTree rows a).bp + (accumTree rows b).bp < FBASE &&
                        (accumTree rows a).bn + (accumTree rows b).bn < FBASE) = true
        · simp only [hlt, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hlt
          obtain ⟨hbp_a, hbn_a, hle_a⟩ := iha ha_ok
          obtain ⟨hbp_b, hbn_b, hle_b⟩ := ihb hb_ok
          have hap := limb_add hbp_a hbp_b hlt.1
          have han := limb_add hbn_a hbn_b hlt.2
          refine ⟨hap.1, han.1, ?_⟩
          have hsum : finSumInt (fun j : Fin nVars =>
              ((limb ((accumTree rows a).wp + (accumTree rows b).wp) j.val : Int) -
               (limb ((accumTree rows a).wn + (accumTree rows b).wn) j.val : Int)) * (if x j then 1 else 0)) =
              finSumInt (fun j : Fin nVars =>
                ((limb (accumTree rows a).wp j.val : Int) - (limb (accumTree rows a).wn j.val : Int)) * (if x j then 1 else 0)) +
              finSumInt (fun j : Fin nVars =>
                ((limb (accumTree rows b).wp j.val : Int) - (limb (accumTree rows b).wn j.val : Int)) * (if x j then 1 else 0)) := by
            rw [← finSumInt_add]
            refine finSumInt_congr fun j => ?_
            rw [hap.2 j.val, han.2 j.val, Int.natCast_add, Int.natCast_add]
            cases x j <;> (simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero, Int.mul_one]; omega)
          rw [hsum]; omega
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at hok

/-- **Farkas Leaf Soundness Theorem:** If `checkLeaf rows nVars f0 f1 mults = true`,
then NO `{0, 1}` assignment `x` consistent with `(f0, f1)` satisfies all rows in `rows`. -/
theorem farkas_leaf_unsat {rows : RowTree PackedRow} {nVars f0 f1 : Nat} {mults : MultTree}
    (hwf : rows.All (fun r => LimbBounded r.maxC r.posVec ∧ LimbBounded r.maxC r.negVec))
    (hchk : checkLeaf rows nVars f0 f1 mults = true)
    (x : Fin nVars → Bool) (hfix : RespectsFix nVars f0 f1 x)
    (hsat : rows.All (SatRow nVars x)) : False := by
  unfold checkLeaf at hchk
  dsimp only at hchk
  cases hok : (accumTree rows mults).ok
  · simp [hok] at hchk
  · simp only [hok, Bool.not_true, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
    obtain ⟨_, _, hlb⟩ := accumTree_sound rows nVars hwf x hsat mults hok
    have hub := ubDC_sound nVars x 7 nVars 0
      (accumTree rows mults).wp (accumTree rows mults).wn f0 f1
      (by omega)
      (fun i hi => by simpa using hfix.1 i hi)
      (fun i hi => by simpa using hfix.2 i hi)
    simp only [Nat.zero_add] at hub
    have hfin : finSumInt (fun i : Fin nVars =>
        ((limb (accumTree rows mults).wp i.val : Int) -
         (limb (accumTree rows mults).wn i.val : Int)) * (if x ⟨i.val, i.isLt⟩ then 1 else 0)) =
        finSumInt (fun j : Fin nVars =>
        ((limb (accumTree rows mults).wp j.val : Int) -
         (limb (accumTree rows mults).wn j.val : Int)) * (if x j then 1 else 0)) :=
      finSumInt_congr fun _ => rfl
    rw [hfin] at hub
    omega

/-- Check an entire Farkas branch-and-bound tree with disjoint branch-variable verification. -/
def checkTree (rows : RowTree PackedRow) (nVars f0 f1 : Nat) : FarkasTree → Bool
  | .leaf mults => checkLeaf rows nVars f0 f1 mults
  | .branch v lo hi =>
      v < nVars &&
      ((f0 / (2 ^ v)) % 2 == 0) && ((f1 / (2 ^ v)) % 2 == 0) &&
      checkTree rows nVars (f0 + 2 ^ v) f1 lo &&
      checkTree rows nVars f0 (f1 + 2 ^ v) hi

private theorem bit_add_pow2 (f v j : Nat) (hclear : (f / (2 ^ v)) % 2 = 0) :
    ((f + 2 ^ v) / (2 ^ j)) % 2 = if j = v then 1 else (f / (2 ^ j)) % 2 := by
  by_cases hjv : j = v
  · subst hjv
    simp only [↓reduceIte]
    rw [Nat.add_div_right _ (Nat.two_pow_pos j)]
    omega
  · simp only [hjv, ↓reduceIte]
    by_cases hlt : j < v
    · obtain ⟨d, hd⟩ : ∃ d, v = j + (d + 1) := ⟨v - j - 1, by omega⟩
      have hpow : 2 ^ v = (2 ^ d * 2) * 2 ^ j := by
        rw [hd, Nat.pow_add, Nat.pow_succ, Nat.mul_comm (2 ^ j)]
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
      omega
    · obtain ⟨d, hd⟩ : ∃ d, j = v + (d + 1) := ⟨j - v - 1, by omega⟩
      have hdiv_v : f / 2 ^ v = 2 * (f / 2 ^ (v + 1)) := by
        have h1 := Nat.div_add_mod (f / 2 ^ v) 2
        rw [hclear, Nat.add_zero, Nat.div_div_eq_div_mul, ← Nat.pow_succ] at h1
        exact h1.symm
      have hmod_v : f % 2 ^ v < 2 ^ v := Nat.mod_lt f (Nat.two_pow_pos v)
      have hdecomp : f = 2 ^ (v + 1) * (f / 2 ^ (v + 1)) + f % 2 ^ v := by
        have h1 := Nat.div_add_mod f (2 ^ v)
        rw [hdiv_v, ← Nat.mul_assoc, Nat.mul_comm (2 ^ v) 2, ← Nat.pow_succ'] at h1
        exact h1.symm
      have hsum_div : (f + 2 ^ v) / 2 ^ (v + 1) = f / 2 ^ (v + 1) := by
        have heq : f + 2 ^ v = 2 ^ (v + 1) * (f / 2 ^ (v + 1)) + (f % 2 ^ v + 2 ^ v) := by omega
        have hlt2 : f % 2 ^ v + 2 ^ v < 2 ^ (v + 1) := by rw [Nat.pow_succ]; omega
        rw [heq, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos (v + 1)),
            Nat.div_eq_of_lt hlt2, Nat.zero_add]
      rw [hd, show v + (d + 1) = (v + 1) + d by omega, Nat.pow_add,
          ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsum_div]

private theorem RowTree.All_imp {α : Type} {P Q : α → Prop}
    (himp : ∀ x, P x → Q x) : ∀ {t : RowTree α}, t.All P → t.All Q
  | .empty, _ => trivial
  | .node x _ _, ⟨hx, hl, hr⟩ => ⟨himp x hx, RowTree.All_imp himp hl, RowTree.All_imp himp hr⟩

/-- Core Farkas branch-and-bound soundness theorem given limb-boundedness on all rows. -/
theorem farkas_tree_unsat_core {rows : RowTree PackedRow} {nVars : Nat} {tree : FarkasTree}
    (hwfAll : rows.All (fun r => LimbBounded r.maxC r.posVec ∧ LimbBounded r.maxC r.negVec))
    (hchk : checkTree rows nVars 0 0 tree = true) :
    ¬ ∃ x : Fin nVars → Bool, rows.All (SatRow nVars x) := by
  have hgen : ∀ (t : FarkasTree) (f0 f1 : Nat),
      checkTree rows nVars f0 f1 t = true →
      ∀ x : Fin nVars → Bool, RespectsFix nVars f0 f1 x →
      rows.All (SatRow nVars x) → False := by
    intro t
    induction t with
    | leaf mults =>
      intro f0 f1 h x hfix hsat
      exact farkas_leaf_unsat hwfAll h x hfix hsat
    | branch v lo hi ihlo ihhi =>
      intro f0 f1 h x hfix hsat
      simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨⟨⟨hv, hf0c⟩, hf1c⟩, hlo⟩, hhi⟩ := h
      cases hxv : x ⟨v, hv⟩
      · apply ihlo (f0 + 2 ^ v) f1 hlo x _ hsat
        refine ⟨fun j hj => ?_, hfix.2⟩
        rw [bit_add_pow2 f0 v j.val hf0c] at hj
        by_cases hjv : j.val = v
        · have heq : j = ⟨v, hv⟩ := Fin.ext hjv
          rw [heq]; exact hxv
        · simp only [hjv, ↓reduceIte] at hj
          exact hfix.1 j hj
      · apply ihhi f0 (f1 + 2 ^ v) hhi x _ hsat
        refine ⟨hfix.1, fun j hj => ?_⟩
        rw [bit_add_pow2 f1 v j.val hf1c] at hj
        by_cases hjv : j.val = v
        · have heq : j = ⟨v, hv⟩ := Fin.ext hjv
          rw [heq]; exact hxv
        · simp only [hjv, ↓reduceIte] at hj
          exact hfix.2 j hj
  rintro ⟨x, hsat⟩
  exact hgen tree 0 0 hchk x ⟨fun j h => by simp at h, fun j h => by simp at h⟩ hsat

/-- **Complete Farkas Branch-and-Bound Soundness Theorem (general `checkRowWellFormed`):** -/
theorem farkas_tree_unsat {rows : RowTree PackedRow} {nVars : Nat} {tree : FarkasTree}
    (hwf : rows.allBool (checkRowWellFormed nVars) = true)
    (hchk : checkTree rows nVars 0 0 tree = true) :
    ¬ ∃ x : Fin nVars → Bool, rows.All (SatRow nVars x) := by
  refine farkas_tree_unsat_core (RowTree.All_imp (fun r hr => ?_) (RowTree.allBool_sound hwf)) hchk
  simp only [checkRowWellFormed, Bool.and_eq_true] at hr
  exact ⟨checkVecDC_sound r.maxC 7 nVars r.posVec hr.1, checkVecDC_sound r.maxC 7 nVars r.negVec hr.2⟩

/-- **Complete Farkas Branch-and-Bound Soundness Theorem (`O(1)` SWAR `checkRowFast`):** -/
theorem farkas_tree_unsat_fast {rows : RowTree PackedRow} {nVars bound mask : Nat} {tree : FarkasTree}
    (hb : bound = FBASE ^ nVars) (hm : mask = mask48 nVars)
    (hwf : rows.allBool (checkRowFast bound mask) = true)
    (hchk : checkTree rows nVars 0 0 tree = true) :
    ¬ ∃ x : Fin nVars → Bool, rows.All (SatRow nVars x) := by
  subst hb; subst hm
  exact farkas_tree_unsat_core
    (RowTree.All_imp (fun _ hr => checkRowFast_sound hr) (RowTree.allBool_sound hwf)) hchk

/-- Split-exponent wrapper avoiding `exponent > 256` evaluator warnings on large `nVars`. -/
theorem farkas_tree_unsat_fast_split {rows : RowTree PackedRow} {nVars n1 n2 bound mask : Nat}
    {tree : FarkasTree}
    (hn : n1 + n2 = nVars) (hb : bound = FBASE ^ n1 * FBASE ^ n2)
    (hm : mask * (FBASE - 1) = (FBASE - 65536) * (bound - 1))
    (hwf : rows.allBool (checkRowFast bound mask) = true)
    (hchk : checkTree rows nVars 0 0 tree = true) :
    ¬ ∃ x : Fin nVars → Bool, rows.All (SatRow nVars x) := by
  have hb' : bound = FBASE ^ nVars := by rw [hb, ← Nat.pow_add, hn]
  exact farkas_tree_unsat_fast hb' (mask48_of_bound_mul_eq hb' hm) hwf hchk

/-- Modular per-leaf soundness lemma: lets large proof trees (e.g. 9-10 leaves on 261 variables)
verify each leaf independently as its own `by decide` theorem, then assemble them cleanly! -/
theorem checkTree_branch {rows : RowTree PackedRow} {nVars f0 f1 v : Nat} {lo hi : FarkasTree}
    (hv : v < nVars) (hf0 : (f0 / 2 ^ v) % 2 = 0) (hf1 : (f1 / 2 ^ v) % 2 = 0)
    (hlo : checkTree rows nVars (f0 + 2 ^ v) f1 lo = true)
    (hhi : checkTree rows nVars f0 (f1 + 2 ^ v) hi = true) :
    checkTree rows nVars f0 f1 (.branch v lo hi) = true := by
  simp only [checkTree, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨⟨hv, hf0⟩, hf1⟩, hlo⟩, hhi⟩

/-! ## Section 4: Positive Control (Kushilevitz `(6, 3)`) & Hostile Tamper Controls -/

/-- Exact Kushilevitz `(6, 3)` Boolean function on `{0, 1}^6` (`f(0)=0, f(e_i)=1`, degree 3, sensitivity 6):
`f(x) = ∑ x_i - ∑ x_i x_j + x_1 x_2 x_3 + x_1 x_2 x_4 + x_1 x_3 x_5 + x_1 x_4 x_6 + x_1 x_5 x_6
         + x_2 x_3 x_6 + x_2 x_4 x_5 + x_2 x_5 x_6 + x_3 x_4 x_5 + x_3 x_4 x_6` (10 icosahedral faces!). -/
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
    (∀ i : Fin 6, kushi6 (2 ^ i.val) = 1) := by
  decide

/-- **Hostile Tamper Control:** On a tiny feasible system `{x_0 ≥ 0, -x_0 ≥ -1}` (`x_0 ∈ {0, 1}`),
both a negative multiplier on a `>=` row (`[(0, -1)]`) and a valid non-negative multiplier
(`[(0, 1)]`) are REJECTED by `checkLeaf` (`= false`)! -/
theorem control_tamper_farkas_rejected :
    let rows : RowTree PackedRow :=
      .node ⟨false, 0, 1, 1, 0⟩ (.node ⟨false, -1, 1, 0, 1⟩ .empty .empty) .empty
    checkLeaf rows 1 0 0 (.one 0 (-1)) = false ∧
    checkLeaf rows 1 0 0 (.one 0 1) = false := by
  decide

-- ===== Deg4Z2Data =====
/-
  R4C37a.Deg4Z2Data — Exact BTree certificates for the 9-bit degree-4 missing-pair
  extremality theorem (#144 Theorem 3: z_2(f) ≤ 1, sharp at H_9).
  Zero-Mathlib, Lean 4.35.0 core only.
-/


/-- Complete binary tree of 2^n leaves (
 = 9 holds all 512 subsets of {0..8}). -/
inductive BTree (α : Type) : Nat → Type where
  | leaf : α → BTree α 0
  | node : {n : Nat} → BTree α n → BTree α n → BTree α (n + 1)

/-- Depth-0 sparse integer dual vector for Case 1 (disjoint missing pairs {0,1} & {2,3}). -/
def dualY_disjoint : BTree Int 9 :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 830))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686))) (.node (.node (.leaf 0) (.leaf 686)) (.node (.leaf 686) (.leaf 958)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686))) (.node (.node (.leaf 0) (.leaf 686)) (.node (.leaf 686) (.leaf 958))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 734) (.leaf 367)) (.node (.leaf 367) (.leaf 383))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686))) (.node (.node (.leaf 0) (.leaf 686)) (.node (.leaf 686) (.leaf 958))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 750) (.leaf 383)) (.node (.leaf 383) (.leaf 383)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 734) (.leaf 367)) (.node (.leaf 367) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 479)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 479))) (.node (.node (.leaf 0) (.leaf 479)) (.node (.leaf 479) (.leaf 543))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 750) (.leaf 383)) (.node (.leaf 383) (.leaf 383)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 750) (.leaf 383)) (.node (.leaf 383) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 734) (.leaf 367)) (.node (.leaf 367) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 447)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 447))) (.node (.node (.leaf 0) (.leaf 447)) (.node (.leaf 447) (.leaf 479))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 734) (.leaf 367)) (.node (.leaf 367) (.leaf 383)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 750) (.leaf 383)) (.node (.leaf 383) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 750) (.leaf 383)) (.node (.leaf 383) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 734) (.leaf 367)) (.node (.leaf 367) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192)))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192))))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192)))))) (.node (.node (.node (.node (.leaf 192) (.leaf 0)) (.node (.leaf 0) (.leaf 447))) (.node (.node (.leaf 0) (.leaf (-415))) (.node (.leaf (-415)) (.leaf (-192))))) (.node (.node (.node (.leaf 0) (.leaf (-415))) (.node (.leaf (-415)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192)))))))))))

/-- Depth-0 sparse integer dual vector for Case 2 (adjacent missing pairs {0,1} & {1,2}). -/
def dualY_adjacent : BTree Int 9 :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1172))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1172)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1172)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1172)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1172)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156)))) (.node (.node (.node (.leaf 117) (.leaf 0)) (.node (.leaf (-469)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 0) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 1172)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156)))) (.node (.node (.node (.leaf 117) (.leaf 0)) (.node (.leaf (-469)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 703))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 703) (.leaf 938)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156)))) (.node (.node (.node (.leaf 117) (.leaf 0)) (.node (.leaf (-469)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 469))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 469) (.leaf 469)))) (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156)))) (.node (.node (.node (.leaf 117) (.leaf 0)) (.node (.leaf (-469)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf (-78))) (.node (.leaf (-313)) (.leaf 156))) (.node (.node (.leaf (-78)) (.leaf (-313))) (.node (.leaf 156) (.leaf 156)))) (.node (.node (.node (.leaf 117) (.leaf 0)) (.node (.leaf (-469)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 117) (.leaf 0)) (.node (.leaf (-469)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-234))) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 352) (.leaf 234)) (.node (.leaf (-469)) (.leaf 0))) (.node (.node (.leaf 234) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))))

/-- Exact 512-bit truth table of H_9 (s(0) = 9, deg = 4, z_2 = 1, unique missing pair {0,1}). -/
def h9TruthTable : BTree Bool 9 :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))))) (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true)))))) (.node (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true))))) (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true))))))) (.node (.node (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false))))) (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true)))))) (.node (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true))))) (.node (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))))) (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true)))))) (.node (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true)))) (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true))))) (.node (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf true) (.leaf true))))))) (.node (.node (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))))) (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true)))))) (.node (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true))))) (.node (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf true))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf true))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false))))) (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true)))))) (.node (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true))))) (.node (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true))))))) (.node (.node (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))))) (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))) (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))))) (.node (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))))) (.node (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))))) (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf true) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false)))) (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true)))))) (.node (.node (.node (.node (.node (.leaf true) (.leaf true)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf true) (.leaf true))))) (.node (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf true)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf true) (.leaf true)) (.node (.leaf true) (.leaf true))))))) (.node (.node (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))))) (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))))) (.node (.node (.node (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))))) (.node (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true)))) (.node (.node (.node (.leaf false) (.leaf false)) (.node (.leaf false) (.leaf true))) (.node (.node (.leaf true) (.leaf false)) (.node (.leaf false) (.leaf false))))))))))


-- ===== Deg4Z2AuxData =====
/-
  R4C37a.Deg4Z2AuxData — Intermediate ground `BTree Int 9` snapshots for O(n 2^n)
  split-stage kernel checking of `H_9` sharpness & tamper controls (zero-Mathlib).
-/


def h9MobiusMidLit : BTree Int 9 :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf (-1)))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf (-1)))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-1))) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf (-1)))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf (-1)))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 1) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 1))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 1))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 1))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 1))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))))

def h9MobiusFullLit : BTree Int 9 :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf (-1)))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 1))) (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf (-1)) (.leaf 1))) (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf 1)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 1) (.leaf (-1))) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-1))) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 1) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf (-1)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf (-1)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))))

def h9WhtMidLit : BTree Int 9 :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-16)) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 16))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf 8) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf 8) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf 8) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf (-16)) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 16))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf 8) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf (-16))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf 8)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-8)) (.leaf (-8))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf 8) (.leaf 0)))) (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf 8) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8) (.leaf (-8))) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-16))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf 8)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-8)) (.leaf (-8))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-8)) (.leaf (-8))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (-16)) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 16))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf 8) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf (-16)) (.leaf 8)) (.node (.leaf 8) (.leaf 16))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf (-16)) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 8) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf 8) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 16) (.leaf 0))) (.node (.node (.leaf 8) (.leaf (-8))) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf 8) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 8) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf (-8)) (.leaf (-8))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf (-16)) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf (-8))) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf 8) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf 8) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf 8) (.leaf 0)))) (.node (.node (.node (.leaf (-8)) (.leaf 8)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf (-16)) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf 8) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf (-8))) (.node (.leaf (-8)) (.leaf (-16)))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf 8) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 8)) (.node (.leaf 8) (.leaf (-16)))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf (-8))) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-16))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf (-8))) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 8) (.leaf (-8))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-8)) (.leaf 8)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 16)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 8) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 8)) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf (-8)) (.leaf (-8))) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 8) (.leaf (-8))) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf (-8)) (.leaf 0)) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 16) (.leaf 8)) (.node (.leaf 8) (.leaf (-16)))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 16) (.leaf 8)) (.node (.leaf 8) (.leaf (-16)))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-8))) (.node (.leaf (-8)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))))

def h9WhtFullLit : BTree Int 9 :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 64) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf (-64))) (.node (.leaf (-64)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-64))) (.node (.leaf (-64)) (.leaf 0))) (.node (.node (.leaf (-64)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-64))) (.node (.leaf (-64)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf (-64)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf (-64))) (.node (.leaf (-64)) (.leaf 0))) (.node (.node (.leaf (-64)) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 64) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 64) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf (-128)) (.leaf 0)) (.node (.leaf (-64)) (.leaf 128))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 64) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 64) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-64))) (.node (.leaf 64) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf (-64))) (.node (.leaf (-64)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 64) (.leaf 0))))) (.node (.node (.node (.node (.leaf (-64)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 64) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf (-64)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 64) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (-128)) (.leaf (-64))) (.node (.leaf 0) (.leaf 128))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 64) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 64)) (.node (.leaf (-64)) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf (-64)) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 64) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 64) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 64) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 64) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 64) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 64) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 64) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))))))

def dualY_disjoint_1pair_Lit : BTree Int 9 :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 830))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 958)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 958))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 0) (.leaf 367)) (.node (.leaf 367) (.leaf 383))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 686))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 958))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 0) (.leaf 383)) (.node (.leaf 383) (.leaf 383)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 0) (.leaf 367)) (.node (.leaf 367) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 479)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 479))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 543))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 0) (.leaf 383)) (.node (.leaf 383) (.leaf 383)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 0) (.leaf 383)) (.node (.leaf 383) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 0) (.leaf 367)) (.node (.leaf 367) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 0))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 447)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 447))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 479))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 0) (.leaf 367)) (.node (.leaf 367) (.leaf 383)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 0) (.leaf 383)) (.node (.leaf 383) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 734))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 367))) (.node (.node (.leaf 0) (.leaf 383)) (.node (.leaf 383) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 750))) (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383)))) (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 383))) (.node (.node (.leaf 0) (.leaf 367)) (.node (.leaf 367) (.leaf 383))))) (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0)))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192)))))))) (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 0)) (.node (.leaf 0) (.leaf 638))) (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0)))) (.node (.node (.node (.leaf 0) (.leaf (-319))) (.node (.leaf (-319)) (.leaf 0))) (.node (.node (.leaf 638) (.leaf 0)) (.node (.leaf 0) (.leaf 0))))) (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192))))))) (.node (.node (.node (.node (.node (.leaf 0) (.leaf (-96))) (.node (.leaf (-96)) (.leaf 447))) (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192))))) (.node (.node (.node (.leaf (-96)) (.leaf (-463))) (.node (.leaf (-463)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192)))))) (.node (.node (.node (.node (.leaf 192) (.leaf 0)) (.node (.leaf 0) (.leaf 447))) (.node (.node (.leaf 0) (.leaf (-415))) (.node (.leaf (-415)) (.leaf (-192))))) (.node (.node (.node (.leaf 0) (.leaf (-415))) (.node (.leaf (-415)) (.leaf (-192)))) (.node (.node (.leaf 447) (.leaf (-192))) (.node (.leaf (-192)) (.leaf (-192)))))))))))


-- ===== Deg4Z2Theorem =====
/-
  R4C37a.Deg4Z2Theorem — zero-Mathlib, Lean 4.35.0 core only.

  End-to-end formalization of the Unsymmetrized 9-Bit Degree-4 Missing-Pair
  Extremality Theorem (#144 Theorem 3):

    "For EVERY Boolean function f : {0,1}^9 -> {0,1} (with NO symmetry assumption!)
     satisfying f(0) = 0, f(e_i) = 1 for all i in {0..8}, and multilinear degree <= 4,
     at most ONE unordered pair {i, j} subset {0..8} is absent from all degree-4
     multilinear monomials of f (i.e., z_2(f) <= 1).
     Moreover, z_2 = 1 is sharp, attained by H_9."

  Proof architecture (zero floats, zero `sorry`, zero `axiom`, zero `native_decide`,
  zero trust in external .opb files):
  1. Complete binary tree (`BTree Int n`) Möbius/Zeta algebra:
     * `BTree.mobiusDown_zetaDown`: exact two-sided inverse between multilinear evaluation
       (`zetaDown`) and signed Möbius transform (`mobiusDown`).
     * `BTree.dot_mobius_adj`: exact adjoint identity `dot y (mobiusDown x) = dot (mobiusUp y) x`.
     * `BTree.zetaDown_get`: exact equivalence between `BTree.zetaDown` and `finSumInt` over `isSubmaskN`.
     * `BTree.dot_le_ubTree`: for any `{0,1}`-valued tree with `f(0)=0, f(e_i)=1`,
       `dot c x <= ubTree 0 c`.
  2. Canonical case refutations (depth-0, single-leaf exact integer duals):
     * `cert_disjoint_01_23` / `refute_disjoint_01_23`: `ubTree 0 (mobiusUp dualY_disjoint) = -894 < 0`.
     * `cert_adjacent_01_12` / `refute_adjacent_01_12`: `ubTree 0 (mobiusUp dualY_adjacent) = -204 < 0`.
  3. Symbolic `S_9` coordinate-swap symmetry (pure bitwise XOR, zero `Fin 512` enumeration):
     * Single transposition `swapBit9 p q` preserves `f(0)=0`, `f(e_i)=1`, `{0,1}`-valuedness,
       `popcountN 9`, `isSubmaskN 9`, and permutes multilinear coefficients `coef`.
     * Composing at most 4 swaps maps any two distinct unordered pairs `{a,b} != {c,d}` in `Fin 9`
       to either `({0,1}, {2,3})` (disjoint) or `({0,1}, {1,2})` (adjacent).
     * Main Theorem `deg4_m9_z2_le_one_poly`: pure mathematical statement with zero BTree internals.
  4. Sharpness witness (`h9TruthTable`) & hostile tamper controls:
     * `h9_sharpness_certified`: `H_9` has `f(0)=0`, `f(e_i)=1`, `deg=4`, `hw=224`, `nnz=126`,
       `deg4=29`, exact unique missing pair `{0,1}` (`z_2 = 1`), and Walsh `|W|` spectrum
       `{(0, 460), (64, 48), (128, 4)}`.
     * `control_deg4_z2_tamper_rejected`: negated dual, single-pair restricted dual, and
       wrong-pair support check are all rejected.
-/



/-! ## Section 1: Complete Binary Tree (`BTree`) Möbius / Zeta / Adjoint Algebra -/

/-- Construct a `BTree α n` from a function `f : Nat → α` on `[0, 2^n)`. -/
def BTree.ofFn {α : Type} : (n : Nat) → (Nat → α) → BTree α n
  | 0, f     => .leaf (f 0)
  | n + 1, f => .node (BTree.ofFn n f) (BTree.ofFn n (fun m => f (m + 2 ^ n)))

/-- Index into a `BTree α n` by MSB-first subset mask `m < 2^n`. -/
def BTree.get {α : Type} : {n : Nat} → BTree α n → Nat → α
  | 0, .leaf a, _     => a
  | n + 1, .node l r, m =>
      if m < 2 ^ n then l.get m else r.get (m - 2 ^ n)

theorem BTree.get_ofFn {α : Type} : ∀ (n : Nat) (f : Nat → α) (m : Nat),
    m < 2 ^ n → (BTree.ofFn n f).get m = f m
  | 0, f, m, hm => by
    have h0 : m = 0 := by omega
    subst h0; rfl
  | n + 1, f, m, hm => by
    simp only [BTree.ofFn, BTree.get]
    by_cases hlt : m < 2 ^ n
    · rw [ite_eq_left hlt]
      exact BTree.get_ofFn n f m hlt
    · rw [ite_eq_right hlt]
      have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
      have hsub : m - 2 ^ n < 2 ^ n := by omega
      rw [BTree.get_ofFn n (fun k => f (k + 2 ^ n)) (m - 2 ^ n) hsub]
      have heq : m - 2 ^ n + 2 ^ n = m := by omega
      rw [heq]

theorem BTree.ext {α : Type} : ∀ {n : Nat} {t1 t2 : BTree α n},
    (∀ m < 2 ^ n, t1.get m = t2.get m) → t1 = t2
  | 0, .leaf a, .leaf b, h => by
    have := h 0 (by decide)
    exact congrArg BTree.leaf this
  | n + 1, .node l1 r1, .node l2 r2, h => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hl : l1 = l2 := BTree.ext fun m hm => by
      have hm' := h m (by omega)
      simp only [BTree.get, ite_eq_left hm] at hm'
      exact hm'
    have hr : r1 = r2 := BTree.ext fun m hm => by
      have hm' := h (m + 2 ^ n) (by omega)
      have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
      simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at hm'
      exact hm'
    rw [hl, hr]

/-- Pointwise addition of integer `BTree`s. -/
def BTree.add : {n : Nat} → BTree Int n → BTree Int n → BTree Int n
  | 0, .leaf a, .leaf b => .leaf (a + b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (BTree.add l1 l2) (BTree.add r1 r2)

/-- Pointwise subtraction of integer `BTree`s. -/
def BTree.sub : {n : Nat} → BTree Int n → BTree Int n → BTree Int n
  | 0, .leaf a, .leaf b => .leaf (a - b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (BTree.sub l1 l2) (BTree.sub r1 r2)

/-- Exact integer inner product on `BTree Int n`. -/
def BTree.dot : {n : Nat} → BTree Int n → BTree Int n → Int
  | 0, .leaf a, .leaf b => a * b
  | _ + 1, .node l1 r1, .node l2 r2 => BTree.dot l1 l2 + BTree.dot r1 r2

/-- Fast downward Zeta transform: `(zetaDown c)[x] = ∑_{S ⊆ x} c[S]`. -/
def BTree.zetaDown : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf a => .leaf a
  | _ + 1, .node c0 c1 =>
      let z0 := BTree.zetaDown c0
      let z1 := BTree.zetaDown c1
      .node z0 (BTree.add z0 z1)

/-- Fast downward signed Möbius transform (strictly linear top-down, `O(n 2^n)` kernel steps):
`(mobiusDown x)[S] = ∑_{T ⊆ S} (-1)^{|S|-|T|} x[T]`. -/
def BTree.mobiusDown : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf a => .leaf a
  | _ + 1, .node x0 x1 =>
      .node (BTree.mobiusDown x0) (BTree.mobiusDown (BTree.sub x1 x0))

/-- Exact transpose (upward signed Möbius transform):
`(mobiusUp y)[T] = ∑_{S ⊇ T} (-1)^{|S|-|T|} y[S]`. -/
def BTree.mobiusUp : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf a => .leaf a
  | _ + 1, .node y0 y1 =>
      .node (BTree.mobiusUp (BTree.sub y0 y1)) (BTree.mobiusUp y1)

theorem BTree.get_add : ∀ {n : Nat} (a b : BTree Int n) (m : Nat),
    (BTree.add a b).get m = a.get m + b.get m
  | 0, .leaf _, .leaf _, _ => rfl
  | n + 1, .node l1 r1, .node l2 r2, m => by
    simp only [BTree.add, BTree.get]
    split
    · exact BTree.get_add l1 l2 m
    · exact BTree.get_add r1 r2 (m - 2 ^ n)

theorem BTree.get_sub : ∀ {n : Nat} (a b : BTree Int n) (m : Nat),
    (BTree.sub a b).get m = a.get m - b.get m
  | 0, .leaf _, .leaf _, _ => rfl
  | n + 1, .node l1 r1, .node l2 r2, m => by
    simp only [BTree.sub, BTree.get]
    split
    · exact BTree.get_sub l1 l2 m
    · exact BTree.get_sub r1 r2 (m - 2 ^ n)

theorem BTree.dot_sub_right : ∀ {n : Nat} (y a b : BTree Int n),
    BTree.dot y (BTree.sub a b) = BTree.dot y a - BTree.dot y b
  | 0, .leaf y, .leaf a, .leaf b => by simp only [BTree.dot, BTree.sub, Int.mul_sub]
  | _ + 1, .node yl yr, .node al ar, .node bl br => by
    simp only [BTree.dot, BTree.sub, BTree.dot_sub_right yl al bl, BTree.dot_sub_right yr ar br]
    omega

theorem BTree.dot_sub_left : ∀ {n : Nat} (a b x : BTree Int n),
    BTree.dot (BTree.sub a b) x = BTree.dot a x - BTree.dot b x
  | 0, .leaf a, .leaf b, .leaf x => by simp only [BTree.dot, BTree.sub, Int.sub_mul]
  | _ + 1, .node al ar, .node bl br, .node xl xr => by
    simp only [BTree.dot, BTree.sub, BTree.dot_sub_left al bl xl, BTree.dot_sub_left ar br xr]
    omega

theorem BTree.sub_sub_distrib : ∀ {n : Nat} (a b c d : BTree Int n),
    BTree.sub (BTree.sub a b) (BTree.sub c d) = BTree.sub (BTree.sub a c) (BTree.sub b d)
  | 0, .leaf a, .leaf b, .leaf c, .leaf d => by simp only [BTree.sub]; congr 1; omega
  | _ + 1, .node al ar, .node bl br, .node cl cr, .node dl dr => by
    simp only [BTree.sub, BTree.sub_sub_distrib al bl cl dl, BTree.sub_sub_distrib ar br cr dr]

theorem BTree.mobiusUp_sub : ∀ {n : Nat} (a b : BTree Int n),
    BTree.mobiusUp (BTree.sub a b) = BTree.sub (BTree.mobiusUp a) (BTree.mobiusUp b)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.sub, BTree.mobiusUp, BTree.sub_sub_distrib,
               BTree.mobiusUp_sub (BTree.sub a0 a1) (BTree.sub b0 b1), BTree.mobiusUp_sub a1 b1]

/-- Exact linear-algebraic adjoint theorem for `mobiusDown` / `mobiusUp` on ALL `n : Nat`. -/
theorem BTree.dot_mobius_adj : ∀ {n : Nat} (y x : BTree Int n),
    BTree.dot y (BTree.mobiusDown x) = BTree.dot (BTree.mobiusUp y) x
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node y0 y1, .node x0 x1 => by
    simp only [BTree.mobiusDown, BTree.mobiusUp, BTree.dot,
               BTree.dot_mobius_adj y0 x0, BTree.dot_mobius_adj y1 (BTree.sub x1 x0),
               BTree.dot_sub_right, BTree.mobiusUp_sub, BTree.dot_sub_left]
    omega

theorem BTree.sub_add_cancel_left : ∀ {n : Nat} (a b : BTree Int n),
    BTree.sub (BTree.add a b) a = b
  | 0, .leaf a, .leaf b => by simp only [BTree.sub, BTree.add]; congr 1; omega
  | _ + 1, .node al ar, .node bl br => by
    simp only [BTree.sub, BTree.add, BTree.sub_add_cancel_left al bl, BTree.sub_add_cancel_left ar br]

/-- Exact Möbius inversion: `mobiusDown (zetaDown c) = c` for ALL `n : Nat`. -/
theorem BTree.mobiusDown_zetaDown : ∀ {n : Nat} (c : BTree Int n),
    BTree.mobiusDown (BTree.zetaDown c) = c
  | 0, .leaf _ => rfl
  | _ + 1, .node c0 c1 => by
    simp only [BTree.zetaDown, BTree.mobiusDown, BTree.sub_add_cancel_left,
               BTree.mobiusDown_zetaDown c0, BTree.mobiusDown_zetaDown c1]

/-! ## Section 2: Bitmask / `finSumInt` Bridge to Multilinear Evaluation -/

private theorem finSumInt_cast {p q : Nat} (h : p = q) (u : Fin p → Int) (v : Fin q → Int)
    (huv : ∀ i (hi : i < p), u ⟨i, hi⟩ = v ⟨i, h ▸ hi⟩) :
    finSumInt u = finSumInt v := by
  subst h
  exact finSumInt_congr fun i => huv i.val i.isLt

private theorem finSumInt_split_add : ∀ (a b : Nat) (g : Fin (a + b) → Int),
    finSumInt g =
      finSumInt (fun i : Fin a => g ⟨i.val, by omega⟩) +
      finSumInt (fun j : Fin b => g ⟨a + j.val, by omega⟩)
  | 0, b, g => by
    have h0 : finSumInt (fun i : Fin 0 => g ⟨i.val, by omega⟩) = 0 := rfl
    rw [h0, Int.zero_add]
    exact finSumInt_cast (Nat.zero_add b) g (fun j => g ⟨0 + j.val, by omega⟩) (fun i hi => by
      congr 1; apply Fin.ext; dsimp; omega)
  | a + 1, b, g => by
    have hstep : a + 1 + b = (a + b) + 1 := by omega
    have hlhs : finSumInt g =
        g ⟨0, by omega⟩ + finSumInt (fun i : Fin (a + b) => g ⟨i.val + 1, by omega⟩) := by
      rw [finSumInt_cast hstep g (fun i : Fin ((a + b) + 1) => g ⟨i.val, by omega⟩) (fun _ _ => rfl)]
      rfl
    rw [hlhs, finSumInt_split_add a b (fun i : Fin (a + b) => g ⟨i.val + 1, by omega⟩)]
    have h1 : finSumInt (fun i : Fin (a + 1) => g ⟨i.val, by omega⟩) =
        g ⟨0, by omega⟩ + finSumInt (fun i : Fin a => g ⟨i.val + 1, by omega⟩) := rfl
    have h1' : finSumInt (fun i : Fin a => g ⟨(⟨i.val, by omega⟩ : Fin (a + b)).val + 1, by omega⟩) =
        finSumInt (fun i : Fin a => g ⟨i.val + 1, by omega⟩) :=
      finSumInt_congr fun _ => rfl
    have h2 : finSumInt (fun j : Fin b => g ⟨(⟨a + j.val, by omega⟩ : Fin (a + b)).val + 1, by omega⟩) =
        finSumInt (fun j : Fin b => g ⟨a + 1 + j.val, by omega⟩) :=
      finSumInt_congr fun j => congrArg g (Fin.ext (by dsimp; omega))
    rw [h1, h1', h2]; omega

theorem isSubmaskN_iff_testBit : ∀ (n s x : Nat),
    isSubmaskN n s x = true ↔ ∀ i : Nat, i < n → s.testBit i = true → x.testBit i = true
  | 0, _, _ => by simp [isSubmaskN]
  | n + 1, s, x => by
    simp only [isSubmaskN, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               beq_iff_eq, beq_eq_false_iff_ne, isSubmaskN_iff_testBit n (s / 2) (x / 2)]
    constructor
    · rintro ⟨h0, hrest⟩ i hi hsi
      cases i with
      | zero =>
        rw [Nat.testBit_zero] at hsi ⊢
        have hs1 : s % 2 = 1 := by simpa using hsi
        rcases h0 with hne | hx1
        · exact (hne hs1).elim
        · simp [hx1]
      | succ i' =>
        rw [Nat.testBit_succ] at hsi ⊢
        exact hrest i' (by omega) hsi
    · intro hall
      refine ⟨?_, fun i hi hsi => ?_⟩
      · by_cases hs1 : s % 2 = 1
        · right
          have h := hall 0 (by omega) (by rw [Nat.testBit_zero]; simp [hs1])
          rw [Nat.testBit_zero] at h
          simpa using h
        · exact Or.inl hs1
      · have h := hall (i + 1) (by omega) (by rw [Nat.testBit_succ]; exact hsi)
        rw [Nat.testBit_succ] at h
        exact h

private theorem testBit_eq_div_mod (m i : Nat) :
    m.testBit i = decide ((m / 2 ^ i) % 2 = 1) := by
  have h1 : m.testBit i = (m / 2 ^ i).testBit 0 := by
    rw [Nat.testBit_div_two_pow, Nat.zero_add]
  rw [h1, Nat.testBit_zero]

private theorem testBit_add_two_pow_lt {n m i : Nat} (_hm : m < 2 ^ n) (hi : i < n) :
    (m + 2 ^ n).testBit i = m.testBit i := by
  rw [testBit_eq_div_mod, testBit_eq_div_mod]
  have hmul : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
  have hdiv : (m + 2 ^ n) / 2 ^ i = m / 2 ^ i + 2 ^ (n - i) := by
    rw [hmul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
  have heven : 2 ^ (n - i) % 2 = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, n - i = k + 1 := ⟨n - i - 1, by omega⟩
    rw [hk, Nat.pow_succ]; omega
  rw [hdiv]
  have hmod : (m / 2 ^ i + 2 ^ (n - i)) % 2 = (m / 2 ^ i) % 2 := by omega
  rw [hmod]

private theorem testBit_add_two_pow_self {n m : Nat} (hm : m < 2 ^ n) :
    (m + 2 ^ n).testBit n = true := by
  rw [testBit_eq_div_mod]
  have hdiv : (m + 2 ^ n) / 2 ^ n = 1 := by
    rw [Nat.add_div_right _ (Nat.two_pow_pos n), Nat.div_eq_of_lt hm]
  rw [hdiv]; rfl

private theorem testBit_lt_two_pow_self {n m : Nat} (hm : m < 2 ^ n) :
    m.testBit n = false := by
  rw [testBit_eq_div_mod, Nat.div_eq_of_lt hm]; rfl

private theorem isSubmaskN_msb_00 {n s x : Nat} (hs : s < 2 ^ n) (_hx : x < 2 ^ n) :
    isSubmaskN (n + 1) s x = isSubmaskN n s x := by
  apply Bool.eq_iff_iff.mpr
  rw [isSubmaskN_iff_testBit, isSubmaskN_iff_testBit]
  constructor
  · intro h i hi hsi; exact h i (by omega) hsi
  · intro h i hi hsi
    by_cases hlt : i < n
    · exact h i hlt hsi
    · have heq : i = n := by omega
      subst heq
      rw [testBit_lt_two_pow_self hs] at hsi; exact absurd hsi (by decide)

private theorem isSubmaskN_msb_10 {n s x : Nat} (hs : s < 2 ^ n) (hx : x < 2 ^ n) :
    isSubmaskN (n + 1) (s + 2 ^ n) x = false := by
  cases h : isSubmaskN (n + 1) (s + 2 ^ n) x
  · rfl
  · rw [isSubmaskN_iff_testBit] at h
    have hx1 := h n (by omega) (testBit_add_two_pow_self hs)
    rw [testBit_lt_two_pow_self hx] at hx1
    exact absurd hx1 (by decide)

private theorem isSubmaskN_msb_01 {n s x : Nat} (hs : s < 2 ^ n) (hx : x < 2 ^ n) :
    isSubmaskN (n + 1) s (x + 2 ^ n) = isSubmaskN n s x := by
  apply Bool.eq_iff_iff.mpr
  rw [isSubmaskN_iff_testBit, isSubmaskN_iff_testBit]
  constructor
  · intro h i hi hsi
    have := h i (by omega) hsi
    rwa [testBit_add_two_pow_lt hx hi] at this
  · intro h i hi hsi
    by_cases hlt : i < n
    · rw [testBit_add_two_pow_lt hx hlt]; exact h i hlt hsi
    · have heq : i = n := by omega
      subst heq
      rw [testBit_lt_two_pow_self hs] at hsi; exact absurd hsi (by decide)

private theorem isSubmaskN_msb_11 {n s x : Nat} (hs : s < 2 ^ n) (hx : x < 2 ^ n) :
    isSubmaskN (n + 1) (s + 2 ^ n) (x + 2 ^ n) = isSubmaskN n s x := by
  apply Bool.eq_iff_iff.mpr
  rw [isSubmaskN_iff_testBit, isSubmaskN_iff_testBit]
  constructor
  · intro h i hi hsi
    have h1 : (s + 2 ^ n).testBit i = true := by rw [testBit_add_two_pow_lt hs hi]; exact hsi
    have h2 := h i (by omega) h1
    rwa [testBit_add_two_pow_lt hx hi] at h2
  · intro h i hi hsi
    by_cases hlt : i < n
    · rw [testBit_add_two_pow_lt hs hlt] at hsi
      rw [testBit_add_two_pow_lt hx hlt]; exact h i hlt hsi
    · have heq : i = n := by omega
      subst heq; exact testBit_add_two_pow_self hx

/-- Exact equivalence between `BTree.zetaDown` and `finSumInt` multilinear evaluation! -/
theorem BTree.zetaDown_get : ∀ {n : Nat} (c : BTree Int n) (x : Nat), x < 2 ^ n →
    (BTree.zetaDown c).get x =
      finSumInt (fun s : Fin (2 ^ n) => if isSubmaskN n s.val x then c.get s.val else 0)
  | 0, .leaf a, x, hx => by
    have h0 : x = 0 := by omega
    subst h0
    simp [BTree.zetaDown, BTree.get, finSumInt, isSubmaskN]
  | n + 1, .node c0 c1, x, hx => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hsplit : ∀ (g : Fin (2 ^ (n + 1)) → Int),
        finSumInt g =
          finSumInt (fun s : Fin (2 ^ n) => g ⟨s.val, by omega⟩) +
          finSumInt (fun s : Fin (2 ^ n) => g ⟨2 ^ n + s.val, by omega⟩) := by
      intro g
      rw [finSumInt_cast hpow g (fun i : Fin (2 ^ n + 2 ^ n) => g ⟨i.val, by omega⟩) (fun _ _ => rfl),
          finSumInt_split_add]
    rw [hsplit]
    by_cases hlt : x < 2 ^ n
    · have hlhs : (BTree.zetaDown (.node c0 c1)).get x = (BTree.zetaDown c0).get x := by
        simp only [BTree.zetaDown, BTree.get, ite_eq_left hlt]
      rw [hlhs, BTree.zetaDown_get c0 x hlt]
      have hlo : finSumInt (fun s : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) s.val x then (BTree.node c0 c1).get s.val else 0) =
          finSumInt (fun s : Fin (2 ^ n) => if isSubmaskN n s.val x then c0.get s.val else 0) :=
        finSumInt_congr fun s => by
          rw [isSubmaskN_msb_00 s.isLt hlt]; simp only [BTree.get, ite_eq_left s.isLt]
      have hhi : finSumInt (fun s : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) (2 ^ n + s.val) x then (BTree.node c0 c1).get (2 ^ n + s.val) else 0) = 0 := by
        refine (finSumInt_congr fun s => ?_).trans finSumInt_zero
        have heq : 2 ^ n + s.val = s.val + 2 ^ n := Nat.add_comm _ _
        rw [heq, isSubmaskN_msb_10 s.isLt hlt]; rfl
      rw [hlo, hhi]; omega
    · have hlhs : (BTree.zetaDown (.node c0 c1)).get x =
          (BTree.zetaDown c0).get (x - 2 ^ n) + (BTree.zetaDown c1).get (x - 2 ^ n) := by
        simp only [BTree.zetaDown, BTree.get, ite_eq_right hlt, BTree.get_add]
      have hx' : x - 2 ^ n < 2 ^ n := by omega
      have hx_eq : x = (x - 2 ^ n) + 2 ^ n := by omega
      rw [hlhs, BTree.zetaDown_get c0 (x - 2 ^ n) hx', BTree.zetaDown_get c1 (x - 2 ^ n) hx']
      have hlo : finSumInt (fun s : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) s.val x then (BTree.node c0 c1).get s.val else 0) =
          finSumInt (fun s : Fin (2 ^ n) => if isSubmaskN n s.val (x - 2 ^ n) then c0.get s.val else 0) :=
        finSumInt_congr fun s => by
          have hsm : isSubmaskN (n + 1) s.val x = isSubmaskN n s.val (x - 2 ^ n) := by
            conv => lhs; rw [hx_eq]
            exact isSubmaskN_msb_01 s.isLt hx'
          rw [hsm]; simp only [BTree.get, ite_eq_left s.isLt]
      have hhi : finSumInt (fun s : Fin (2 ^ n) =>
          if isSubmaskN (n + 1) (2 ^ n + s.val) x then (BTree.node c0 c1).get (2 ^ n + s.val) else 0) =
          finSumInt (fun s : Fin (2 ^ n) => if isSubmaskN n s.val (x - 2 ^ n) then c1.get s.val else 0) :=
        finSumInt_congr fun s => by
          have heq : 2 ^ n + s.val = s.val + 2 ^ n := Nat.add_comm _ _
          have hnot : ¬ (s.val + 2 ^ n < 2 ^ n) := by omega
          have hsm : isSubmaskN (n + 1) (2 ^ n + s.val) x = isSubmaskN n s.val (x - 2 ^ n) := by
            conv => lhs; rw [heq, hx_eq]
            exact isSubmaskN_msb_11 s.isLt hx'
          rw [hsm, heq]; simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel]
      rw [hlo, hhi]

theorem popcountN_lt_pow : ∀ (n m : Nat), m < 2 ^ n → popcountN (n + 1) m = popcountN n m
  | 0, m, hm => by
    have h0 : m = 0 := by omega
    subst h0; rfl
  | n + 1, m, hm => by
    have hdiv : m / 2 < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
    conv => lhs; unfold popcountN
    conv => rhs; unfold popcountN
    rw [popcountN_lt_pow n (m / 2) hdiv]

theorem popcountN_add_pow : ∀ (n m : Nat), m < 2 ^ n →
    popcountN (n + 1) (m + 2 ^ n) = popcountN n m + 1
  | 0, m, hm => by
    have h0 : m = 0 := by omega
    subst h0; rfl
  | n + 1, m, hm => by
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : m / 2 < 2 ^ n := by rw [hpow] at hm; omega
    have hmod : (m + 2 ^ (n + 1)) % 2 = m % 2 := by rw [hpow]; omega
    have hq : (m + 2 ^ (n + 1)) / 2 = m / 2 + 2 ^ n := by rw [hpow]; omega
    conv => lhs; unfold popcountN
    conv => rhs; unfold popcountN
    rw [hmod, hq, popcountN_add_pow n (m / 2) hdiv]
    omega

/-- Exact identity expressing `popcountN n m` as `finSumInt` of `m.testBit i`. -/
theorem popcountN_eq_finSumInt : ∀ (n m : Nat),
    (popcountN n m : Int) = finSumInt (fun i : Fin n => if m.testBit i.val then 1 else 0)
  | 0, _ => rfl
  | n + 1, m => by
    unfold popcountN
    simp only [finSumInt, Nat.testBit_zero]
    have ih := popcountN_eq_finSumInt n (m / 2)
    have htail : finSumInt (fun i : Fin n => if m.testBit i.succ.val then (1 : Int) else 0) =
        finSumInt (fun i : Fin n => if (m / 2).testBit i.val then 1 else 0) :=
      finSumInt_congr fun i => by simp only [Fin.val_succ, Nat.testBit_succ]
    rw [htail, ← ih]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h] <;> omega

/-! ## Section 3: Depth-0 Support & Upper-Bound Soundness on `BTree` -/

/-- Recursive check that every nonzero leaf of `y` lies in `{S | p S = true}`. -/
def BTree.checkSupport (p : Nat → Bool) : {n : Nat} → Nat → BTree Int n → Bool
  | 0, base, .leaf yv => (yv == 0) || p base
  | n + 1, base, .node l r =>
      BTree.checkSupport p base l && BTree.checkSupport p (base + 2 ^ n) r

theorem BTree.dot_eq_zero_of_checkSupport (p : Nat → Bool) :
    ∀ {n : Nat} (base : Nat) (y c : BTree Int n),
      BTree.checkSupport p base y = true →
      (∀ m < 2 ^ n, p (base + m) = true → c.get m = 0) →
      BTree.dot y c = 0
  | 0, base, .leaf yv, .leaf cv, hsupp, hc => by
    simp only [BTree.checkSupport, Bool.or_eq_true, beq_iff_eq] at hsupp
    simp only [BTree.dot]
    rcases hsupp with rfl | hp
    · simp
    · have h0 := hc 0 (by decide) (by simpa using hp)
      simp only [BTree.get] at h0
      rw [h0]; simp
  | n + 1, base, .node yl yr, .node cl cr, hsupp, hc => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [BTree.checkSupport, Bool.and_eq_true] at hsupp
    simp only [BTree.dot]
    have hL := BTree.dot_eq_zero_of_checkSupport p base yl cl hsupp.1 fun m hm hp => by
      have h := hc m (by omega) hp
      simp only [BTree.get, ite_eq_left hm] at h
      exact h
    have hR := BTree.dot_eq_zero_of_checkSupport p (base + 2 ^ n) yr cr hsupp.2 fun m hm hp => by
      have h := hc (m + 2 ^ n) (by omega) (by
        have heq : base + (m + 2 ^ n) = base + 2 ^ n + m := by omega
        rw [heq]; exact hp)
      have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
      simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at h
      exact h
    rw [hL, hR]; rfl

/-- Exact upper bound on `dot c x` over all `x ∈ [0,1]^{2^n}` with `x(0)=0, x(e_i)=1`. -/
def BTree.ubTree : {n : Nat} → Nat → BTree Int n → Int
  | 0, wt, .leaf cv =>
      if wt == 0 then 0
      else if wt == 1 then cv
      else if 0 < cv then cv else 0
  | _ + 1, wt, .node l r =>
      BTree.ubTree wt l + BTree.ubTree (wt + 1) r

theorem BTree.dot_le_ubTree : ∀ {n : Nat} (wt : Nat) (c x : BTree Int n),
    (∀ m < 2 ^ n, wt + popcountN n m = 0 → x.get m = 0) →
    (∀ m < 2 ^ n, wt + popcountN n m = 1 → x.get m = 1) →
    (∀ m < 2 ^ n, 0 ≤ x.get m ∧ x.get m ≤ 1) →
    BTree.dot c x ≤ BTree.ubTree wt c
  | 0, wt, .leaf cv, .leaf xv, h0, h1, h01 => by
    simp only [BTree.dot, BTree.ubTree]
    by_cases hw0 : wt = 0
    · simp only [hw0, beq_self_eq_true, ↓reduceIte]
      have hx0 := h0 0 (by decide) (by simp [hw0, popcountN])
      simp only [BTree.get] at hx0
      rw [hx0]; simp
    · have hne0 : (wt == 0) = false := beq_false_of_ne hw0
      simp only [hne0]
      by_cases hw1 : wt = 1
      · simp only [hw1, beq_self_eq_true, ↓reduceIte]
        have hx1 := h1 0 (by decide) (by simp [hw1, popcountN])
        simp only [BTree.get] at hx1
        rw [hx1, Int.mul_one]; exact Int.le_refl _
      · have hne1 : (wt == 1) = false := beq_false_of_ne hw1
        simp only [hne1]
        have hb := h01 0 (by decide)
        simp only [BTree.get] at hb
        have hcase : xv = 0 ∨ xv = 1 := by omega
        rcases hcase with rfl | rfl
        · simp; split <;> omega
        · simp; split <;> omega
  | n + 1, wt, .node cl cr, .node xl xr, h0, h1, h01 => by
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    simp only [BTree.dot, BTree.ubTree]
    have hL := BTree.dot_le_ubTree wt cl xl
      (fun m hm hw => by
        have h := h0 m (by omega) (by rw [popcountN_lt_pow n m hm]; exact hw)
        simp only [BTree.get, ite_eq_left hm] at h; exact h)
      (fun m hm hw => by
        have h := h1 m (by omega) (by rw [popcountN_lt_pow n m hm]; exact hw)
        simp only [BTree.get, ite_eq_left hm] at h; exact h)
      (fun m hm => by
        have h := h01 m (by omega)
        simp only [BTree.get, ite_eq_left hm] at h; exact h)
    have hR := BTree.dot_le_ubTree (wt + 1) cr xr
      (fun m hm hw => by
        have h := h0 (m + 2 ^ n) (by omega) (by rw [popcountN_add_pow n m hm]; omega)
        have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
        simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at h; exact h)
      (fun m hm hw => by
        have h := h1 (m + 2 ^ n) (by omega) (by rw [popcountN_add_pow n m hm]; omega)
        have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
        simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at h; exact h)
      (fun m hm => by
        have h := h01 (m + 2 ^ n) (by omega)
        have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
        simp only [BTree.get, ite_eq_right hnot, Nat.add_sub_cancel] at h; exact h)
    omega

/-! ## Section 4: Canonical Case Refutations (Disjoint `{0,1},{2,3}` & Adjacent `{0,1},{1,2}`) -/

/-- Support predicate for forbidden monomials: `|S| ≥ 5`, or `|S| = 4` containing pair `p1` or `p2`. -/
def isForbiddenMask9 (p1 p2 S : Nat) : Bool :=
  (5 ≤ popcountN 9 S) || ((popcountN 9 S == 4) && (isSubmaskN 9 p1 S || isSubmaskN 9 p2 S))

/-- Exact kernel verification of Case 1 (disjoint pairs `{0,1}` mask `3`, `{2,3}` mask `12`):
support matches forbidden rows and `ubTree 0 (mobiusUp dualY_disjoint) = -894 < 0`. -/
theorem cert_disjoint_01_23 :
    BTree.checkSupport (isForbiddenMask9 3 12) 0 dualY_disjoint = true ∧
    BTree.ubTree 0 (BTree.mobiusUp dualY_disjoint) = -894 := by
  decide

/-- Exact kernel verification of Case 2 (adjacent pairs `{0,1}` mask `3`, `{1,2}` mask `6`):
support matches forbidden rows and `ubTree 0 (mobiusUp dualY_adjacent) = -204 < 0`. -/
theorem cert_adjacent_01_12 :
    BTree.checkSupport (isForbiddenMask9 3 6) 0 dualY_adjacent = true ∧
    BTree.ubTree 0 (BTree.mobiusUp dualY_adjacent) = -204 := by
  decide

private theorem popcountN_eq_zero_iff : ∀ (n m : Nat), m < 2 ^ n → (popcountN n m = 0 ↔ m = 0)
  | 0, m, hm => by
    have h0 : m = 0 := by omega
    subst h0; simp [popcountN]
  | n + 1, m, hm => by
    have hdiv : m / 2 < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
    unfold popcountN
    have ih := popcountN_eq_zero_iff n (m / 2) hdiv
    constructor
    · intro h
      have h1 : m % 2 = 0 := by omega
      have h2 : popcountN n (m / 2) = 0 := by omega
      have h3 : m / 2 = 0 := ih.mp h2
      omega
    · intro h; subst h; simp [ih.mpr rfl]

private theorem popcountN_eq_one_imp : ∀ (n m : Nat), m < 2 ^ n → popcountN n m = 1 →
    ∃ i : Fin n, m = 2 ^ i.val
  | 0, m, hm, hp => by
    have h0 : m = 0 := by omega
    subst h0; simp [popcountN] at hp
  | n + 1, m, hm, hp => by
    have hdiv : m / 2 < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
    unfold popcountN at hp
    by_cases hmod : m % 2 = 1
    · have h0 : popcountN n (m / 2) = 0 := by omega
      have hd0 : m / 2 = 0 := (popcountN_eq_zero_iff n (m / 2) hdiv).mp h0
      exact ⟨⟨0, Nat.zero_lt_succ n⟩, by simp; omega⟩
    · have hmod0 : m % 2 = 0 := by omega
      have h1 : popcountN n (m / 2) = 1 := by omega
      obtain ⟨i, hi⟩ := popcountN_eq_one_imp n (m / 2) hdiv h1
      exact ⟨i.succ, by simp only [Fin.succ, Nat.pow_succ]; omega⟩

/-- Core refutation engine: given any `dualY` certified on `(p1, p2)` with `ubTree < 0`,
no `{0,1}`-valued degree-`≤ 4` function with `f(0)=0, f(e_i)=1` can miss both `p1` and `p2`. -/
private theorem refute_canonical_pair
    (p1 p2 : Nat) (dualY : BTree Int 9)
    (hsupp : BTree.checkSupport (isForbiddenMask9 p1 p2) 0 dualY = true)
    (hub : BTree.ubTree 0 (BTree.mobiusUp dualY) < 0)
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (hforb : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        (isSubmaskN 9 p1 s.val = true ∨ isSubmaskN 9 p2 s.val = true) → coef s = 0) :
    False := by
  let xT : BTree Int 9 := BTree.ofFn 9 f
  let cT : BTree Int 9 := BTree.ofFn 9 (fun s => if h : s < 512 then coef ⟨s, h⟩ else 0)
  have hzeta : BTree.zetaDown cT = xT := by
    apply BTree.ext
    intro m hm
    rw [BTree.zetaDown_get cT m hm, BTree.get_ofFn 9 f m hm, heval m hm]
    apply finSumInt_congr
    intro s
    split
    · rw [BTree.get_ofFn 9 _ s.val s.isLt, dite_eq_left s.isLt]
    · rfl
  have hmob : BTree.mobiusDown xT = cT := by
    rw [← hzeta, BTree.mobiusDown_zetaDown]
  have hzero : BTree.dot dualY (BTree.mobiusDown xT) = 0 := by
    rw [hmob]
    apply BTree.dot_eq_zero_of_checkSupport (isForbiddenMask9 p1 p2) 0 dualY cT hsupp
    intro m hm hp
    simp only [Nat.zero_add, isForbiddenMask9, Bool.or_eq_true, Bool.and_eq_true,
               decide_eq_true_eq, beq_iff_eq] at hp
    rw [BTree.get_ofFn 9 _ m hm, dite_eq_left hm]
    rcases hp with h5 | ⟨h4, hp12⟩
    · exact hdeg ⟨m, hm⟩ (by dsimp only; omega)
    · exact hforb ⟨m, hm⟩ h4 hp12
  have hadj : BTree.dot (BTree.mobiusUp dualY) xT = 0 := by
    rw [← BTree.dot_mobius_adj, hzero]
  have hle : BTree.dot (BTree.mobiusUp dualY) xT ≤ BTree.ubTree 0 (BTree.mobiusUp dualY) := by
    apply BTree.dot_le_ubTree 0 (BTree.mobiusUp dualY) xT
    · intro m hm hw
      rw [Nat.zero_add] at hw
      have hm0 := (popcountN_eq_zero_iff 9 m hm).mp hw
      rw [BTree.get_ofFn 9 f m hm, hm0, hf0]
    · intro m hm hw
      rw [Nat.zero_add] at hw
      obtain ⟨i, rfl⟩ := popcountN_eq_one_imp 9 m hm hw
      rw [BTree.get_ofFn 9 f (2 ^ i.val) hm, hfe i]
    · intro m hm
      rw [BTree.get_ofFn 9 f m hm]
      rcases hbool m hm with h | h <;> omega
  omega

/-- Canonical Case 1 refutation: no degree-`≤ 4` full-sensitivity 9-bit Boolean function
can miss both `{0, 1}` and `{2, 3}` from its degree-4 monomials. -/
theorem refute_disjoint_01_23
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (hforb : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        (isSubmaskN 9 3 s.val = true ∨ isSubmaskN 9 12 s.val = true) → coef s = 0) :
    False :=
  refute_canonical_pair 3 12 dualY_disjoint cert_disjoint_01_23.1
    (by rw [cert_disjoint_01_23.2]; decide) f coef hbool hf0 hfe hdeg heval hforb

/-- Canonical Case 2 refutation: no degree-`≤ 4` full-sensitivity 9-bit Boolean function
can miss both `{0, 1}` and `{1, 2}` from its degree-4 monomials. -/
theorem refute_adjacent_01_12
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (hforb : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        (isSubmaskN 9 3 s.val = true ∨ isSubmaskN 9 6 s.val = true) → coef s = 0) :
    False :=
  refute_canonical_pair 3 6 dualY_adjacent cert_adjacent_01_12.1
    (by rw [cert_adjacent_01_12.2]; decide) f coef hbool hf0 hfe hdeg heval hforb

/-! ## Section 5: Symbolic `S_9` Coordinate-Swap Symmetry & Unsymmetrized Main Theorem -/

/-- Action of a transposition `swapFin9 p q` on `Fin 9`. -/
def swapFin9 (p q i : Fin 9) : Fin 9 :=
  if i == p then q else if i == q then p else i

/-- Swap coordinates `p` and `q` in a bitmask `m` via exact bitwise XOR. -/
def swapBit9 (p q : Fin 9) (m : Nat) : Nat :=
  if m.testBit p.val == m.testBit q.val then m
  else m ^^^ (2 ^ p.val ||| 2 ^ q.val)

private theorem swapFin9_self_inv (p q i : Fin 9) : swapFin9 p q (swapFin9 p q i) = i := by
  have h : ∀ (a b k : Fin 9), swapFin9 a b (swapFin9 a b k) = k := by decide
  exact h p q i

private theorem swapBit9_testBit_any (p q : Fin 9) (m i : Nat) :
    (swapBit9 p q m).testBit i =
      if i = p.val then m.testBit q.val
      else if i = q.val then m.testBit p.val
      else m.testBit i := by
  unfold swapBit9
  by_cases hsame : m.testBit p.val = m.testBit q.val
  · rw [ite_eq_left (beq_iff_eq.mpr hsame)]
    by_cases hp : i = p.val
    · rw [ite_eq_left hp, hp, hsame]
    · rw [ite_eq_right hp]
      by_cases hq : i = q.val
      · rw [ite_eq_left hq, hq, ← hsame]
      · rw [ite_eq_right hq]
  · have hne_b : (m.testBit p.val == m.testBit q.val) = false := beq_false_of_ne hsame
    rw [ite_eq_right (by simp [hne_b])]
    rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hp : i = p.val
    · rw [ite_eq_left hp, hp]
      simp only [decide_true, Bool.true_or]
      cases hpv : m.testBit p.val <;> cases hqv : m.testBit q.val <;> simp_all
    · rw [ite_eq_right hp]
      have hpf : decide (p.val = i) = false := decide_eq_false (Ne.symm hp)
      rw [hpf, Bool.false_or]
      by_cases hq : i = q.val
      · rw [ite_eq_left hq, hq]
        simp only [decide_true]
        cases hpv : m.testBit p.val <;> cases hqv : m.testBit q.val <;> simp_all
      · rw [ite_eq_right hq]
        have hqf : decide (q.val = i) = false := decide_eq_false (Ne.symm hq)
        rw [hqf, Bool.xor_false]

private theorem swapBit9_testBit_fin (p q i : Fin 9) (m : Nat) :
    (swapBit9 p q m).testBit i.val = m.testBit (swapFin9 p q i).val := by
  rw [swapBit9_testBit_any]
  by_cases hp : i = p
  · subst hp
    have hsw : swapFin9 i q i = q := by simp [swapFin9]
    rw [ite_eq_left rfl, hsw]
  · have hpv : i.val ≠ p.val := fun h => hp (Fin.ext h)
    rw [ite_eq_right hpv]
    by_cases hq : i = q
    · subst hq
      have hsw : swapFin9 p i i = p := by simp [swapFin9, beq_false_of_ne hp]
      rw [ite_eq_left rfl, hsw]
    · have hqv : i.val ≠ q.val := fun h => hq (Fin.ext h)
      have hsw : swapFin9 p q i = i := by simp [swapFin9, beq_false_of_ne hp, beq_false_of_ne hq]
      rw [ite_eq_right hqv, hsw]

private theorem swapBit9_lt (p q : Fin 9) (m : Fin 512) : swapBit9 p q m.val < 512 := by
  change swapBit9 p q m.val < 2 ^ 9
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [swapBit9_testBit_any]
  have hne1 : i ≠ p.val := by omega
  have hne2 : i ≠ q.val := by omega
  rw [ite_eq_right hne1, ite_eq_right hne2]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le m.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) hi))

private theorem swapBit9_invol (p q : Fin 9) (m : Nat) :
    swapBit9 p q (swapBit9 p q m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [swapBit9_testBit_any, swapBit9_testBit_any, swapBit9_testBit_any, swapBit9_testBit_any]
  by_cases hp : i = p.val
  · subst hp
    by_cases hpq : p.val = q.val
    · rw [← hpq]; simp
    · simp [Ne.symm hpq]
  · by_cases hq : i = q.val
    · subst hq
      simp [hp]
    · simp [hp, hq]

private theorem swapBit9_zero (p q : Fin 9) : swapBit9 p q 0 = 0 := by
  unfold swapBit9; simp [Nat.zero_testBit]

private theorem swapBit9_pow2 (p q i : Fin 9) :
    swapBit9 p q (2 ^ i.val) = 2 ^ (swapFin9 p q i).val := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [swapBit9_testBit_any, Nat.testBit_two_pow, Nat.testBit_two_pow,
      Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases hkp : k = p.val
  · subst hkp
    rw [ite_eq_left rfl]
    by_cases hiq : i = q
    · subst hiq
      have hsw : swapFin9 p i i = p := by
        dsimp only [swapFin9]
        by_cases h : i = p
        · subst h; simp
        · simp [beq_false_of_ne h]
      rw [hsw]; simp
    · have hne1 : i.val ≠ q.val := fun h => hiq (Fin.ext h)
      have hne2 : (swapFin9 p q i).val ≠ p.val := by
        intro h
        have heq : swapFin9 p q i = p := Fin.ext h
        have hback := congrArg (swapFin9 p q) heq
        rw [swapFin9_self_inv] at hback
        have hsp : swapFin9 p q p = q := by simp [swapFin9]
        rw [hsp] at hback
        exact hiq hback
      simp [hne1, hne2]
  · rw [ite_eq_right hkp]
    by_cases hkq : k = q.val
    · subst hkq
      rw [ite_eq_left rfl]
      by_cases hip : i = p
      · subst hip
        have hsw : swapFin9 i q i = q := by simp [swapFin9]
        rw [hsw]; simp
      · have hne1 : i.val ≠ p.val := fun h => hip (Fin.ext h)
        have hne2 : (swapFin9 p q i).val ≠ q.val := by
          intro h
          have heq : swapFin9 p q i = q := Fin.ext h
          have hback := congrArg (swapFin9 p q) heq
          rw [swapFin9_self_inv] at hback
          have hsq : swapFin9 p q q = p := by
            dsimp only [swapFin9]
            by_cases h : q = p
            · subst h; simp
            · simp [beq_false_of_ne h]
          rw [hsq] at hback
          exact hip hback
        simp [hne1, hne2]
    · rw [ite_eq_right hkq]
      by_cases hik : i.val = k
      · have hne1 : i ≠ p := fun h => hkp (by rw [← hik, h])
        have hne2 : i ≠ q := fun h => hkq (by rw [← hik, h])
        have hsw : swapFin9 p q i = i := by
          simp [swapFin9, beq_false_of_ne hne1, beq_false_of_ne hne2]
        rw [hsw, hik]
      · have hne2 : (swapFin9 p q i).val ≠ k := by
          intro h
          dsimp only [swapFin9] at h
          by_cases h1 : i = p
          · subst h1; simp at h; exact hkq h.symm
          · by_cases h2 : i = q
            · subst h2; simp [beq_false_of_ne h1] at h; exact hkp h.symm
            · simp [beq_false_of_ne h1, beq_false_of_ne h2] at h; exact hik h
        simp [hik, hne2]

/-- A transposition / involution on `Fin n` preserves `finSumInt`. -/
private theorem finSumInt_invol_perm {n : Nat} (σ : Fin n → Fin n)
    (hinvol : ∀ i, σ (σ i) = i) (g : Fin n → Int) :
    finSumInt (fun i => g (σ i)) = finSumInt g := by
  have hdelta : ∀ (m : Nat) (k : Fin m) (val : Int),
      finSumInt (fun i : Fin m => if i = k then val else 0) = val := by
    intro m
    induction m with
    | zero => intro k; exact Fin.elim0 k
    | succ m ih =>
      intro k val
      simp only [finSumInt]
      cases k using Fin.cases with
      | zero =>
        have h0 : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = 0 := rfl
        rw [ite_eq_left h0]
        have hz : finSumInt (fun i : Fin m => if i.succ = 0 then val else 0) = 0 := by
          refine (finSumInt_congr fun i => ?_).trans finSumInt_zero
          have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
          exact ite_eq_right hne
        rw [hz]; omega
      | succ k' =>
        have hne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ k'.succ := by
          intro h; exact Fin.succ_ne_zero k' h.symm
        rw [ite_eq_right hne]
        have hstep : finSumInt (fun i : Fin m => if i.succ = k'.succ then val else 0) =
            finSumInt (fun i : Fin m => if i = k' then val else 0) :=
          finSumInt_congr fun i => by
            by_cases h : i = k'
            · subst h; simp
            · have hs : i.succ ≠ k'.succ := fun heq => h (Fin.succ_inj.mp heq)
              simp [h, hs]
        rw [hstep, ih k' val]; omega
  calc finSumInt (fun i => g (σ i))
      = finSumInt (fun i => finSumInt (fun j => if j = σ i then g (σ i) else 0)) := by
          exact finSumInt_congr fun i => (hdelta n (σ i) (g (σ i))).symm
    _ = finSumInt (fun j => finSumInt (fun i => if j = σ i then g (σ i) else 0)) :=
          finSumInt_comm _
    _ = finSumInt (fun j => finSumInt (fun i => if i = σ j then g j else 0)) := by
          apply finSumInt_congr; intro j; apply finSumInt_congr; intro i
          by_cases h : i = σ j
          · subst h; rw [hinvol j]; simp
          · have h2 : j ≠ σ i := fun heq => h (by rw [heq, hinvol i])
            simp [h, h2]
    _ = finSumInt g := by
          exact finSumInt_congr fun j => hdelta n (σ j) (g j)

private theorem swapBit9_popcount (p q : Fin 9) (m : Nat) :
    popcountN 9 (swapBit9 p q m) = popcountN 9 m := by
  have hint : (popcountN 9 (swapBit9 p q m) : Int) = (popcountN 9 m : Int) := by
    rw [popcountN_eq_finSumInt, popcountN_eq_finSumInt]
    have hcongr : finSumInt (fun i : Fin 9 => if (swapBit9 p q m).testBit i.val then (1 : Int) else 0) =
        finSumInt (fun i : Fin 9 => if m.testBit (swapFin9 p q i).val then 1 else 0) :=
      finSumInt_congr fun i => by rw [swapBit9_testBit_fin]
    rw [hcongr]
    exact finSumInt_invol_perm (swapFin9 p q) (swapFin9_self_inv p q)
      (fun i : Fin 9 => if m.testBit i.val then 1 else 0)
  omega

private theorem swapBit9_submask (p q : Fin 9) (s x : Nat) :
    isSubmaskN 9 (swapBit9 p q s) (swapBit9 p q x) = isSubmaskN 9 s x := by
  apply Bool.eq_iff_iff.mpr
  rw [isSubmaskN_iff_testBit, isSubmaskN_iff_testBit]
  constructor
  · intro h i hi hsi
    let fi : Fin 9 := ⟨i, hi⟩
    let gj : Fin 9 := swapFin9 p q fi
    have hs' : (swapBit9 p q s).testBit gj.val = true := by
      rw [swapBit9_testBit_fin, swapFin9_self_inv]; exact hsi
    have hx' := h gj.val gj.isLt hs'
    rwa [swapBit9_testBit_fin, swapFin9_self_inv] at hx'
  · intro h i hi hsi
    let fi : Fin 9 := ⟨i, hi⟩
    rw [swapBit9_testBit_fin p q fi s] at hsi
    rw [swapBit9_testBit_fin p q fi x]
    exact h (swapFin9 p q fi).val (swapFin9 p q fi).isLt hsi

/-- Helper: apply a coordinate swap `(p, q)` to `(f, coef)` preserving ALL hypotheses! -/
private theorem swap_preserves_model
    (p q : Fin 9) (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0)) :
    let f' : Nat → Int := fun m => f (swapBit9 p q m)
    let coef' : Fin 512 → Int := fun s => coef ⟨swapBit9 p q s.val, swapBit9_lt p q s⟩
    (∀ m < 512, f' m = 0 ∨ f' m = 1) ∧
    (f' 0 = 0) ∧
    (∀ i : Fin 9, f' (2 ^ i.val) = 1) ∧
    (∀ s : Fin 512, 4 < popcountN 9 s.val → coef' s = 0) ∧
    (∀ x < 512, f' x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef' s else 0)) := by
  intro f' coef'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    exact hbool (swapBit9 p q m) (swapBit9_lt p q ⟨m, hm⟩)
  · dsimp only [f']; rw [swapBit9_zero]; exact hf0
  · intro i
    dsimp only [f']
    rw [swapBit9_pow2]
    exact hfe (swapFin9 p q i)
  · intro s hs
    dsimp only [coef']
    apply hdeg
    simpa [swapBit9_popcount] using hs
  · intro x hx
    dsimp only [f', coef']
    let xf : Fin 512 := ⟨x, hx⟩
    rw [heval (swapBit9 p q x) (swapBit9_lt p q xf)]
    let σ : Fin 512 → Fin 512 := fun s => ⟨swapBit9 p q s.val, swapBit9_lt p q s⟩
    have hinvol : ∀ s : Fin 512, σ (σ s) = s := fun s => Fin.ext (swapBit9_invol p q s.val)
    rw [← finSumInt_invol_perm σ hinvol]
    apply finSumInt_congr
    intro s
    rw [swapBit9_submask p q s.val x]

private theorem pair_missing_after_swap
    (p q u v : Fin 9) (coef : Fin 512 → Int)
    (hmiss : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit u.val = true → s.val.testBit v.val = true → coef s = 0) :
    ∀ s : Fin 512, popcountN 9 s.val = 4 →
      s.val.testBit (swapFin9 p q u).val = true →
      s.val.testBit (swapFin9 p q v).val = true →
      coef ⟨swapBit9 p q s.val, swapBit9_lt p q s⟩ = 0 := by
  intro s hs hu hv
  let s' : Fin 512 := ⟨swapBit9 p q s.val, swapBit9_lt p q s⟩
  apply hmiss s'
  · exact swapBit9_popcount p q s.val ▸ hs
  · rw [swapBit9_testBit_fin]; exact hu
  · rw [swapBit9_testBit_fin]; exact hv

private theorem submask_pair_iff_testBit (u v : Fin 9) (huv : u ≠ v) (s : Nat) :
    isSubmaskN 9 (2 ^ u.val + 2 ^ v.val) s = true ↔
      s.testBit u.val = true ∧ s.testBit v.val = true := by
  have hbit : ∀ i : Nat, i < 9 →
      (2 ^ u.val + 2 ^ v.val).testBit i = (decide (i = u.val) || decide (i = v.val)) := by
    have hall : ∀ (a b c : Fin 9), a ≠ b →
        (2 ^ a.val + 2 ^ b.val).testBit c.val = (decide (c.val = a.val) || decide (c.val = b.val)) := by
      decide
    intro i hi
    exact hall u v ⟨i, hi⟩ huv
  rw [isSubmaskN_iff_testBit]
  constructor
  · intro h
    refine ⟨h u.val u.isLt ?_, h v.val v.isLt ?_⟩
    · rw [hbit u.val u.isLt]; simp
    · rw [hbit v.val v.isLt]; simp
  · rintro ⟨hu, hv⟩ i hi hbi
    rw [hbit i hi, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hbi
    rcases hbi with rfl | rfl
    · exact hu
    · exact hv

private theorem swapFin9_inj (p q x y : Fin 9) (hxy : x ≠ y) : swapFin9 p q x ≠ swapFin9 p q y :=
  fun h => hxy (by have := congrArg (swapFin9 p q) h; rwa [swapFin9_self_inv, swapFin9_self_inv] at this)

private theorem swapFin9_fix {p q x : Fin 9} (h1 : x ≠ p) (h2 : x ≠ q) : swapFin9 p q x = x := by
  simp [swapFin9, beq_false_of_ne h1, beq_false_of_ne h2]

/-- Disjoint-pairs reduction: ANY 4 distinct coordinates `(a, b, c, d)` reduce via ≤ 4 swaps
to the canonical disjoint case `({0, 1}, {2, 3})`. -/
private theorem refute_any_disjoint
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (a b c d : Fin 9)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hmiss1 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit a.val = true → s.val.testBit b.val = true → coef s = 0)
    (hmiss2 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit c.val = true → s.val.testBit d.val = true → coef s = 0) :
    False := by
  -- Step 1: swap `a` to `0`
  have hm1 := swap_preserves_model a (0 : Fin 9) f coef hbool hf0 hfe hdeg heval
  let b1 := swapFin9 a 0 b
  let c1 := swapFin9 a 0 c
  let d1 := swapFin9 a 0 d
  have ha1 : swapFin9 a 0 a = (0 : Fin 9) := by simp [swapFin9]
  have h1_miss1 := pair_missing_after_swap a 0 a b coef hmiss1
  have h1_miss2 := pair_missing_after_swap a 0 c d coef hmiss2
  rw [ha1] at h1_miss1
  have hb1_ne0 : b1 ≠ 0 := ha1 ▸ swapFin9_inj a 0 b a hab.symm
  have hc1_ne0 : c1 ≠ 0 := ha1 ▸ swapFin9_inj a 0 c a hac.symm
  have hd1_ne0 : d1 ≠ 0 := ha1 ▸ swapFin9_inj a 0 d a had.symm
  have hbc1 : b1 ≠ c1 := swapFin9_inj a 0 b c hbc
  have hbd1 : b1 ≠ d1 := swapFin9_inj a 0 b d hbd
  have hcd1 : c1 ≠ d1 := swapFin9_inj a 0 c d hcd
  -- Step 2: swap `b1` to `1` (fixes `0`)
  let f1 := fun m => f (swapBit9 a 0 m)
  let coef1 : Fin 512 → Int := fun s => coef ⟨swapBit9 a 0 s.val, swapBit9_lt a 0 s⟩
  have hm2 := swap_preserves_model b1 1 f1 coef1 hm1.1 hm1.2.1 hm1.2.2.1 hm1.2.2.2.1 hm1.2.2.2.2
  have h0_fix2 : swapFin9 b1 1 0 = 0 := swapFin9_fix hb1_ne0.symm (by decide)
  have hb2 : swapFin9 b1 1 b1 = 1 := by simp [swapFin9]
  let c2 := swapFin9 b1 1 c1
  let d2 := swapFin9 b1 1 d1
  have h2_miss1 := pair_missing_after_swap b1 1 0 b1 coef1 h1_miss1
  have h2_miss2 := pair_missing_after_swap b1 1 c1 d1 coef1 h1_miss2
  rw [h0_fix2, hb2] at h2_miss1
  have hc2_ne0 : c2 ≠ 0 := h0_fix2 ▸ swapFin9_inj b1 1 c1 0 hc1_ne0
  have hd2_ne0 : d2 ≠ 0 := h0_fix2 ▸ swapFin9_inj b1 1 d1 0 hd1_ne0
  have hc2_ne1 : c2 ≠ 1 := hb2 ▸ swapFin9_inj b1 1 c1 b1 hbc1.symm
  have hd2_ne1 : d2 ≠ 1 := hb2 ▸ swapFin9_inj b1 1 d1 b1 hbd1.symm
  have hcd2 : c2 ≠ d2 := swapFin9_inj b1 1 c1 d1 hcd1
  -- Step 3: swap `c2` to `2` (fixes `0` and `1`)
  let f2 := fun m => f1 (swapBit9 b1 1 m)
  let coef2 : Fin 512 → Int := fun s => coef1 ⟨swapBit9 b1 1 s.val, swapBit9_lt b1 1 s⟩
  have hm3 := swap_preserves_model c2 2 f2 coef2 hm2.1 hm2.2.1 hm2.2.2.1 hm2.2.2.2.1 hm2.2.2.2.2
  have h0_fix3 : swapFin9 c2 2 0 = 0 := swapFin9_fix hc2_ne0.symm (by decide)
  have h1_fix3 : swapFin9 c2 2 1 = 1 := swapFin9_fix hc2_ne1.symm (by decide)
  have hc3 : swapFin9 c2 2 c2 = 2 := by simp [swapFin9]
  let d3 := swapFin9 c2 2 d2
  have h3_miss1 := pair_missing_after_swap c2 2 0 1 coef2 h2_miss1
  have h3_miss2 := pair_missing_after_swap c2 2 c2 d2 coef2 h2_miss2
  rw [h0_fix3, h1_fix3] at h3_miss1
  rw [hc3] at h3_miss2
  have hd3_ne0 : d3 ≠ 0 := h0_fix3 ▸ swapFin9_inj c2 2 d2 0 hd2_ne0
  have hd3_ne1 : d3 ≠ 1 := h1_fix3 ▸ swapFin9_inj c2 2 d2 1 hd2_ne1
  have hd3_ne2 : d3 ≠ 2 := hc3 ▸ swapFin9_inj c2 2 d2 c2 hcd2.symm
  -- Step 4: swap `d3` to `3` (fixes `0`, `1`, `2`)
  let f3 := fun m => f2 (swapBit9 c2 2 m)
  let coef3 : Fin 512 → Int := fun s => coef2 ⟨swapBit9 c2 2 s.val, swapBit9_lt c2 2 s⟩
  have hm4 := swap_preserves_model d3 3 f3 coef3 hm3.1 hm3.2.1 hm3.2.2.1 hm3.2.2.2.1 hm3.2.2.2.2
  have h0_fix4 : swapFin9 d3 3 0 = 0 := swapFin9_fix hd3_ne0.symm (by decide)
  have h1_fix4 : swapFin9 d3 3 1 = 1 := swapFin9_fix hd3_ne1.symm (by decide)
  have h2_fix4 : swapFin9 d3 3 2 = 2 := swapFin9_fix hd3_ne2.symm (by decide)
  have hd4 : swapFin9 d3 3 d3 = 3 := by simp [swapFin9]
  have h4_miss1 := pair_missing_after_swap d3 3 0 1 coef3 h3_miss1
  have h4_miss2 := pair_missing_after_swap d3 3 2 d3 coef3 h3_miss2
  rw [h0_fix4, h1_fix4] at h4_miss1
  rw [h2_fix4, hd4] at h4_miss2
  let f4 := fun m => f3 (swapBit9 d3 3 m)
  let coef4 : Fin 512 → Int := fun s => coef3 ⟨swapBit9 d3 3 s.val, swapBit9_lt d3 3 s⟩
  apply refute_disjoint_01_23 f4 coef4 hm4.1 hm4.2.1 hm4.2.2.1 hm4.2.2.2.1 hm4.2.2.2.2
  intro s hs hsub
  rcases hsub with h3 | h12
  · have htb := (submask_pair_iff_testBit (0 : Fin 9) 1 (by decide) s.val).mp h3
    exact h4_miss1 s hs htb.1 htb.2
  · have htb := (submask_pair_iff_testBit (2 : Fin 9) 3 (by decide) s.val).mp h12
    exact h4_miss2 s hs htb.1 htb.2

/-- Adjacent-pairs reduction: ANY 3 distinct coordinates `(u, v, w)` with missing pairs
`{u, v}` and `{v, w}` reduce via ≤ 3 swaps to the canonical adjacent case `({0, 1}, {1, 2})`. -/
private theorem refute_any_adjacent
    (f : Nat → Int) (coef : Fin 512 → Int)
    (hbool : ∀ m < 512, f m = 0 ∨ f m = 1)
    (hf0 : f 0 = 0)
    (hfe : ∀ i : Fin 9, f (2 ^ i.val) = 1)
    (hdeg : ∀ s : Fin 512, 4 < popcountN 9 s.val → coef s = 0)
    (heval : ∀ x < 512, f x = finSumInt (fun s : Fin 512 => if isSubmaskN 9 s.val x then coef s else 0))
    (u v w : Fin 9)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hmiss1 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit u.val = true → s.val.testBit v.val = true → coef s = 0)
    (hmiss2 : ∀ s : Fin 512, popcountN 9 s.val = 4 →
        s.val.testBit v.val = true → s.val.testBit w.val = true → coef s = 0) :
    False := by
  -- Step 1: swap `u` to `0`
  have hm1 := swap_preserves_model u 0 f coef hbool hf0 hfe hdeg heval
  have hu1 : swapFin9 u 0 u = 0 := by simp [swapFin9]
  let v1 := swapFin9 u 0 v
  let w1 := swapFin9 u 0 w
  have h1_miss1 := pair_missing_after_swap u 0 u v coef hmiss1
  have h1_miss2 := pair_missing_after_swap u 0 v w coef hmiss2
  rw [hu1] at h1_miss1
  have hv1_ne0 : v1 ≠ 0 := hu1 ▸ swapFin9_inj u 0 v u huv.symm
  have hw1_ne0 : w1 ≠ 0 := hu1 ▸ swapFin9_inj u 0 w u huw.symm
  have hvw1 : v1 ≠ w1 := swapFin9_inj u 0 v w hvw
  -- Step 2: swap `v1` to `1` (fixes `0`)
  let f1 := fun m => f (swapBit9 u 0 m)
  let coef1 : Fin 512 → Int := fun s => coef ⟨swapBit9 u 0 s.val, swapBit9_lt u 0 s⟩
  have hm2 := swap_preserves_model v1 1 f1 coef1 hm1.1 hm1.2.1 hm1.2.2.1 hm1.2.2.2.1 hm1.2.2.2.2
  have h0_fix2 : swapFin9 v1 1 0 = 0 := swapFin9_fix hv1_ne0.symm (by decide)
  have hv2 : swapFin9 v1 1 v1 = 1 := by simp [swapFin9]
  let w2 := swapFin9 v1 1 w1
  have h2_miss1 := pair_missing_after_swap v1 1 0 v1 coef1 h1_miss1
  have h2_miss2 := pair_missing_after_swap v1 1 v1 w1 coef1 h1_miss2
  rw [h0_fix2, hv2] at h2_miss1
  rw [hv2] at h2_miss2
  have hw2_ne0 : w2 ≠ 0 := h0_fix2 ▸ swapFin9_inj v1 1 w1 0 hw1_ne0
  have hw2_ne1 : w2 ≠ 1 := hv2 ▸ swapFin9_inj v1 1 w1 v1 hvw1.symm
  -- Step 3: swap `w2` to `2` (fixes `0` and `1`)
  let f2 := fun m => f1 (swapBit9 v1 1 m)
  let coef2 : Fin 512 → Int := fun s => coef1 ⟨swapBit9 v1 1 s.val, swapBit9_lt v1 1 s⟩
  have hm3 := swap_preserves_model w2 2 f2 coef2 hm2.1 hm2.2.1 hm2.2.2.1 hm2.2.2.2.1 hm2.2.2.2.2
  have h0_fix3 : swapFin9 w2 2 0 = 0 := swapFin9_fix hw2_ne0.symm (by decide)
  have h1_fix3 : swapFin9 w2 2 1 = 1 := swapFin9_fix hw2_ne1.symm (by decide)
  have hw3 : swapFin9 w2 2 w2 = 2 := by simp [swapFin9]
  have h3_miss1 := pair_missing_after_swap w2 2 0 1 coef2 h2_miss1
  have h3_miss2 := pair_missing_after_swap w2 2 1 w2 coef2 h2_miss2
  rw [h0_fix3, h1_fix3] at h3_miss1
  rw [h1_fix3, hw3] at h3_miss2
  let f3 := fun m => f2 (swapBit9 w2 2 m)
  let coef3 : Fin 512 → Int := fun s => coef2 ⟨swapBit9 w2 2 s.val, swapBit9_lt w2 2 s⟩
  apply refute_adjacent_01_12 f3 coef3 hm3.1 hm3.2.1 hm3.2.2.1 hm3.2.2.2.1 hm3.2.2.2.2
  intro s hs hsub
  rcases hsub with h3 | h6
  · have htb := (submask_pair_iff_testBit (0 : Fin 9) 1 (by decide) s.val).mp h3
    exact h3_miss1 s hs htb.1 htb.2
  · have htb := (submask_pair_iff_testBit (1 : Fin 9) 2 (by decide) s.val).mp h6
    exact h3_miss2 s hs htb.1 htb.2

/-- **Main Unsymmetrized Theorem (`#144` Theorem 3, `z_2(f) ≤ 1` on `{0,1}^9`):**
For EVERY Boolean function `f : {0,1}^9 → {0,1}` (with NO symmetry assumption!) satisfying
`f(0) = 0`, `f(e_i) = 1` for all `i ∈ {0..8}`, and multilinear degree `≤ 4`, it is IMPOSSIBLE
for two distinct unordered coordinate pairs `{a, b} ≠ {c, d}` to both be absent from all
degree-4 multilinear monomials of `f`. -/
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
    False := by
  by_cases hac : a = c
  · subst hac
    have hbd : b ≠ d := fun h => hne (Or.inl ⟨rfl, h⟩)
    exact refute_any_adjacent f coef hbool hf0 hfe hdeg heval b a d hab.symm hbd hcd
      (fun s hs hb ha => hmiss1 s hs ha hb) hmiss2
  · by_cases had : a = d
    · subst had
      have hbc : b ≠ c := fun h => hne (Or.inr ⟨rfl, h⟩)
      exact refute_any_adjacent f coef hbool hf0 hfe hdeg heval b a c hab.symm hbc hcd.symm
        (fun s hs hb ha => hmiss1 s hs ha hb) (fun s hs ha hc => hmiss2 s hs hc ha)
    · by_cases hbc : b = c
      · subst hbc
        exact refute_any_adjacent f coef hbool hf0 hfe hdeg heval a b d hab had hcd hmiss1 hmiss2
      · by_cases hbd : b = d
        · subst hbd
          exact refute_any_adjacent f coef hbool hf0 hfe hdeg heval a b c hab hac hcd.symm
            hmiss1 (fun s hs hb hc => hmiss2 s hs hc hb)
        · exact refute_any_disjoint f coef hbool hf0 hfe hdeg heval a b c d
            hab hac had hbc hbd hcd hmiss1 hmiss2

/-! ## Section 6: Sharpness Witness `H_9` (`z_2(H_9) = 1`) & Hostile Tamper Controls -/

/-- Convert a Boolean `BTree` to a `{0,1}` integer `BTree`. -/
def BTree.boolToInt : {n : Nat} → BTree Bool n → BTree Int n
  | 0, .leaf b     => .leaf (if b then 1 else 0)
  | _ + 1, .node l r => .node (BTree.boolToInt l) (BTree.boolToInt r)

/-- Exact integer `BTree` of the sharpness witness `H_9`. -/
def h9IntTree : BTree Int 9 := BTree.boolToInt h9TruthTable

/-- Exact Möbius (multilinear monomial) coefficients of `H_9`. -/
def h9MobiusTree : BTree Int 9 := BTree.mobiusDown h9IntTree

/-- Count leaves satisfying a predicate `p : Nat → Int → Bool` across a `BTree Int n`. -/
def BTree.countLeaves (p : Nat → Int → Bool) : {n : Nat} → Nat → BTree Int n → Nat
  | 0, base, .leaf v => if p base v then 1 else 0
  | n + 1, base, .node l r =>
      BTree.countLeaves p base l + BTree.countLeaves p (base + 2 ^ n) r

/-- Single-pass bitmask of all unordered pairs `(i, j)` (`0 ≤ i < j < 9`) covered by some
nonzero degree-4 monomial in `c` (each pair encoded as bit `9 * i + j` in a `Nat`). -/
def deg4CoveredPairsMask : {n : Nat} → Nat → Nat → BTree Int n → Nat
  | 0, wt, base, .leaf v =>
      if (wt == 4) && (v != 0) then
        let rec addI : Nat → Nat → Nat
          | 0, acc => acc
          | i + 1, acc =>
              if base.testBit i then
                let rec addJ : Nat → Nat → Nat
                  | 0, acc2 => acc2
                  | j + 1, acc2 =>
                      let acc3 := if i < j && base.testBit j then acc2 ||| (1 <<< (9 * i + j)) else acc2
                      addJ j acc3
                addI i (addJ 9 acc)
              else addI i acc
        addI 9 0
      else 0
  | n + 1, wt, base, .node l r =>
      deg4CoveredPairsMask wt base l ||| deg4CoveredPairsMask (wt + 1) (base + 2 ^ n) r

/-- Bitmask of all `36` unordered pairs `(i, j)` with `0 ≤ i < j < 9` EXCEPT `(0, 1)`. -/
def allPairsExcept01 : Nat :=
  let rec goI : Nat → Nat → Nat
    | 0, acc => acc
    | i + 1, acc =>
        let rec goJ : Nat → Nat → Nat
          | 0, acc2 => acc2
          | j + 1, acc2 =>
              let acc3 := if i < j && !(i == 0 && j == 1) then acc2 ||| (1 <<< (9 * i + j)) else acc2
              goJ j acc3
        goI i (goJ 9 acc)
  goI 9 0

/-- Convert a Boolean `BTree` to a `{+1, -1}` sign `BTree` (`false ↦ +1, true ↦ -1`). -/
def BTree.boolToSign : {n : Nat} → BTree Bool n → BTree Int n
  | 0, .leaf b     => .leaf (if b then -1 else 1)
  | _ + 1, .node l r => .node (BTree.boolToSign l) (BTree.boolToSign r)

/-- Fast linear-pass Walsh-Hadamard transform on `BTree Int n` (`O(n 2^n)` kernel steps). -/
def BTree.whtInt : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf v => .leaf v
  | _ + 1, .node l r =>
      .node (BTree.whtInt (BTree.add l r)) (BTree.whtInt (BTree.sub l r))

/-- Fast Walsh-Hadamard transform of `(-1)^f` on `BTree Bool n`. -/
def BTree.whtSign {n : Nat} (t : BTree Bool n) : BTree Int n :=
  BTree.whtInt (BTree.boolToSign t)

/-- Single-pass summary of `H_9`'s Möbius tree:
`(highDegCount, totalNnz, deg4Count, deg4CoveredPairsMask)`. -/
structure MobiusStats where
  hiDeg : Nat
  nnz : Nat
  deg4 : Nat
  pairs : Nat
  deriving DecidableEq

def MobiusStats.merge (a b : MobiusStats) : MobiusStats :=
  ⟨a.hiDeg + b.hiDeg, a.nnz + b.nnz, a.deg4 + b.deg4, a.pairs ||| b.pairs⟩

def collectMobiusStats : {n : Nat} → Nat → Nat → BTree Int n → MobiusStats
  | 0, wt, base, .leaf v =>
      if v == 0 then ⟨0, 0, 0, 0⟩
      else if 5 ≤ wt then ⟨1, 1, 0, 0⟩
      else if wt == 4 then
        let rec addI : Nat → Nat → Nat
          | 0, acc => acc
          | i + 1, acc =>
              if base.testBit i then
                let rec addJ : Nat → Nat → Nat
                  | 0, acc2 => acc2
                  | j + 1, acc2 =>
                      let acc3 := if i < j && base.testBit j then acc2 ||| (1 <<< (9 * i + j)) else acc2
                      addJ j acc3
                addI i (addJ 9 acc)
              else addI i acc
        ⟨0, 1, 1, addI 9 0⟩
      else ⟨0, 1, 0, 0⟩
  | n + 1, wt, base, .node l r =>
      MobiusStats.merge (collectMobiusStats wt base l)
        (collectMobiusStats (wt + 1) (base + 2 ^ n) r)

/-- Single-pass summary of Walsh-Hadamard `|W|` spectrum `(cnt0, cnt64, cnt128)`. -/
def collectWhtStats : {n : Nat} → BTree Int n → Nat × Nat × Nat
  | 0, .leaf v =>
      if v == 0 then (1, 0, 0)
      else if (v == 64) || (v == -64) then (0, 1, 0)
      else if (v == 128) || (v == -128) then (0, 0, 1)
      else (0, 0, 0)
  | _ + 1, .node l r =>
      let (a0, a64, a128) := collectWhtStats l
      let (b0, b64, b128) := collectWhtStats r
      (a0 + b0, a64 + b64, a128 + b128)

/-- Boolean structural equality on `BTree Int n`. -/
def BTree.beqInt : {n : Nat} → BTree Int n → BTree Int n → Bool
  | 0, .leaf a, .leaf b => a == b
  | _ + 1, .node l1 r1, .node l2 r2 => BTree.beqInt l1 l2 && BTree.beqInt r1 r2

theorem BTree.eq_of_beqInt : ∀ {n : Nat} {a b : BTree Int n},
    BTree.beqInt a b = true → a = b
  | 0, .leaf a, .leaf b, h => by
    simp only [BTree.beqInt, beq_iff_eq] at h; rw [h]
  | _ + 1, .node l1 r1, .node l2 r2, h => by
    simp only [BTree.beqInt, Bool.and_eq_true] at h
    rw [BTree.eq_of_beqInt h.1, BTree.eq_of_beqInt h.2]

/-- Apply a function `f` to every depth-`k` subtree at depth `m` below the root (`k + m`). -/
def BTree.mapSubtrees {α β : Type} (k : Nat) (f : BTree α k → BTree β k) :
    (m : Nat) → BTree α (k + m) → BTree β (k + m)
  | 0, t => f t
  | m + 1, .node l r => .node (BTree.mapSubtrees k f m l) (BTree.mapSubtrees k f m r)

/-- Apply only the top `m` levels of `mobiusDown` (leaving bottom `k` levels untouched). -/
def BTree.mobiusDownTop (k : Nat) : (m : Nat) → BTree Int (k + m) → BTree Int (k + m)
  | 0, t => t
  | m + 1, .node x0 x1 =>
      .node (BTree.mobiusDownTop k m x0) (BTree.mobiusDownTop k m (BTree.sub x1 x0))

/-- Apply only the top `m` levels of `whtInt` (leaving bottom `k` levels untouched). -/
def BTree.whtIntTop (k : Nat) : (m : Nat) → BTree Int (k + m) → BTree Int (k + m)
  | 0, t => t
  | m + 1, .node l r =>
      .node (BTree.whtIntTop k m (BTree.add l r)) (BTree.whtIntTop k m (BTree.sub l r))

private theorem BTree.mobiusDown_sub : ∀ {n : Nat} (a b : BTree Int n),
    BTree.mobiusDown (BTree.sub a b) = BTree.sub (BTree.mobiusDown a) (BTree.mobiusDown b)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.sub, BTree.mobiusDown, BTree.sub_sub_distrib,
               BTree.mobiusDown_sub a0 b0, BTree.mobiusDown_sub (BTree.sub a1 a0) (BTree.sub b1 b0)]

private theorem BTree.mapSubtrees_sub (k : Nat) {f : BTree Int k → BTree Int k}
    (hf : ∀ a b, f (BTree.sub a b) = BTree.sub (f a) (f b)) :
    ∀ (m : Nat) (a b : BTree Int (k + m)),
      BTree.mapSubtrees k f m (BTree.sub a b) =
        BTree.sub (BTree.mapSubtrees k f m a) (BTree.mapSubtrees k f m b)
  | 0, a, b => hf a b
  | m + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.sub, BTree.mapSubtrees, BTree.mapSubtrees_sub k hf m a0 b0,
               BTree.mapSubtrees_sub k hf m a1 b1]

private theorem BTree.mapSubtrees_add (k : Nat) {f : BTree Int k → BTree Int k}
    (hf : ∀ a b, f (BTree.add a b) = BTree.add (f a) (f b)) :
    ∀ (m : Nat) (a b : BTree Int (k + m)),
      BTree.mapSubtrees k f m (BTree.add a b) =
        BTree.add (BTree.mapSubtrees k f m a) (BTree.mapSubtrees k f m b)
  | 0, a, b => hf a b
  | m + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.add, BTree.mapSubtrees, BTree.mapSubtrees_add k hf m a0 b0,
               BTree.mapSubtrees_add k hf m a1 b1]

theorem BTree.mobiusDown_split (k : Nat) :
    ∀ (m : Nat) (t : BTree Int (k + m)),
      BTree.mobiusDown t = BTree.mobiusDownTop k m (BTree.mapSubtrees k BTree.mobiusDown m t)
  | 0, _ => rfl
  | m + 1, .node x0 x1 => by
    simp only [BTree.mobiusDown, BTree.mapSubtrees, BTree.mobiusDownTop,
               BTree.mobiusDown_split k m x0, BTree.mobiusDown_split k m (BTree.sub x1 x0),
               BTree.mapSubtrees_sub k BTree.mobiusDown_sub]

private theorem BTree.add_add_distrib : ∀ {n : Nat} (a b c d : BTree Int n),
    BTree.add (BTree.add a b) (BTree.add c d) = BTree.add (BTree.add a c) (BTree.add b d)
  | 0, .leaf a, .leaf b, .leaf c, .leaf d => by simp only [BTree.add]; congr 1; omega
  | _ + 1, .node a0 a1, .node b0 b1, .node c0 c1, .node d0 d1 => by
    simp only [BTree.add, BTree.add_add_distrib a0 b0 c0 d0, BTree.add_add_distrib a1 b1 c1 d1]

private theorem BTree.add_sub_distrib : ∀ {n : Nat} (a b c d : BTree Int n),
    BTree.sub (BTree.add a b) (BTree.add c d) = BTree.add (BTree.sub a c) (BTree.sub b d)
  | 0, .leaf a, .leaf b, .leaf c, .leaf d => by simp only [BTree.add, BTree.sub]; congr 1; omega
  | _ + 1, .node a0 a1, .node b0 b1, .node c0 c1, .node d0 d1 => by
    simp only [BTree.add, BTree.sub, BTree.add_sub_distrib a0 b0 c0 d0, BTree.add_sub_distrib a1 b1 c1 d1]

private theorem BTree.sub_add_distrib : ∀ {n : Nat} (a b c d : BTree Int n),
    BTree.add (BTree.sub a b) (BTree.sub c d) = BTree.sub (BTree.add a c) (BTree.add b d)
  | 0, .leaf a, .leaf b, .leaf c, .leaf d => by simp only [BTree.add, BTree.sub]; congr 1; omega
  | _ + 1, .node a0 a1, .node b0 b1, .node c0 c1, .node d0 d1 => by
    simp only [BTree.add, BTree.sub, BTree.sub_add_distrib a0 b0 c0 d0, BTree.sub_add_distrib a1 b1 c1 d1]

private theorem BTree.whtInt_add : ∀ {n : Nat} (a b : BTree Int n),
    BTree.whtInt (BTree.add a b) = BTree.add (BTree.whtInt a) (BTree.whtInt b)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.add, BTree.whtInt, BTree.add_add_distrib, BTree.add_sub_distrib,
               BTree.whtInt_add (BTree.add a0 a1) (BTree.add b0 b1),
               BTree.whtInt_add (BTree.sub a0 a1) (BTree.sub b0 b1)]

private theorem BTree.whtInt_sub : ∀ {n : Nat} (a b : BTree Int n),
    BTree.whtInt (BTree.sub a b) = BTree.sub (BTree.whtInt a) (BTree.whtInt b)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.sub, BTree.whtInt, BTree.sub_add_distrib, BTree.sub_sub_distrib,
               BTree.whtInt_sub (BTree.add a0 a1) (BTree.add b0 b1),
               BTree.whtInt_sub (BTree.sub a0 a1) (BTree.sub b0 b1)]

theorem BTree.whtInt_split (k : Nat) :
    ∀ (m : Nat) (t : BTree Int (k + m)),
      BTree.whtInt t = BTree.whtIntTop k m (BTree.mapSubtrees k BTree.whtInt m t)
  | 0, _ => rfl
  | m + 1, .node l r => by
    simp only [BTree.whtInt, BTree.mapSubtrees, BTree.whtIntTop,
               BTree.whtInt_split k m (BTree.add l r), BTree.whtInt_split k m (BTree.sub l r),
               BTree.mapSubtrees_add k BTree.whtInt_add, BTree.mapSubtrees_sub k BTree.whtInt_sub]

private theorem h9_basic_ok :
    h9IntTree.get 0 = 0 ∧
    (∀ i : Fin 9, h9IntTree.get (2 ^ i.val) = 1) ∧
    BTree.countLeaves (fun _ v => v == 1) 0 h9IntTree = 224 := by
  decide

private theorem h9_mob_stage1 :
    BTree.mapSubtrees 5 BTree.mobiusDown 4 h9IntTree = h9MobiusMidLit :=
  BTree.eq_of_beqInt (by decide)

private theorem h9_mob_stage2 :
    BTree.mobiusDownTop 5 4 h9MobiusMidLit = h9MobiusFullLit :=
  BTree.eq_of_beqInt (by decide)

private theorem h9_mob_eq : h9MobiusTree = h9MobiusFullLit := by
  unfold h9MobiusTree
  rw [BTree.mobiusDown_split 5 4 h9IntTree, h9_mob_stage1, h9_mob_stage2]

private theorem h9_mobius_stats_lit :
    collectMobiusStats 0 0 h9MobiusFullLit = ⟨0, 126, 29, allPairsExcept01⟩ := by
  decide

private theorem h9_mobius_stats_ok :
    collectMobiusStats 0 0 h9MobiusTree = ⟨0, 126, 29, allPairsExcept01⟩ := by
  rw [h9_mob_eq]; exact h9_mobius_stats_lit

/-- **Sharpness Theorem Part 1 (`H_9` truth table, degree 4, counts, and unique missing pair `{0,1}`):** -/
theorem h9_sharpness_certified :
    h9IntTree.get 0 = 0 ∧
    (∀ i : Fin 9, h9IntTree.get (2 ^ i.val) = 1) ∧
    BTree.countLeaves (fun _ v => v == 1) 0 h9IntTree = 224 ∧
    collectMobiusStats 0 0 h9MobiusTree = ⟨0, 126, 29, allPairsExcept01⟩ :=
  ⟨h9_basic_ok.1, h9_basic_ok.2.1, h9_basic_ok.2.2, h9_mobius_stats_ok⟩

private theorem h9_wht_stage1 :
    BTree.mapSubtrees 5 BTree.whtInt 4 (BTree.boolToSign h9TruthTable) = h9WhtMidLit :=
  BTree.eq_of_beqInt (by decide)

private theorem h9_wht_stage2 :
    BTree.whtIntTop 5 4 h9WhtMidLit = h9WhtFullLit :=
  BTree.eq_of_beqInt (by decide)

private theorem h9_wht_eq : BTree.whtSign h9TruthTable = h9WhtFullLit := by
  unfold BTree.whtSign
  rw [BTree.whtInt_split 5 4, h9_wht_stage1, h9_wht_stage2]

private theorem h9_wht_stats_lit :
    collectWhtStats h9WhtFullLit = (460, 48, 4) := by
  decide

/-- **Sharpness Theorem Part 2 (`H_9` exact Walsh-Hadamard `|W|` spectrum `{(0,460),(64,48),(128,4)}`):** -/
theorem h9_walsh_spectrum_certified :
    collectWhtStats (BTree.whtSign h9TruthTable) = (460, 48, 4) := by
  rw [h9_wht_eq]; exact h9_wht_stats_lit

/-- Filter a `BTree Int n` keeping only leaves in the feasible single-pair `{0,1}` system
(`|S| ≥ 5`, or `|S| = 4` with `{0,1} ⊆ S`, tracked top-down in `O(2^n)` steps). -/
def BTree.filterSinglePair01 : {n : Nat} → Nat → Nat → BTree Int n → BTree Int n
  | 0, wt, base, .leaf v =>
      if (5 ≤ wt) || ((wt == 4) && (base % 4 == 3)) then .leaf v else .leaf 0
  | n + 1, wt, base, .node l r =>
      .node (BTree.filterSinglePair01 wt base l)
            (BTree.filterSinglePair01 (wt + 1) (base + 2 ^ n) r)

/-- Negate every leaf of a `BTree Int n`. -/
def BTree.neg : {n : Nat} → BTree Int n → BTree Int n
  | 0, .leaf v => .leaf (-v)
  | _ + 1, .node l r => .node (BTree.neg l) (BTree.neg r)

private theorem control_tamper_neg_dual :
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp (BTree.neg dualY_disjoint)) := by
  decide

private theorem control_tamper_1pair_eq :
    BTree.filterSinglePair01 0 0 dualY_disjoint = dualY_disjoint_1pair_Lit :=
  BTree.eq_of_beqInt (by decide)

private theorem control_tamper_1pair_ub :
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp dualY_disjoint_1pair_Lit) := by
  decide

private theorem control_tamper_1pair_feasible :
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp (BTree.filterSinglePair01 0 0 dualY_disjoint)) := by
  rw [control_tamper_1pair_eq]; exact control_tamper_1pair_ub

private theorem control_tamper_wrong_support :
    BTree.checkSupport (isForbiddenMask9 3 6) 0 dualY_disjoint = false := by
  decide

/-- **Hostile Tamper Controls (`Deg4Z2`):**
1. Negating `dualY_disjoint` yields `ubTree ≥ 0` (REJECTED!).
2. Restricting `dualY_disjoint` to the feasible single-pair `{0, 1}` system (which admits `H_9`)
   yields `ubTree ≥ 0` (REJECTED!).
3. Checking `dualY_disjoint` against the wrong pair support `({0,1}, {1,2})` fails `checkSupport = false`! -/
theorem control_deg4_z2_tamper_rejected :
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp (BTree.neg dualY_disjoint)) ∧
    0 ≤ BTree.ubTree 0 (BTree.mobiusUp (BTree.filterSinglePair01 0 0 dualY_disjoint)) ∧
    BTree.checkSupport (isForbiddenMask9 3 6) 0 dualY_disjoint = false :=
  ⟨control_tamper_neg_dual, control_tamper_1pair_feasible, control_tamper_wrong_support⟩



/-! ## Pure Existential Sharpness Wrapper (`h9_sharpness_exists`) -/

private theorem BTree.add_sub_cancel_r : ∀ {n : Nat} (a b : BTree Int n),
    BTree.add (BTree.sub a b) b = a
  | 0, .leaf a, .leaf b => by simp only [BTree.add, BTree.sub]; congr 1; omega
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.add, BTree.sub, BTree.add_sub_cancel_r a0 b0, BTree.add_sub_cancel_r a1 b1]

private theorem BTree.add_sub_cancel_l : ∀ {n : Nat} (a b : BTree Int n),
    BTree.add b (BTree.sub a b) = a
  | 0, .leaf a, .leaf b => by simp only [BTree.add, BTree.sub]; congr 1; omega
  | _ + 1, .node a0 a1, .node b0 b1 => by
    simp only [BTree.add, BTree.sub, BTree.add_sub_cancel_l a0 b0, BTree.add_sub_cancel_l a1 b1]

private theorem BTree.zetaDown_mobiusDown : ∀ {n : Nat} (x : BTree Int n),
    BTree.zetaDown (BTree.mobiusDown x) = x
  | 0, .leaf _ => rfl
  | _ + 1, .node x0 x1 => by
    simp only [BTree.mobiusDown, BTree.zetaDown,
               BTree.zetaDown_mobiusDown x0, BTree.zetaDown_mobiusDown (BTree.sub x1 x0),
               BTree.add_sub_cancel_l]

private theorem BTree.boolToInt_is01 : ∀ {n : Nat} (t : BTree Bool n) (m : Nat),
    (BTree.boolToInt t).get m = 0 ∨ (BTree.boolToInt t).get m = 1
  | 0, .leaf false, _ => Or.inl rfl
  | 0, .leaf true, _ => Or.inr rfl
  | n + 1, .node l r, m => by
    simp only [BTree.boolToInt, BTree.get]
    split
    · exact BTree.boolToInt_is01 l m
    · exact BTree.boolToInt_is01 r (m - 2 ^ n)

private def BTree.allLeaves (p : Nat → Int → Bool) : {n : Nat} → Nat → BTree Int n → Bool
  | 0, base, .leaf v => p base v
  | n + 1, base, .node l r =>
      BTree.allLeaves p base l && BTree.allLeaves p (base + 2 ^ n) r

private theorem BTree.allLeaves_get (p : Nat → Int → Bool) :
    ∀ {n : Nat} (base : Nat) (t : BTree Int n),
      BTree.allLeaves p base t = true → ∀ m < 2 ^ n, p (base + m) (t.get m) = true
  | 0, base, .leaf v, h, m, hm => by
    have hm0 : m = 0 := by omega
    subst hm0; simpa [BTree.allLeaves, BTree.get] using h
  | n + 1, base, .node l r, h, m, hm => by
    simp only [BTree.allLeaves, Bool.and_eq_true] at h
    simp only [BTree.get]
    by_cases hlt : m < 2 ^ n
    · rw [ite_eq_left hlt]; exact BTree.allLeaves_get p base l h.1 m hlt
    · rw [ite_eq_right hlt]
      have hr : m - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hm; omega
      have hres := BTree.allLeaves_get p (base + 2 ^ n) r h.2 (m - 2 ^ n) hr
      rwa [show base + 2 ^ n + (m - 2 ^ n) = base + m by omega] at hres

private def BTree.anyLeaves (p : Nat → Int → Bool) : {n : Nat} → Nat → BTree Int n → Bool
  | 0, base, .leaf v => p base v
  | n + 1, base, .node l r =>
      BTree.anyLeaves p base l || BTree.anyLeaves p (base + 2 ^ n) r

private theorem BTree.anyLeaves_exists (p : Nat → Int → Bool) :
    ∀ {n : Nat} (base : Nat) (t : BTree Int n),
      BTree.anyLeaves p base t = true → ∃ m < 2 ^ n, p (base + m) (t.get m) = true
  | 0, base, .leaf v, h => ⟨0, by decide, by simpa [BTree.anyLeaves, BTree.get] using h⟩
  | n + 1, base, .node l r, h => by
    simp only [BTree.anyLeaves, Bool.or_eq_true] at h
    rcases h with hl | hr
    · obtain ⟨m, hm, hp⟩ := BTree.anyLeaves_exists p base l hl
      refine ⟨m, by rw [Nat.pow_succ]; omega, ?_⟩
      simpa [BTree.get, hm] using hp
    · obtain ⟨m, hm, hp⟩ := BTree.anyLeaves_exists p (base + 2 ^ n) r hr
      refine ⟨m + 2 ^ n, by rw [Nat.pow_succ]; omega, ?_⟩
      have hnot : ¬ (m + 2 ^ n < 2 ^ n) := by omega
      simp only [BTree.get, hnot, ↓reduceIte, Nat.add_sub_cancel]
      rwa [show base + (m + 2 ^ n) = base + 2 ^ n + m by omega]

private def h9DegLe4Bool (t : BTree Int 9) : Bool :=
  BTree.allLeaves (fun s v => if 4 < popcountN 9 s then v == 0 else true) 0 t

private def h9Miss01Bool (t : BTree Int 9) : Bool :=
  BTree.allLeaves (fun s v => if popcountN 9 s == 4 && s.testBit 0 && s.testBit 1 then v == 0 else true) 0 t

private def h9OtherPairsHitBool (t : BTree Int 9) : Bool :=
  (List.range 9).all fun c =>
    (List.range 9).all fun d =>
      if c == d || (c == 0 && d == 1) || (c == 1 && d == 0) then true
      else BTree.anyLeaves (fun s v =>
        popcountN 9 s == 4 && s.testBit c && s.testBit d && (v != 0)) 0 t

private theorem h9_deg_le4_lit : h9DegLe4Bool h9MobiusFullLit = true := by decide
private theorem h9_miss01_lit : h9Miss01Bool h9MobiusFullLit = true := by decide
private theorem h9_other_hit_lit : h9OtherPairsHitBool h9MobiusFullLit = true := by decide

/-- **Sharpness Theorem (Certificate-Free Existential Form for `z_2 = 1` on `{0,1}^9`):**
There exists a Boolean function `f : {0,1}^9 → {0,1}` with `f(0) = 0`, `f(e_i) = 1` for all
`i ∈ {0..8}` (sensitivity 9), and multilinear degree `≤ 4` (witnessed by `H_9`) whose degree-4
multilinear monomials miss the pair `{0, 1}` while containing EVERY other distinct unordered
pair `{c, d} ≠ {0, 1}`. Combined with `deg4_m9_z2_le_one_poly`, `z_2 = 1` is exact. -/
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
            s.val.testBit c.val = true ∧ s.val.testBit d.val = true ∧ coef s ≠ 0) := by
  refine ⟨fun m => h9IntTree.get m, fun s => h9MobiusTree.get s.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m _; exact BTree.boolToInt_is01 h9TruthTable m
  · exact h9_basic_ok.1
  · exact h9_basic_ok.2.1
  · intro s hs
    rw [h9_mob_eq]
    have hall := BTree.allLeaves_get _ 0 h9MobiusFullLit h9_deg_le4_lit s.val s.isLt
    simp only [Nat.zero_add, hs, ↓reduceIte, beq_iff_eq] at hall
    exact hall
  · intro x hx
    have hinv := BTree.zetaDown_mobiusDown h9IntTree
    have hget := BTree.zetaDown_get h9MobiusTree x hx
    rw [show BTree.zetaDown h9MobiusTree = h9IntTree from hinv] at hget
    exact hget
  · intro s hs h0 h1
    rw [h9_mob_eq]
    have hall := BTree.allLeaves_get _ 0 h9MobiusFullLit h9_miss01_lit s.val s.isLt
    simp only [Nat.zero_add, hs, h0, h1, Bool.and_self, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hall
    exact hall
  · intro c d hcd hne
    have h1 := List.all_eq_true.mp h9_other_hit_lit c.val (List.mem_range.mpr c.isLt)
    have h2 := List.all_eq_true.mp h1 d.val (List.mem_range.mpr d.isLt)
    have hcond : (c.val == d.val || (c.val == 0 && d.val == 1) || (c.val == 1 && d.val == 0)) = false := by
      cases hcd_b : (c.val == d.val)
      · cases h01 : (c.val == 0 && d.val == 1)
        · cases h10 : (c.val == 1 && d.val == 0)
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq] at h10
            exact False.elim (hne (Or.inr ⟨h10.2.symm, h10.1.symm⟩))
        · simp only [Bool.and_eq_true, beq_iff_eq] at h01
          exact False.elim (hne (Or.inl ⟨h01.1.symm, h01.2.symm⟩))
      · simp only [beq_iff_eq] at hcd_b
        exact False.elim (hcd (Fin.ext hcd_b))
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h2
    obtain ⟨s, hs_lt, hs_ok⟩ := BTree.anyLeaves_exists _ 0 h9MobiusFullLit h2
    simp only [Nat.zero_add, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hs_ok
    refine ⟨⟨s, hs_lt⟩, hs_ok.1.1.1, hs_ok.1.1.2, hs_ok.1.2, ?_⟩
    rw [h9_mob_eq]
    exact hs_ok.2


-- ===== C19Elimination =====
/-!
# C_19 Degree-6 Sensitivity-19 Algebraic & Krawtchouk Profile Elimination (`C_37a`)

Standalone zero-Mathlib Lean 4.35.0 formalization of the algebraic foundation
for eliminating all `C_19`-invariant (and hence `D_19`-invariant) degree-<=6
Boolean functions `f : {0,1}^19 -> {0,1}` with `f(0) = 0` and `f(e_i) = 1`,
completing all 8/8 transitive permutation groups at `(n, d) = (19, 6)`.

Zero `sorry`, zero `native_decide`, zero non-standard axioms.
-/


/-- Exact integer binomial coefficient C(n, k) (pure structural recursion). -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Exact integer Krawtchouk polynomial K_w(t; 19) = sum_{j=0}^t (-1)^j C(t, j) C(19 - t, w - j). -/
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

/-- 1. Weight-19 divisibility: since gcd(64, 19) = 1 and f(1_19) in {0, 1},
    19 | 64 * f(1_19) forces f(1_19) = 0 unconditionally. -/
theorem c19_f_all_ones_zero (f1 : Int)
    (h01 : f1 = 0 ∨ f1 = 1)
    (hdvd : ∃ q : Int, 64 * f1 = 19 * q) : f1 = 0 := by
  rcases h01 with rfl | rfl
  · rfl
  · rcases hdvd with ⟨q, hq⟩
    omega

/-- 2. Parseval positivity: for k >= 1 with 19*k^2 <= 64*k,
    necessarily k in {1, 2, 3} and the Parseval L2 budget 64*k - 19*k^2 <= 52. -/
theorem c19_k_in_123 (k : Int)
    (hk_pos : 1 ≤ k)
    (hparseval : 19 * k * k ≤ 64 * k) :
    (k = 1 ∨ k = 2 ∨ k = 3) ∧ (64 * k - 19 * k * k ≤ 52) := by
  have hk_le3 : k ≤ 3 := by
    by_cases h : k ≤ 3
    · exact h
    · have hsub : 0 ≤ (k - 4) * k := Int.mul_nonneg (by omega) (by omega)
      have hexp : 19 * k * k - 19 * 4 * k = 19 * ((k - 4) * k) := by grind
      omega
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  refine ⟨hcases, ?_⟩
  rcases hcases with rfl | rfl | rfl <;> omega

/-- 3. Parseval excess a*(a - eps) is nonnegative and even for all integers a and eps in {-1, +1}. -/
theorem c19_parseval_excess_nonneg_even (a eps : Int)
    (heps : eps = -1 ∨ eps = 1) :
    0 ≤ a * (a - eps) ∧ (a * (a - eps)) % 2 = 0 := by
  rcases heps with rfl | rfl
  · constructor
    · by_cases h : a ≥ 0
      · exact Int.mul_nonneg (by omega) (by omega)
      · have hneg : a * (a - -1) = (-a) * (-(a - -1)) := by grind
        rw [hneg]
        exact Int.mul_nonneg (by omega) (by omega)
    · have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have : a = 2 * (a / 2) := by omega
        have : a * (a - -1) = 2 * ((a / 2) * (a + 1)) := by grind
        omega
      · have : a = 2 * (a / 2) + 1 := by omega
        have : a * (a - -1) = 2 * (a * (a / 2 + 1)) := by grind
        omega
  · constructor
    · by_cases h : a ≥ 1
      · exact Int.mul_nonneg (by omega) (by omega)
      · have hneg : a * (a - 1) = (-a) * (1 - a) := by grind
        rw [hneg]
        exact Int.mul_nonneg (by omega) (by omega)
    · have hmod : a % 2 = 0 ∨ a % 2 = 1 := by omega
      rcases hmod with h0 | h1
      · have : a = 2 * (a / 2) := by omega
        have : a * (a - 1) = 2 * ((a / 2) * (a - 1)) := by grind
        omega
      · have : a = 2 * (a / 2) + 1 := by omega
        have : a * (a - 1) = 2 * (a * (a / 2)) := by grind
        omega

/-- 4. Weight-6 excess lower bounds for e(a) = a*(a + 1). -/
theorem c19_w6_excess_bounds (a : Int) :
    (a ≥ 1 → a * (a + 1) ≥ 2) ∧
    (a ≥ 2 → a * (a + 1) ≥ 6) ∧
    (a ≥ 3 → a * (a + 1) ≥ 12) ∧
    (a ≤ -2 → a * (a + 1) ≥ 2) ∧
    (a ≤ -3 → a * (a + 1) ≥ 6) ∧
    (a ≤ -4 → a * (a + 1) ≥ 12) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; have : 0 ≤ (a - 1) * (a + 2) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (a - 2) * (a + 3) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (a - 3) * (a + 4) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (-2 - a) * (-a + 1) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (-3 - a) * (-a + 2) := Int.mul_nonneg (by omega) (by omega); grind
  · intro h; have : 0 ≤ (-4 - a) * (-a + 3) := Int.mul_nonneg (by omega) (by omega); grind

/-- Precomputed exact layer row `(C(19,w), C(19,w)/19, K_w(1),...,K_w(6))` for w = 1..18,
    verified equal to `chooseNat`/`kraw19` below. -/
def krawRow (w : Nat) : Int × Int × Int × Int × Int × Int × Int × Int :=
  (Int.ofNat (chooseNat 19 w),
   Int.ofNat (chooseNat 19 w / 19),
   kraw19 w 1, kraw19 w 2, kraw19 w 3, kraw19 w 4, kraw19 w 5, kraw19 w 6)

def krawTable19 : List (Int × Int × Int × Int × Int × Int × Int × Int) :=
  [krawRow 1, krawRow 2, krawRow 3, krawRow 4, krawRow 5, krawRow 6,
   krawRow 7, krawRow 8, krawRow 9, krawRow 10, krawRow 11, krawRow 12,
   krawRow 13, krawRow 14, krawRow 15, krawRow 16, krawRow 17, krawRow 18]

/-- Exact literal Krawtchouk table for w = 1..18 (verified equal to `krawTable19` by kernel `decide` below). -/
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

theorem c19_krawtchouk_table_exact : krawTable19Lit = krawTable19 := rfl

/-- Check whether a candidate tuple (k, s18, A6, A5) satisfies all Krawtchouk
    layer integrality, capacity, and Parseval excess constraints (pure structural recursion). -/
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

/-- Fast even-first box scan across the ENTIRE unconditional Parseval box
    k in {1,2,3}, s18 in {0,1}, A6 in [-52, 52], A5 in [-52, 52].
    First checks excess >= 0 and w=2 even-layer mod-32 divisibility (necessary for s_2 + s_17 in Z),
    pruning 630 -> 21 even triples before scanning A5. -/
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

/-- 5. Constructive kernel-checked profile classification: ONLY Profile 2 and Profile 3 survive! -/
theorem c19_krawtchouk_only_two_profiles :
    checkAllC19ProfilesInBox = true := by
  decide

/-- 6. Complete weight-6 signed support partition theorem for excess = 6 and A_6 in {-17, -18}.
    Here p1 = #{a_O = 1}, p2 = #{a_O = 2}, n1 = #{a_O = -1}, m2 = #{a_O = -2}, m3 = #{a_O = -3},
    and rem_exc = remaining Parseval excess on weights {2, 4} (nonnegative). -/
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
    (P = 3 → p1 = 3 ∧ p2 = 0 ∧ m2 = 0 ∧ m3 = 0 ∧ rem_exc = 0 ∧ 20 ≤ N ∧ N ≤ 21) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · omega
  · intro hP; rcases h_A6 with h17 | h18 <;> omega
  · intro ⟨hP, hN⟩; rcases h_A6 with h17 | h18 <;> omega
  · intro hP; rcases h_A6 with h17 | h18 <;> omega
  · intro hP; rcases h_A6 with h17 | h18 <;> omega

/-- 7. Zero-slack weight-4 mod-4 no-singleton theorem (used for |P| = 3).
    If a_T in {0, 1} and a_T + s == 0 (mod 4), then s mod 4 is 0 or 3, NEVER 1 or 2. -/
theorem c19_w4_zero_slack_mod4 (aT s : Int)
    (haT : aT = 0 ∨ aT = 1)
    (hmod : (aT + s) % 4 = 0) :
    s % 4 = 0 ∨ s % 4 = 3 := by
  rcases haT with rfl | rfl <;> omega

/-- 8. Odd-Walsh N_5 = 0 elimination helper:
    If all w5 values are even, sum to 0, and have L2 <= 6, no nonzero entry can exist
    (two nonzero even integers have sum of squares >= 4 + 4 = 8 > 6);
    and any w3 integer divisible by 4 with square <= 6 must be 0. -/
theorem c19_odd_vanishing_even_and_mod4 (a b c : Int)
    (ha_even : a % 2 = 0) (hb_even : b % 2 = 0)
    (hc_mod4 : c % 4 = 0) (hc_sq : c * c ≤ 6) :
    (a * a + b * b ≤ 6 → a = 0 ∨ b = 0) ∧ c = 0 := by
  have sq_ge_4 : ∀ x : Int, x % 2 = 0 → x ≠ 0 → x * x ≥ 4 := by
    intro x he hne
    have h2 : x ≥ 2 ∨ x ≤ -2 := by omega
    rcases h2 with hp | hn
    · have : 0 ≤ (x - 2) * (x + 2) := Int.mul_nonneg (by omega) (by omega); grind
    · have : 0 ≤ (-2 - x) * (-x + 2) := Int.mul_nonneg (by omega) (by omega); grind
  constructor
  · intro hle
    by_cases ha : a = 0
    · exact Or.inl ha
    · by_cases hb : b = 0
      · exact Or.inr hb
      · have h1 := sq_ge_4 a ha_even ha
        have h2 := sq_ge_4 b hb_even hb
        omega
  · by_cases hc : c = 0
    · exact hc
    · have h4 : c ≥ 4 ∨ c ≤ -4 := by omega
      rcases h4 with hp | hn
      · have : 0 ≤ (c - 4) * (c + 4) := Int.mul_nonneg (by omega) (by omega); grind
      · have : 0 ≤ (-4 - c) * (-c + 4) := Int.mul_nonneg (by omega) (by omega); grind

/-- 9. Tightness / negative control: if excess budget were tampered from 6 to 8,
    |P| = 4 becomes algebraically feasible (witness: p1=4, p2=0, n1=21, m2=0, m3=0, A6=-17). -/
theorem control_c19_tamper_slack8_admits_p4 :
    ∃ (p1 p2 n1 m2 m3 : Nat),
      2 * p1 + 6 * p2 + 2 * m2 + 6 * m3 = 8 ∧
      (p1 : Int) + 2 * p2 - n1 - 2 * m2 - 3 * m3 = -17 ∧
      p1 + p2 = 4 := by
  exact ⟨4, 0, 21, 0, 0, by omega, by omega, by omega⟩


end R4C37a
