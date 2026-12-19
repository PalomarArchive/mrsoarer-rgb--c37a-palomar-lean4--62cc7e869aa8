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

end R4C37a
