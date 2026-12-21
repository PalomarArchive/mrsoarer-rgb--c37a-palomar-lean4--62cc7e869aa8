# C_37a Boolean Degree-Sensitivity Theorems & Integer Farkas Engine (Lean 4.35.0)

Standalone zero-Mathlib Lean 4.35.0 formalization packaged for the Palomar Registry, adapting and extending the author's prior `C_37a` Boolean degree-sensitivity Lean 4.35.0 archive (`mrsoarer-rgb/c37a-deg19-transitive-lean4`, tag `v4.0.0`, commit `96eb36612e73ce315e3d27b11bfa8150dc6889f5`).

## Provenance: Reused vs. New in This Repository

- **Adapted directly from `mrsoarer-rgb/c37a-deg19-transitive-lean4` (14 of 16 compared declarations):** All 9 declarations from `MobiusAndFarkas.lean`, `deg4_m9_z2_le_one_poly` from `Deg4Z2Theorem.lean`, and all 4 declarations from `C19Elimination.lean` are extracted and standalone-packaged here with zero external imports.
- **First presented in this repository (2 of 16 compared declarations):**
  1. `h9_sharpness_exists` — certificate-free existential wrapper over `f : Nat → Int` and `coef : Fin 512 → Int`, repackaging the upstream witness theorem `h9_sharpness_certified` (which referenced the concrete `h9TruthTable` constant) so `PalomarChallenge.lean` contains no certificate data.
  2. `c19_bool_fun_profile_classification` — end-to-end algebraic bridge proved directly from the `C_19`-invariant degree-`≤ 6` sensitivity-`19` Boolean-function class (`f(0) = 0`), linking Walsh-Fourier coefficients directly to `c19_krawtchouk_only_two_profiles` and `c19_p_card_and_n_bounds` with zero `2^19` kernel enumeration (upstream `C19Elimination.lean` proved the Krawtchouk and Parseval-excess lemmas separately without this function-class bridge).

- **`lean/PalomarChallenge.lean` (`693` lines):** Statement-only file containing the compact, certificate-free target definitions and the 16 compared theorem statements with deliberate `by sorry` proof placeholders (no opaque certificate blobs).
- **`lean/PalomarSolution.lean`:** Complete proof module with zero external imports, zero `sorry`, zero `native_decide`, and zero compiler warnings.
- **Standard kernel axioms only (in `PalomarSolution.lean`):** `propext`, `Classical.choice`, `Quot.sound` (exact per-declaration axioms verified via `#print axioms`).
- **Build & comparison:** `PalomarSolution` builds cleanly with zero `sorry` under `lake build` (`leanprover/lean4:v4.35.0`); `PalomarChallenge` compiles as the statement-only target file with deliberate `by sorry` placeholders, and all 16 theorem signatures plus their transitive definition dependencies match identically across both modules.

## Compared Declarations (`lean/comparator.json`)

1. **Finite Proof Engine & Controls (`MobiusAndFarkas`):** `binom_mobius_id`, `degree_mobius_extrapolation` (`n ≤ 14`, `d ≤ 5`, integer-valued `f : Nat → Int` with integer multilinear coefficients `HasDegreeLe n d f`), `gcd_tighten_sound`, `farkas_leaf_unsat` (requires packed-row limb bounds `LimbBounded` and supplied fixings `(f0, f1)`), `farkas_tree_unsat` (requires `checkRowWellFormed nVars` and empty initial fixings `(0, 0)`), `farkas_tree_unsat_fast` / `farkas_tree_unsat_fast_split` (additionally require `bound` and `mask` to match `nVars`), `control_kushilevitz_6_3_exact`, `control_tamper_farkas_rejected` (rejects an invalid `-1` multiplier and a `+1` multiplier failing to certify a contradiction on the fixed feasible system `{x_0 ≥ 0, -x_0 ≥ -1}`).
2. **Unsymmetrized 9-Bit Degree-4 Missing-Pair Extremality (`Deg4Z2`):**
   - `deg4_m9_z2_le_one_poly` — for every Boolean function `f : {0,1}^9 → {0,1}` (no symmetry assumption) with `f(0) = 0`, sensitivity `9`, and multilinear degree `≤ 4`, no two distinct coordinate pairs can both be missing from the degree-4 monomials (`z_2(f) ≤ 1`).
   - `h9_sharpness_exists` — certificate-free existential sharpness witness (`H_9`) missing `{0, 1}` while hitting every other unordered pair (`z_2 = 1` is exact).
3. **`C_19` Degree-6 Sensitivity-19 Boolean-Function Classification (`C19Elimination`):**
   - `c19_bool_fun_profile_classification` — end-to-end algebraic bridge (zero `2^19` kernel enumeration) proving that every `C_19`-invariant `{0,1}`-valued function on `{0,1}^19` that is normalized by `f(0) = 0`, fully sensitive (`f(e_i) = 1` for all `i ∈ {0..18}`, sensitivity `19`), and satisfies `HasDegreeLe 19 6 f` satisfies `f(1^19) = 0` (the normalization `f(0) = 0` is essential because complementation preserves cyclic invariance, degree, and sensitivity while reversing `f(1^19)`), yields normalized Walsh profile `(k, s_18, A_6, A_5)` inside `k ∈ {1, 2, 3}`, `s_18 ∈ {0, 1}`, `A_6, A_5 ∈ [-52, 52]` with `isValidC19Profile k s_18 A_6 A_5 = true`, must equal Profile 2 `(1, 1, 0, -3, 0, 19, 0, -17)` or Profile 3 `(2, 1, 0, -6, 0, 22, 0, -18)`, has every weight-6 orbit coefficient in `{-3, -2, -1, 0, 1, 2}`, and satisfies all five support bounds of `c19_p_card_and_n_bounds`.
   - `c19_krawtchouk_table_exact`, `c19_krawtchouk_only_two_profiles`, `c19_p_card_and_n_bounds`, `control_c19_tamper_slack8_admits_p4`.
