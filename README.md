# C_37a Boolean Degree-Sensitivity Theorems & Integer Farkas Engine (Lean 4.35.0)

Standalone zero-Mathlib Lean 4.35.0 formalization packaged for the Palomar Registry, extracted from the `C_37a` Boolean degree-sensitivity archive (`mrsoarer-rgb/c37a-deg19-transitive-lean4`).

- **`lean/PalomarChallenge.lean` (`647` lines):** Compact, certificate-free target definitions and the 16 compared theorem statements (no opaque certificate blobs).
- **`lean/PalomarSolution.lean`:** Zero external imports, zero `sorry`, zero `native_decide`, zero compiler warnings.
- **Standard kernel axioms only:** `propext`, `Classical.choice`, `Quot.sound` (exact per-declaration axioms verified via `#print axioms`).
- **Build & comparison:** Both `PalomarChallenge` and `PalomarSolution` build cleanly with `lake build` (`leanprover/lean4:v4.35.0`), and all 16 theorem signatures plus their transitive definition dependencies match identically across both modules.

## Compared Declarations (`lean/comparator.json`)

1. **Finite Proof Engine & Controls (`MobiusAndFarkas`):** `binom_mobius_id`, `degree_mobius_extrapolation`, `gcd_tighten_sound`, `farkas_leaf_unsat`, `farkas_tree_unsat`, `farkas_tree_unsat_fast`, `farkas_tree_unsat_fast_split`, `control_kushilevitz_6_3_exact`, `control_tamper_farkas_rejected`.
2. **Unsymmetrized 9-Bit Degree-4 Missing-Pair Extremality (`Deg4Z2`):**
   - `deg4_m9_z2_le_one_poly` — for every Boolean function `f : {0,1}^9 → {0,1}` (no symmetry assumption) with `f(0) = 0`, sensitivity `9`, and multilinear degree `≤ 4`, no two distinct coordinate pairs can both be missing from the degree-4 monomials (`z_2(f) ≤ 1`).
   - `h9_sharpness_exists` — certificate-free existential sharpness witness (`H_9`) missing `{0, 1}` while hitting every other unordered pair (`z_2 = 1` is exact).
3. **`C_19` Degree-6 Sensitivity-19 Boolean-Function Classification (`C19Elimination`):**
   - `c19_bool_fun_profile_classification` — end-to-end algebraic bridge (zero `2^19` kernel enumeration) proving that every `C_19`-invariant `{0,1}`-valued function on `{0,1}^19` with `f(0) = 0`, `f(e_i) = 1` (sensitivity `19`), and `HasDegreeLe 19 6 f` satisfies `f(1^19) = 0`, yields normalized Walsh profile `(k, s_18, A_6, A_5)` inside `k ∈ {1, 2, 3}`, `s_18 ∈ {0, 1}`, `A_6, A_5 ∈ [-52, 52]` with `isValidC19Profile k s_18 A_6 A_5 = true`, must equal Profile 2 `(1, 1, 0, -3, 0, 19, 0, -17)` or Profile 3 `(2, 1, 0, -6, 0, 22, 0, -18)`, has every weight-6 orbit coefficient in `{-3, -2, -1, 0, 1, 2}`, and satisfies all five support bounds of `c19_p_card_and_n_bounds`.
   - `c19_krawtchouk_table_exact`, `c19_krawtchouk_only_two_profiles`, `c19_p_card_and_n_bounds`, `control_c19_tamper_slack8_admits_p4`.
