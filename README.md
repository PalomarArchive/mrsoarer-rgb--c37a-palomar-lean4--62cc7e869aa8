# C_37a Mobius & Packed-Limb Integer Farkas Engine (Lean 4.35.0)

Standalone zero-Mathlib Lean 4.35.0 formalization packaged for the Palomar Registry, establishing the complete finite proof engine used in the `C_37a` Boolean degree-sensitivity archive (`mrsoarer-rgb/c37a-deg19-transitive-lean4`).

- Zero external imports, zero `sorry` in `PalomarSolution.lean`, zero `native_decide`.
- Standard kernel axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- Both `PalomarChallenge` and `PalomarSolution` build cleanly with `lake build` (`leanprover/lean4:v4.35.0`).
