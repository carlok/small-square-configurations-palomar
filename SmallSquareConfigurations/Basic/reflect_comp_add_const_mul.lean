/-
Origin: `Diaz/Mirror/reflect_comp_add_const_mul.lean` in https://github.com/carlok/diaz-modulus-lean
(commit ad432ce251134db0ca7c97214dd90f7c8bf559aa), Apache-2.0.

Copied verbatim except for the renames of the import paths and of the namespace `Diaz` to
`SmallSquareConfigurations`. The header of the origin file follows; the paths and names it gives are
those of diaz-modulus-lean.

Mirrored from Prove2Me: `DiazModulus.reflect_comp_add_const_mul`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/DiazModulus.reflect_comp_add_const_mul__c282fa4b.lean.txt`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
-/
module

public import Mathlib

public section

namespace SmallSquareConfigurations

open Polynomial

theorem reflect_comp_add_const_mul_aux_deg {k : Type*} [Field k] (t : k) (a : ℕ) (f : k[X])
    (hf : f.natDegree ≤ a) : (f.comp (X + C t)).natDegree ≤ a := by
  rw [natDegree_comp, natDegree_X_add_C, mul_one]
  exact hf

/-- `T_{a+b}(fg) = T_a f · T_b g` for `T_a f = X^a f(t + 1/X)`, `deg f ≤ a`, `deg g ≤ b`. -/
theorem reflect_comp_add_const_mul {k : Type*} [Field k] (t : k) (a b : ℕ) (f g : k[X]) (hf : f.natDegree ≤ a)
    (hg : g.natDegree ≤ b) :
    Polynomial.reflect (a + b) ((f * g).comp (X + C t)) =
      Polynomial.reflect a (f.comp (X + C t)) * Polynomial.reflect b (g.comp (X + C t)) := by
  rw [mul_comp]
  exact reflect_mul _ _ (reflect_comp_add_const_mul_aux_deg t a f hf) (reflect_comp_add_const_mul_aux_deg t b g hg)

end SmallSquareConfigurations
