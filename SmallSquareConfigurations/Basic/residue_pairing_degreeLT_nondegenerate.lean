/-
Origin: `Diaz/Mirror/residue_pairing_degreeLT_nondegenerate.lean` in https://github.com/carlok/diaz-modulus-lean
(commit ad432ce251134db0ca7c97214dd90f7c8bf559aa), Apache-2.0.

Copied verbatim except for the renames of the import paths and of the namespace `Diaz` to
`SmallSquareConfigurations`. The header of the origin file follows; the paths and names it gives are
those of diaz-modulus-lean.

Mirrored from Prove2Me: `DiazModulus.residue_pairing_degreeLT_nondegenerate`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/DiazModulus.residue_pairing_degreeLT_nondegenerate__0575ff0d.lean.txt`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
-/
module

public import Mathlib

public section

namespace SmallSquareConfigurations

open Polynomial

/-- Residue/trace duality on `k[X]/(w)` (`w ≠ 0` of degree `ρ ≥ 1`): `(f, g) ↦ coeff_{ρ−1}(fg mod w)`
is nondegenerate on `P_{ρ−1}`. -/
theorem residue_pairing_degreeLT_nondegenerate {k : Type*} [Field k] (w : k[X]) (hw : w ≠ 0) (ρ : ℕ) (hρ : w.natDegree = ρ) (h1 : 1 ≤ ρ)
    (g : k[X]) (hg : g ∈ degreeLT k ρ)
    (h : ∀ f ∈ degreeLT k ρ, ((f * g) % w).coeff (ρ - 1) = 0) : g = 0 := by
  by_contra hg0
  rw [mem_degreeLT] at hg
  have hdeg : g.natDegree < ρ := by
    rw [degree_eq_natDegree hg0] at hg; exact_mod_cast hg
  set d := g.natDegree
  have hf : (X ^ (ρ - 1 - d) : k[X]) ∈ degreeLT k ρ := by
    rw [mem_degreeLT, degree_X_pow]; exact_mod_cast (by omega)
  have key := h _ hf
  have hprod : (X ^ (ρ - 1 - d) * g).natDegree = ρ - 1 := by
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hg0, natDegree_X_pow]; omega
  have hlt : (X ^ (ρ - 1 - d) * g).degree < w.degree := by
    rw [degree_eq_natDegree hw, degree_eq_natDegree (mul_ne_zero (pow_ne_zero _ X_ne_zero) hg0),
      hprod, hρ]
    exact_mod_cast (by omega)
  rw [(Polynomial.mod_eq_self_iff hw).2 hlt] at key
  have e : (X ^ (ρ - 1 - d) * g).coeff (ρ - 1) = (X ^ (ρ - 1 - d) * g).leadingCoeff := by
    rw [leadingCoeff, hprod]
  rw [e, leadingCoeff_eq_zero] at key
  exact mul_ne_zero (pow_ne_zero _ X_ne_zero) hg0 key

end SmallSquareConfigurations
