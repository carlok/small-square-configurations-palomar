/-
Origin: `Diaz/Mirror/mem_of_forall_dual_apply_eq_zero.lean` in https://github.com/carlok/diaz-modulus-lean
(commit ad432ce251134db0ca7c97214dd90f7c8bf559aa), Apache-2.0.

Copied verbatim except for the renames of the import paths and of the namespace `Diaz` to
`SmallSquareConfigurations`. The header of the origin file follows; the paths and names it gives are
those of diaz-modulus-lean.

Mirrored from Prove2Me: `DiazModulus.mem_of_forall_dual_apply_eq_zero`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/DiazModulus.mem_of_forall_dual_apply_eq_zero__5ea8fcd9.lean.txt`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
-/
module

public import Mathlib

public section

namespace SmallSquareConfigurations

open Polynomial

/-- Biduality in `k[X]`: if every linear form killing `W` kills `g`, then `g ∈ W`. -/
theorem mem_of_forall_dual_apply_eq_zero {k : Type*} [Field k] (W : Submodule k k[X]) (g : k[X])
    (h : ∀ ψ : k[X] →ₗ[k] k, (∀ f ∈ W, ψ f = 0) → ψ g = 0) : g ∈ W := by
  by_contra hg
  obtain ⟨ψ, hψ, hW⟩ := Submodule.exists_le_ker_of_notMem hg
  exact hψ (h ψ fun f hf => LinearMap.mem_ker.mp (hW hf))

end SmallSquareConfigurations
