/-
Origin: `Diaz/Mirror/two_by_three_configuration_of_mul_common_factor.lean` in https://github.com/carlok/diaz-modulus-lean
(commit ad432ce251134db0ca7c97214dd90f7c8bf559aa), Apache-2.0.

Copied verbatim except for the renames of the import paths and of the namespace `Diaz` to
`SmallSquareConfigurations`. The header of the origin file follows; the paths and names it gives are
those of diaz-modulus-lean.

Mirrored from Prove2Me: `DiazModulus.two_by_three_configuration_of_mul_common_factor`.

Ported mechanically from the accepted submission archived as
`archive/prove2me/DiazModulus.two_by_three_configuration_of_mul_common_factor__cbb40679.lean.txt`. Statement and proof are the platform's; only
imports, namespaces and the theorem's name were rewritten.
-/
module

public import Mathlib

public section

namespace SmallSquareConfigurations

open Polynomial

/-- A configuration in `F'` gives one in `g · F'` (`g ≠ 0`). -/
theorem two_by_three_configuration_of_mul_common_factor {k : Type*} [Field k] (g : k[X]) (hg : g ≠ 0) (F F' : Submodule k k[X])
    (hF : ∀ f : k[X], f ∈ F ↔ ∃ f' ∈ F', f = g * f')
    (hF' : ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F') :
    ∃ (x : Fin 2 → k[X]) (y : Fin 3 → k[X]), LinearIndependent k x ∧ LinearIndependent k y ∧ ∀ i j, x i * y j ∈ F := by
  obtain ⟨x, y, hx, hy, hxy⟩ := hF'
  have hinj : Function.Injective (LinearMap.mulLeft k g) := fun p q h => by
    simpa [LinearMap.mulLeft_apply, hg] using h
  refine ⟨fun i => g * x i, y, ?_, hy, ?_⟩
  · exact hx.map' (LinearMap.mulLeft k g) (LinearMap.ker_eq_bot.mpr hinj)
  · intro i j
    rw [hF]
    exact ⟨x i * y j, hxy i j, by ring⟩

end SmallSquareConfigurations
