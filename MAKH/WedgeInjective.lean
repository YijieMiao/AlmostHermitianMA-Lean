module

public import MAKH.WedgeHermitian
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

@[expose] public section

/-!
# Coordinate independence of exterior forms

Evaluation agrees with the exterior-power duality pairing in every
degree. In finite dimension it gives a linear equivalence with the
space of alternating maps. In particular, to identify a two-form it
suffices to check its values on all ordered pairs.
-/

namespace MAKH

open ExteriorAlgebra Matrix
open scoped ComplexOrder MatrixOrder

variable {n k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Evaluation on k-tuples coincides with the canonical exterior duality
pairing. The two matrix conventions differ only by transposition. -/
theorem wedgeEval_pairing (v : Fin k → E) (u : ⋀[ℝ]^k (Module.Dual ℝ E)) :
    wedgeEval v u = exteriorPower.pairingDual ℝ E k u (exteriorPower.ιMulti ℝ k v) := by
  let L := (wedgeEval v).comp (⋀[ℝ]^k (Module.Dual ℝ E)).subtype
  let F := ((Module.Dual.eval ℝ (⋀[ℝ]^k E)) (exteriorPower.ιMulti ℝ k v)).comp
    (exteriorPower.pairingDual ℝ E k)
  have h : L = F := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro x
    change wedgeEval v (ιMulti ℝ k x) =
      exteriorPower.pairingDual ℝ E k (exteriorPower.ιMulti ℝ k x) (exteriorPower.ιMulti ℝ k v)
    rw [wedgeEval_multi, exteriorPower.pairingDual_ιMulti_ιMulti, ← Matrix.det_transpose]
    rfl
  exact DFunLike.congr_fun h u

/-- The real exterior power of the dual is the space of alternating maps. -/
noncomputable def wedgeEquiv (E : Type*) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (k : ℕ) :
    (⋀[ℝ]^k (Module.Dual ℝ E)) ≃ₗ[ℝ] E [⋀^Fin k]→ₗ[ℝ] ℝ :=
  (LinearEquiv.ofBijective _ (exteriorPower.bijective_pairingDual ℝ E k)).trans
    exteriorPower.alternatingMapLinearEquiv.symm

theorem wedgeEquiv_apply [FiniteDimensional ℝ E]
    (u : ⋀[ℝ]^k (Module.Dual ℝ E)) (v : Fin k → E) :
    wedgeEquiv E k u v = wedgeEval v u :=
  (wedgeEval_pairing v u).symm

/-- Extensionality in every degree, with no choice of basis or metric. -/
theorem wedgeEval_ext [FiniteDimensional ℝ E]
    {u v : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (hu : u ∈ ⋀[ℝ]^k (Module.Dual ℝ E)) (hv : v ∈ ⋀[ℝ]^k (Module.Dual ℝ E))
    (he : ∀ f : Fin k → E, wedgeEval f u = wedgeEval f v) : u = v := by
  have h : (⟨u, hu⟩ : ⋀[ℝ]^k (Module.Dual ℝ E)) = ⟨v, hv⟩ := by
    apply (wedgeEquiv E k).injective
    apply AlternatingMap.ext
    intro f
    rw [wedgeEquiv_apply, wedgeEquiv_apply]
    exact he f
  exact congrArg Subtype.val h

/-- Two-forms are determined by all ordered pairs. -/
theorem wedgeEval_two_ext [FiniteDimensional ℝ E]
    {u v : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (hu : u ∈ ⋀[ℝ]^2 (Module.Dual ℝ E)) (hv : v ∈ ⋀[ℝ]^2 (Module.Dual ℝ E))
    (he : ∀ a b, wedgeEval ![a, b] u = wedgeEval ![a, b] v) : u = v := by
  apply wedgeEval_ext hu hv
  intro f
  have hf : ![f 0, f 1] = f := by ext i; fin_cases i <;> rfl
  simpa only [hf] using he (f 0) (f 1)

theorem wedgePair_mem (x y : Module.Dual ℝ E) :
    ι ℝ x * ι ℝ y ∈ ⋀[ℝ]^2 (Module.Dual ℝ E) := by
  have h := (exteriorPower.ιMulti ℝ 2 ![x, y]).property
  rw [exteriorPower.ιMulti_apply_coe] at h
  simp only [ιMulti_succ_apply, ιMulti_zero_apply, mul_one] at h
  exact h

theorem frameForm_mem (x y : Fin n → Module.Dual ℝ E) (a : Fin n → ℝ) :
    frameForm x y a ∈ ⋀[ℝ]^2 (Module.Dual ℝ E) := by
  apply Submodule.sum_mem
  exact fun i _ ↦ Submodule.smul_mem _ _ (wedgePair_mem _ _)

theorem hermitianForm_mem (A : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → E →ₗ[ℝ] ℂ) :
    hermitianForm A z ∈ ⋀[ℝ]^2 (Module.Dual ℝ E) := by
  apply Submodule.sum_mem
  exact fun i _ ↦ Submodule.sub_mem _ (wedgePair_mem _ _) (wedgePair_mem _ _)

/-- Turn a skew real bilinear form into an alternating map. -/
noncomputable def alternatingOfBilinear (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ u v, ω u v = -ω v u) : E [⋀^Fin 2]→ₗ[ℝ] ℝ where
  toFun f := ω (f 0) (f 1)
  map_update_add' := by
    intro _ f i x y
    fin_cases i <;> simp
  map_update_smul' := by
    intro _ f i c x
    fin_cases i <;> simp
  map_eq_zero_of_eq' := by
    intro f i j hij hne
    have h : f 0 = f 1 := by
      fin_cases i <;> fin_cases j <;> first | exact hij | exact hij.symm | exact (hne rfl).elim
    rw [h]
    linarith only [hω (f 1) (f 1)]

/-- Coordinate-free exterior two-form defined by the input bilinear form. -/
noncomputable def asRealWedge [FiniteDimensional ℝ E] (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ u v, ω u v = -ω v u) : ExteriorAlgebra ℝ (Module.Dual ℝ E) :=
  ((wedgeEquiv E 2).symm (alternatingOfBilinear ω hω)).val

theorem asRealWedge_mem [FiniteDimensional ℝ E] (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ u v, ω u v = -ω v u) :
    asRealWedge ω hω ∈ ⋀[ℝ]^2 (Module.Dual ℝ E) :=
  ((wedgeEquiv E 2).symm (alternatingOfBilinear ω hω)).property

theorem asRealWedge_eval [FiniteDimensional ℝ E] (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ u v, ω u v = -ω v u) (u v : E) :
    wedgeEval ![u, v] (asRealWedge ω hω) = ω u v := by
  rw [asRealWedge, ← wedgeEquiv_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- A coordinate formula representing all ordered pairs necessarily
represents the original exterior algebra element. -/
theorem asRealWedge_eq_iff [FiniteDimensional ℝ E] (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hω : ∀ u v, ω u v = -ω v u) {w : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (hw : w ∈ ⋀[ℝ]^2 (Module.Dual ℝ E)) :
    asRealWedge ω hω = w ↔ ∀ u v, wedgeEval ![u, v] w = ω u v := by
  constructor
  · intro h u v
    rw [← h, asRealWedge_eval]
  · intro h
    exact wedgeEval_two_ext (asRealWedge_mem ω hω) hw
      (fun u v ↦ (asRealWedge_eval ω hω u v).trans (h u v).symm)

/-- The product used for the volume equation is homogeneous of degree 2n. -/
theorem wedge_two_pow_mem {w : ExteriorAlgebra ℝ (Module.Dual ℝ E)}
    (hw : w ∈ ⋀[ℝ]^2 (Module.Dual ℝ E)) (n : ℕ) :
    w ^ n ∈ ⋀[ℝ]^(2 * n) (Module.Dual ℝ E) := by
  unfold ExteriorAlgebra.exteriorPower
  rw [pow_mul]
  exact Submodule.pow_mem_pow _ hw n

/-- The factor 1/2 converts from i dz ∧ d z̄ to the convention
ω(u,v) = Im ⟨u,Av⟩ of a real orthonormal frame. -/
theorem asRealWedge_hermitian [FiniteDimensional ℝ E]
    (ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hω : ∀ u v, ω u v = -ω v u)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (z : Fin n → E →ₗ[ℝ] ℂ)
    (hf : ∀ u v, ω u v = (star (fun i ↦ z i u) ⬝ᵥ A *ᵥ (fun i ↦ z i v)).im) :
    asRealWedge ω hω = (1 / 2 : ℝ) • hermitianForm A z := by
  apply (asRealWedge_eq_iff ω hω (Submodule.smul_mem _ _ (hermitianForm_mem A z))).mpr
  intro u v
  rw [map_smul, smul_eq_mul, hermitianForm_eval hA, hf]
  ring

end MAKH
