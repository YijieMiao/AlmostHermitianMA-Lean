module

public import MAKH.CTWContinueFrame

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]


local notation "I₀" => 𝓘(ℝ,E)

/-- The derivative of the one-form `-du ∘ J` is represented by a bounded
operator. Both the second derivative of the potential and the derivatives
of the variable almost complex structure are included. -/
theorem dc_entry (ev : Y →L[ℝ] C(M,ℝ))
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (p : M) (U : Set M) (hU : U ⊆ (chartAt E p).source)
    (ha : ∀ f : E → ℝ, ContDiffOn ℝ ∞ f (chartAt E p).target →
      ∃ y, ∀ q ∈ U, ev y q = f (chartAt E p q))
    (u : X → E → ℝ) (hu : ∀ x, ContDiffOn ℝ 2 (u x) (chartAt E p).target)
    (h₁ : ∀ a, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
      ev (T x) q = fderiv ℝ (u x) (chartAt E p q) a)
    (h₂ : ∀ a b, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
      ev (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b)
    (j : E → E →L[ℝ] E) (hj : ContDiffOn ℝ ∞ j (chartAt E p).target)
    (A B : E → E) (hA : ContDiffOn ℝ ∞ A (chartAt E p).target)
    (hB : ContDiffOn ℝ ∞ B (chartAt E p).target) :
    ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U, ev (T x) q =
      fderiv ℝ (dc j (u x)) (chartAt E p q) (A (chartAt E p q)) (B (chartAt E p q)) := by
  let C := chartAt E p
  let D := fun x q ↦ fderiv ℝ (u x) (C q)
  let H := fun x q ↦ fderiv ℝ (fderiv ℝ (u x)) (C q)
  have hdj : ContDiffOn ℝ ∞ (fderiv ℝ j) C.target :=
    hj.fderiv_of_isOpen C.open_target (by simp)
  obtain ⟨P,hP⟩ := contract_local ev hmul p U ha D h₁ _ ((hdj.clm_apply hA).clm_apply hB)
  have hd (a : E) : ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U,
      ev (T x) q = H x q a (j (C q) (B (C q))) :=
    contract_local ev hmul p U ha (fun x q ↦ H x q a) (h₂ a) _ (hj.clm_apply hB)
  obtain ⟨Q,hQ⟩ := contract_local ev hmul p U ha
    (fun x q ↦ (H x q).flip (j (C q) (B (C q)))) hd A hA
  refine ⟨-Q - P, fun x q hq ↦ ?_⟩
  have hq' := C.map_source (hU hq)
  have hu' := C.open_target.contDiffOn_iff.mp (hu x) hq'
  have hj' := (C.open_target.contDiffOn_iff.mp hj hq').differentiableAt (by simp)
  have he := covariant_dc 0 hu' hj' (A (C q)) (B (C q))
  change ev (- Q x - P x) q = _
  rw [map_sub,map_neg,ContinuousMap.sub_apply,ContinuousMap.neg_apply,hP _ _ hq,hQ _ _ hq]
  simpa [H,D,C,realHessian,covJ] using he.symm

end MAKH.CTW
