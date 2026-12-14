module
public import MAKH.CTWJetSpace

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Classical
namespace MAKH.CTW.Jets
open MAKH.AH MAKH.Chart


universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type v} [MetricSpace M] [CompactSpace M] [ChartedSpace E M]
  {ι : Type w} [Fintype ι] {p : ι → M} {K : ι → Set E} {α : ℝ≥0}

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

local instance (priority := high) distribBanach : DistribSMul ℝ (Lin E (Lin E ℝ)) :=
  (inferInstance : NormedSpace ℝ (Lin E (Lin E ℝ))).toModule.toDistribMulAction.toDistribSMul

local instance (priority := high) scalarBanach : NormSMulClass ℝ (Lin E (Lin E ℝ)) :=
  NormedSpace.toNormSMulClass



/-- A concrete Banach space of global potentials for a prescribed finite
atlas. The chart seminorms used here are measured on the open interiors. -/
theorem exists_space [IsManifold I₀ ∞ M] (hK : CoordinateCover p K)
    (ha : 0 < α) (ha' : α ≤ 1) :
    ∃ (X : Type (max u v w)) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : CompleteSpace X) (S : X →L[ℝ] C(M,ℝ)),
      Function.Injective S ∧ (∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (S x)) ∧
      (∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ q, S x q = v q) ∧
      (∀ x i, ∃ C, HolderOnWith C α
        (fderiv ℝ (fderiv ℝ (localPotential E (S x) (p i)))) (interior (K i))) ∧
      ∀ {C : ℝ}, 0 ≤ C → ∀ x : X, (∀ q, |S x q| ≤ C) →
        (∀ i, ∀ y ∈ interior (K i), JetBound C (localPotential E (S x) (p i)) y) →
        (∀ i, HolderOnWith C.toNNReal α
          (fderiv ℝ (fderiv ℝ (localPotential E (S x) (p i)))) (interior (K i))) →
        ‖x‖ ≤ C := by
  refine ⟨space p K α,inferInstance,inferInstance,inferInstance,ev p K α,injective,
    regular hK ha,includes hK ha',fun x i => ⟨_,holder x i⟩,?_⟩
  intro C hC x
  exact norm_le hC ha x
end MAKH.CTW.Jets
