module
public import MAKH.CTWJetGraph
public import MAKH.CTWJetLift

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Classical
namespace MAKH.CTW.Jets
open MAKH.AH MAKH.Chart


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace E M]
  {ι : Type*} [Fintype ι] {p : ι → M} {K : ι → Set E} {α : ℝ≥0}

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

local instance (priority := high) distribSpace : DistribSMul ℝ (Lin E (Lin E ℝ)) :=
  (inferInstance : NormedSpace ℝ (Lin E (Lin E ℝ))).toModule.toDistribMulAction.toDistribSMul

local instance (priority := high) scalarSpace : NormSMulClass ℝ (Lin E (Lin E ℝ)) :=
  NormedSpace.toNormSMulClass



omit [CompactSpace M] [Fintype ι] in
/-- Every smooth potential has its actual first and second jets and
the full Hölder difference quotient in the graph. -/
theorem includes [IsManifold I₀ ∞ M] (hK : CoordinateCover p K) (hα : α ≤ 1)
    (f : C^∞⟮I₀,M; ℝ⟯) : ∃ x : space p K α, ∀ q, ev p K α x q = f q := by
  have h (i : ι) : ∃ a : Packet (interior (K i)), Valid α (localPotential E f (p i)) a := by
    apply valid_of_smooth (hK.1 i) (hK.2.1 i) hα
    intro y hy
    have hx : y ∈ (extChartAt I₀ (p i)).target := by
      simpa [mfld_simps] using hK.2.2.1 i hy
    have he := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) (p i) hx).contMDiffAt
      (by simp [mfld_simps])
    exact ((f.contMDiff _).comp y he).contDiffAt
  choose a ha using h
  exact ⟨⟨(⟨f,f.contMDiff.continuous⟩,a),ha⟩,fun _ => rfl⟩

/-- The graph norm is bounded by the same common bound as the
zeroth through second derivatives and the Hessian Hölder seminorm.
No sum over the number of charts is needed. -/
theorem norm_le {C : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (x : space p K α)
    (h0 : ∀ q, |ev p K α x q| ≤ C)
    (h1 : ∀ i, ∀ y ∈ interior (K i), JetBound C (localPotential E (ev p K α x) (p i)) y)
    (hh : ∀ i, HolderOnWith C.toNNReal α
      (fderiv ℝ (fderiv ℝ (localPotential E (ev p K α x) (p i)))) (interior (K i))) :
    ‖x‖ ≤ C := by
  change ‖x.val‖ ≤ C
  refine norm_prod_le_iff.mpr ⟨(ContinuousMap.norm_le _ hC).mpr ?_,
    (pi_norm_le_iff_of_nonneg hC).mpr ?_⟩
  · intro q
    rw [Real.norm_eq_abs]
    exact h0 q
  intro i
  have hv := x.property i
  obtain ⟨a,ha,hb⟩ := valid_of_bounds isOpen_interior (hv.regular isOpen_interior hα)
    (fun y hy => (h1 i y hy).2.1.trans (Real.le_coe_toNNReal _))
    (fun y hy => (h1 i y hy).2.2.trans (Real.le_coe_toNNReal _)) (hh i)
  rw [← hv.unique ha, Real.coe_toNNReal _ hC] at hb
  exact hb

end MAKH.CTW.Jets
