module
public import MAKH.CTWJetBanach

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

local instance (priority := high) distribRange : DistribSMul ℝ (Lin E (Lin E ℝ)) :=
  (inferInstance : NormedSpace ℝ (Lin E (Lin E ℝ))).toModule.toDistribMulAction.toDistribSMul

local instance (priority := high) scalarRange : NormSMulClass ℝ (Lin E (Lin E ℝ)) :=
  NormedSpace.toNormSMulClass




set_option backward.isDefEq.respectTransparency false
omit [CompactSpace M] [Fintype ι] in
/-- The image consists exactly of the C² functions whose ordinary
second derivatives have finite Hölder seminorm on each open patch.
There is no extra condition on the diagonal or at patch boundaries. -/
theorem range_iff [IsManifold I₀ ∞ M] (hK : CoordinateCover p K) (ha : 0 < α)
    (f : C(M,ℝ)) :
    f ∈ Set.range (ev p K α) ↔ ContMDiff I₀ 𝓘(ℝ) 2 f ∧
      ∀ i, ∃ C, HolderOnWith C α
        (fderiv ℝ (fderiv ℝ (localPotential E f (p i)))) (interior (K i)) := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨regular hK ha x, fun i => ⟨_,(x.property i).holder⟩⟩
  rintro ⟨hf,h2⟩
  have hp (i : ι) : ∃ a : Packet (interior (K i)), Valid α (localPotential E f (p i)) a := by
    let u := localPotential E f (p i)
    have hs (x) (hx : x ∈ K i) : ContDiffAt ℝ 2 u x := by
      have hx' : x ∈ (extChartAt I₀ (p i)).target := by
        simpa [mfld_simps] using hK.2.2.1 i hx
      have he := (contMDiffWithinAt_extChartAt_symm_range (n:=2) (p i) hx').contMDiffAt
        (by simp [mfld_simps])
      exact ((hf _).comp x he).contDiffAt
    obtain ⟨A,hA⟩ := (hK.1 i).exists_bound_of_continuousOn
      (show ContinuousOn (fderiv ℝ u) (K i) from fun x hx =>
        ((hs x hx).continuousAt_fderiv (by simp)).continuousWithinAt)
    obtain ⟨B,hB⟩ := (hK.1 i).exists_bound_of_continuousOn (f:=fderiv ℝ (fderiv ℝ u))
      (show ContinuousOn (fderiv ℝ (fderiv ℝ u)) (K i) from fun x hx =>
        (((hs x hx).fderiv_right (m:=1) (by norm_num)).continuousAt_fderiv (by simp)).continuousWithinAt)
    obtain ⟨L,hL⟩ := h2 i
    let D := max (max A.toNNReal B.toNNReal) L
    have hA' : A ≤ (D:ℝ) := (Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_left _ _)))
    have hB' : B ≤ (D:ℝ) := (Real.le_coe_toNNReal _).trans
      (NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_max_left _ _)))
    obtain ⟨a,h,_⟩ := valid_of_bounds (C:=D) (f:=u) isOpen_interior
      (fun x hx => (hs x (interior_subset hx)).contDiffWithinAt)
      (fun x hx => (hA x (interior_subset hx)).trans hA')
      (fun x hx => (hB x (interior_subset hx)).trans hB')
      (hL.mono_const (le_max_right _ _))
    exact ⟨a,h⟩
  choose a h using hp
  exact ⟨⟨(f,a),h⟩,rfl⟩
end MAKH.CTW.Jets
