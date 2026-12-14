module
public import MAKH.CTWJetBasic
public import TauCeti.Topology.MetricSpace.Holder

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Classical
namespace MAKH.CTW.Jets
open MAKH.AH MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {α : ℝ≥0} {f g : E → ℝ}

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

local instance (priority := high) distribLift : DistribSMul ℝ (Lin E (Lin E ℝ)) :=
  (inferInstance : NormedSpace ℝ (Lin E (Lin E ℝ))).toModule.toDistribMulAction.toDistribSMul

local instance (priority := high) scalarLift : NormSMulClass ℝ (Lin E (Lin E ℝ)) :=
  NormedSpace.toNormSMulClass


omit [NormedSpace ℝ E] in
theorem qbound {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {g : E → Y} {C : ℝ≥0} {x y : E}
    (hh : HolderOnWith C α g U) (hx : x ∈ U) (hy : y ∈ U) :
    ‖(dist x y ^ (α:ℝ))⁻¹ • (g x - g y)‖ ≤ C := by
  by_cases he : x = y
  · simp [he]
  have hd := Real.rpow_pos_of_pos (dist_pos.mpr he) (α:ℝ)
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hd).le,inv_mul_le_iff₀ hd,mul_comm,← dist_eq_norm]
  exact hh.dist_le hx hy

set_option backward.isDefEq.respectTransparency false
theorem valid_of_bounds {C : ℝ≥0} (ho : IsOpen U) (hf : ContDiffOn ℝ 2 f U)
    (hD : ∀ x ∈ U, ‖fderiv ℝ f x‖ ≤ C) (hH : ∀ x ∈ U, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ C)
    (hh : HolderOnWith C α (fderiv ℝ (fderiv ℝ f)) U) :
    ∃ a : Packet U, Valid α f a ∧ ‖a‖ ≤ C := by
  let g (p : WithDiscreteTopology U) := fderiv ℝ f p.ofTopology.val
  let h (p : WithDiscreteTopology U) := fderiv ℝ (fderiv ℝ f) p.ofTopology.val
  let q (p : WithDiscreteTopology (U × U)) :=
    let x := p.ofTopology.1.val
    let y := p.ofTopology.2.val
    (dist x y ^ (α:ℝ))⁻¹ • (fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ f) y)
  have hg : ∀ p, ‖g p‖ ≤ C := fun p => hD _ p.ofTopology.property
  have hh' : ∀ p, ‖h p‖ ≤ C := fun p => hH _ p.ofTopology.property
  have hq : ∀ p, ‖q p‖ ≤ C := by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact qbound (Y:=Lin E (Lin E ℝ)) hh hx hy
  let G := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete g _ hg
  let H := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete h _ hh'
  let Q := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete q _ hq
  refine ⟨(G,H,Q),?_,norm_prod_le_iff.mpr ⟨(BoundedContinuousFunction.norm_le C.coe_nonneg).mpr hg,
    norm_prod_le_iff.mpr ⟨(BoundedContinuousFunction.norm_le C.coe_nonneg).mpr hh',
      (BoundedContinuousFunction.norm_le C.coe_nonneg).mpr hq⟩⟩⟩
  intro x
  have hf' := ho.contDiffOn_iff.mp hf x.property
  exact ⟨(hf'.differentiableAt (by simp)).hasFDerivAt,
    ((hf'.fderiv_right (m:=1) (by norm_num)).differentiableAt_one).hasFDerivAt,fun _ => rfl⟩

theorem valid_of_smooth {K : Set E} (hc : IsCompact K) (hv : Convex ℝ K)
    (hα : α ≤ 1) (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x) :
    ∃ a : Packet (interior K), Valid α f a := by
  have hD (x) (hx : x ∈ K) := (hf x hx).fderiv_right (m:=∞) (by simp)
  have hH : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) K :=
    fun x hx => ((hD x hx).fderiv_right (m:=∞) (by simp)).contDiffWithinAt
  obtain ⟨K₁,h₁⟩ := hc.exists_bound_of_continuousOn
    (show ContinuousOn (fderiv ℝ f) K from fun x hx => (hD x hx).continuousAt.continuousWithinAt)
  obtain ⟨K₂,h₂⟩ := hc.exists_bound_of_continuousOn (f:=fderiv ℝ (fderiv ℝ f)) hH.continuousOn
  obtain ⟨L,hL⟩ := hH.exists_lipschitzOnWith (by simp) hv hc
  have hh := hL.holderOnWith_of_norm_le (M:=K₂.toNNReal)
    (fun x hx => (h₂ x hx).trans (Real.le_coe_toNNReal _)) hα
  let C := max (max K₁.toNNReal K₂.toNNReal) (L+2*K₂.toNNReal)
  have hc₁ : K₁ ≤ (C:ℝ) := (Real.le_coe_toNNReal _).trans
    (NNReal.coe_le_coe.mpr ((le_max_left _ _).trans (le_max_left _ _)))
  have hc₂ : K₂ ≤ (C:ℝ) := (Real.le_coe_toNNReal _).trans
    (NNReal.coe_le_coe.mpr ((le_max_right _ _).trans (le_max_left _ _)))
  obtain ⟨a,ha,_⟩ := valid_of_bounds (C:=C) isOpen_interior
    (show ContDiffOn ℝ 2 f (interior K) from fun x hx =>
      ((hf x (interior_subset hx)).of_le (by simp)).contDiffWithinAt)
    (fun x hx => (h₁ x (interior_subset hx)).trans hc₁)
    (fun x hx => (h₂ x (interior_subset hx)).trans hc₂)
    ((hh.mono interior_subset).mono_const (le_max_right _ _))
  exact ⟨a,ha⟩
end MAKH.CTW.Jets
