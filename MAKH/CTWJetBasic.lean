module
public import MAKH.CTWRealLimit
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Holder

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Classical
namespace MAKH.CTW.Jets
open MAKH.AH MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {α : ℝ≥0} {f g : E → ℝ}

set_option maxHeartbeats 1400000

abbrev Field (S Y : Type*) [NormedAddCommGroup Y] := WithDiscreteTopology S →ᵇ Y

abbrev Lin (V Y : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] := V →L[ℝ] Y

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

local instance (priority := high) : DistribSMul ℝ (Lin E (Lin E ℝ)) :=
  (inferInstance : NormedSpace ℝ (Lin E (Lin E ℝ))).toModule.toDistribMulAction.toDistribSMul

local instance (priority := high) : NormSMulClass ℝ (Lin E (Lin E ℝ)) :=
  NormedSpace.toNormSMulClass

abbrev Packet (U : Set E) :=
  Field U (Lin E ℝ) × Field U (Lin E (Lin E ℝ)) × Field (U × U) (Lin E (Lin E ℝ))

def get {S Y : Type*} [NormedAddCommGroup Y] (a : Field S Y) (x : S) :=
  a (WithTopology.toTopology ⊥ x)

def Valid (α : ℝ≥0) (f : E → ℝ) (a : Packet U) : Prop :=
  ∀ x : U, HasFDerivAt f (get a.1 x) x.val ∧
    HasFDerivAt (fderiv ℝ f) (get a.2.1 x) x.val ∧
      ∀ y : U, get a.2.2 (x,y) =
        (dist x.val y.val ^ (α:ℝ))⁻¹ • (get a.2.1 x - get a.2.1 y)

variable {a b : Packet U}

theorem Valid.unique (ha : Valid α f a) (hb : Valid α f b) : a = b := by
  have h (x : U) := (ha x).2.1.unique (hb x).2.1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply BoundedContinuousFunction.ext
    rintro ⟨x⟩
    exact (ha x).1.unique (hb x).1
  · apply BoundedContinuousFunction.ext
    rintro ⟨x⟩
    exact h x
  apply BoundedContinuousFunction.ext
  rintro ⟨x,y⟩
  exact ((ha x).2.2 y).trans (by rw [h x,h y]; exact ((hb x).2.2 y).symm)

theorem Valid.add (ho : IsOpen U) (ha : Valid α f a) (hb : Valid α g b) :
    Valid α (f+g) (a+b) := by
  intro x
  refine ⟨(ha x).1.add (hb x).1,?_,?_⟩
  · apply ((ha x).2.1.add (hb x).2.1).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds x.property] with y hy
    exact fderiv_add (ha ⟨y,hy⟩).1.differentiableAt (hb ⟨y,hy⟩).1.differentiableAt
  intro y
  change get a.2.2 (x,y) + get b.2.2 (x,y) = (dist x.val y.val ^ (α:ℝ))⁻¹ •
    ((get a.2.1 x + get b.2.1 x) - (get a.2.1 y + get b.2.1 y))
  rw [(ha x).2.2 y,(hb x).2.2 y,add_sub_add_comm,smul_add]

theorem Valid.smul (r : ℝ) (ha : Valid α f a) : Valid α (r • f) (r • a) := by
  intro x
  refine ⟨(ha x).1.const_smul r,?_,?_⟩
  · rw [fderiv_const_smul_field]
    exact (ha x).2.1.const_smul r
  intro y
  change r • get a.2.2 (x,y) = (dist x.val y.val ^ (α:ℝ))⁻¹ • (r • get a.2.1 x - r • get a.2.1 y)
  rw [(ha x).2.2 y,← smul_sub,smul_comm]

theorem Valid.zero : Valid (U:=U) α (0:E → ℝ) 0 := by
  intro x
  simp [get]
  exact ⟨hasFDerivAt_const _ _,hasFDerivAt_const _ _⟩

theorem Valid.holder (ha : Valid α f a) :
    HolderOnWith ‖a‖₊ α (fderiv ℝ (fderiv ℝ f)) U := by
  apply HolderOnWith.of_dist_le
  intro x hx y hy
  by_cases he : x = y
  · rw [he,dist_self]; positivity
  have hd := Real.rpow_pos_of_pos (dist_pos.mpr he) (α:ℝ)
  rw [dist_eq_norm,(ha ⟨x,hx⟩).2.1.fderiv,(ha ⟨y,hy⟩).2.1.fderiv,
    coe_nnNorm,mul_comm,← inv_mul_le_iff₀ hd,
    ← Real.norm_of_nonneg (inv_pos.mpr hd).le,← norm_smul (β:=Lin E (Lin E ℝ)),← (ha ⟨x,hx⟩).2.2 ⟨y,hy⟩]
  exact (a.2.2.norm_coe_le_norm _).trans ((norm_snd_le _).trans (norm_snd_le a))

theorem Valid.regular (ho : IsOpen U) (hα : 0 < α) (ha : Valid α f a) :
    ContDiffOn ℝ 2 f U := by
  have hh : ContDiffOn ℝ 1 (fderiv ℝ f) U := by
    rw [show (1:WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    exact ⟨fun x hx => (ha ⟨x,hx⟩).2.1.differentiableAt.differentiableWithinAt,
      by simp,contDiffOn_zero.mpr (ha.holder.continuousOn hα)⟩
  rw [show (2:WithTop ℕ∞) = 1+1 by norm_num,contDiffOn_succ_iff_fderiv_of_isOpen ho]
  exact ⟨fun x hx => (ha ⟨x,hx⟩).1.differentiableAt.differentiableWithinAt,by simp,hh⟩
end MAKH.CTW.Jets
