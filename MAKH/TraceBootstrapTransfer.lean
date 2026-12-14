module

public import MAKH.TraceBootstrapIsometry
public import MAKH.CTWRealBoot
public import TauCeti.Topology.MetricSpace.Holder

@[expose] public section

noncomputable section
open Metric Set Filter Topology
open scoped ContDiff NNReal RealInnerProductSpace
namespace MAKH.TraceBootstrap
open MAKH.Boot

variable {V W : Type}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 2400000

private theorem changeSmooth {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (L : X →L[ℝ] Y) : ContDiff ℝ ∞ L := L.contDiff

/-- A first-step difference quotient estimate in one Euclidean model
gives smoothness in every linearly isometric model. -/
theorem smooth_by_transfer (T : W ≃ₗᵢ[ℝ] V)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) (hfirst : FirstStep W α)
    {U : Set V} (ho : IsOpen U) (u : V → ℝ) (G : Data V V → ℝ)
    (hu : ContDiffOn ℝ 2 u U) (hH : LocalHolder α U (fderiv ℝ (fderiv ℝ u)))
    (hz : ∀ x ∈ U, G (state id u x) = 0)
    (hs : ∀ x ∈ U, ContDiffAt ℝ ∞ G (state id u x))
    (he : ∀ x ∈ U, Elliptic G (state id u x)) : ContDiffOn ℝ ∞ u U := by
  let Y := T ⁻¹' U
  have hY : IsOpen Y := ho.preimage T.continuous
  let w := u ∘ T
  let F := G ∘ changeState T
  have hw : ContDiffOn ℝ 2 w Y := hu.comp T.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hD (x) (hx : x ∈ Y) := ho.contDiffOn_iff.mp hu (show T x ∈ U from hx)
  have hh : LocalHolder α Y (fderiv ℝ (fderiv ℝ w)) := by
    intro x hx
    obtain ⟨s,hs₀,K,hk⟩ := hH (T x) hx
    refine ⟨Y ∩ (T ⁻¹' s),inter_mem (hY.mem_nhds hx) (T.continuousAt.preimage_mem_nhds hs₀),
      K,HolderOnWith.of_dist_le ?_⟩
    intro y hy z hz'
    have h := hk.dist_le (show T y ∈ s from hy.2) (show T z ∈ s from hz'.2)
    rw [T.isometry.dist_eq] at h
    refine (dist_eq_norm (Jet.d2 w y) (Jet.d2 w z)).trans_le ?_
    rw [show w = u ∘ T from rfl,ViscIsometry.norm_d2_sub_comp T (hD y hy.1) (hD z hz'.1)]
    exact (dist_eq_norm (Jet.d2 u (T y)) (Jet.d2 u (T z))).symm.trans_le h
  have hstate (x) (hx : x ∈ Y) :
      changeState T (state T w x) = state id u (T x) := change_state T (hD x hx)
  have hG (x) (hx : x ∈ Y) :
      ContDiffAt ℝ ∞ G (changeState T (state T w x)) := by
    rw [hstate x hx]
    exact hs _ hx
  have hsm : ContDiffOn ℝ ∞ w Y := by
    refine smooth_of_first hα hα₁ hfirst hY T w F T.contDiff.contDiffOn hw hh ?_ ?_ ?_
    · intro x hx
      rw [show F = G ∘ changeState T from rfl,Function.comp_apply,hstate x hx]
      exact hz _ hx
    · intro x hx
      exact (hG x hx).comp _ (changeSmooth (X:=Data W V) (Y:=Data V V) (changeState T)).contDiffAt
    · intro x hx
      apply change_elliptic T (hG x hx)
      rw [hstate x hx]
      exact he _ hx
  have him : MapsTo T.symm U Y := fun x hx ↦ show T (T.symm x) ∈ U by simpa using hx
  have hresult := hsm.comp T.symm.contDiff.contDiffOn him
  simpa only [w,Function.comp_assoc, T.self_comp_symm,Function.comp_id] using hresult

end MAKH.TraceBootstrap
