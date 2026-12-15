module
public import DiniEndpoint.ABLiftRow

/-! Affine restriction of the coordinate transition at either axis. -/
@[expose] public section
noncomputable section
open Filter Topology Metric Set ContinuousLinearMap
open scoped ContDiff
namespace MAKH.AB.Lift
open OrbitCenter Profile
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {ρ K : ℝ} {G : V × V → V} {b : V → V →L[ℝ] V →L[ℝ] V}
local notation "B" => V →L[ℝ] V →L[ℝ] V
local notation "Z" => V × V

variable {z X Y : V} {C R : ℝ} {u : V → ℝ} {q : V →L[ℝ] ℝ}

theorem affine_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : V) (y : E) (M : E →L[ℝ] V) {P : V → ℝ}
    (hP : ContDiffAt ℝ 2 P x) (v : E) :
    Jet.d2 (fun t => P (x + M (t-y))) y v v = Jet.d2 P x (M v) (M v) := by
  let S := fun t => x + M (t-y)
  have he (t : E) : HasFDerivAt S M t := by
    simpa only [S,Function.comp_apply,id_eq,ContinuousLinearMap.comp_id] using
      ((M.hasFDerivAt.comp t ((hasFDerivAt_id t).sub_const y)).const_add x)
  have h0 : S y = x := by simp [S]
  have hc : ContDiffAt ℝ 2 P (S y) := by rwa [h0]
  have hf : fderiv ℝ (P ∘ S) =ᶠ[𝓝 y] fun z => (fderiv ℝ P (S z)).comp M := by
    filter_upwards [(he y).continuousAt.eventually (hc.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z (he z)).fderiv
  let L := (ContinuousLinearMap.compL ℝ E V ℝ).flip M
  have hd := L.hasFDerivAt.comp y
    (((hc.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt).comp y (he y))
  change fderiv ℝ (fderiv ℝ (P ∘ S)) y v v = _
  rw [hf.fderiv_eq]
  change fderiv ℝ (L ∘ (fderiv ℝ P ∘ S)) y v v = _
  rw [hd.fderiv]
  change Jet.d2 P (S y) (M v) (M v) = _
  rw [h0]

theorem restrict {D : V →L[ℝ] V × V} {p : V × V} {v : V → ℝ}
    (hu : ContDiffAt ℝ 2 (u ∘ G) p)
    (he : (fun a => (u ∘ G) (p+D a)) =ᶠ[𝓝 0] v)
    (X : V) :
    fderiv ℝ (u ∘ G) p (D X) = fderiv ℝ v 0 X ∧
    Jet.d2 (u ∘ G) p (D X) (D X) = Jet.d2 v 0 X X := by
  have h₁ := affine_jet p 0 D hu X
  simp only [sub_zero] at h₁
  have hd : HasFDerivAt (fun a => p+D a) D 0 := D.hasFDerivAt.const_add p
  have ht : HasFDerivAt (fun a => (u ∘ G) (p+D a)) ((fderiv ℝ (u ∘ G) p).comp D) 0 := by
    have h : HasFDerivAt (u ∘ G) (fderiv ℝ (u ∘ G) p) (p+D 0) := by
      simp only [map_zero,add_zero]
      exact (hu.differentiableAt (by simp)).hasFDerivAt
    exact h.comp 0 hd
  exact ⟨DFunLike.congr_fun (ht.congr_of_eventuallyEq he.symm).fderiv.symm X,
    h₁.symm.trans (by rw [Jet.d2,Jet.d2,(he.fderiv (𝕜:=ℝ)).fderiv_eq])⟩

theorem swapJet_bound (hg : RegularChange G ρ K) (hr : 0 < ρ)
    (z X : V) : ‖swapJet G z X‖ ≤ (2*K)*‖z‖*‖X‖ := by
  let A := fderiv ℝ (fderiv ℝ G) 0
  have h : ‖A‖ ≤ K := (hg.2 0 (by simpa using hr)).2.1
  have bound (a d : V × V) : ‖A a d‖ ≤ K*‖a‖*‖d‖ :=
    ((A a).le_opNorm d).trans (mul_le_mul_of_nonneg_right
      ((A.le_opNorm a).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))
  refine (norm_sub_le _ _).trans ((add_le_add (bound (z,0) (0,X)) (bound (0,z) (X,0))).trans ?_)
  simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)]
  exact le_of_eq (by ring)

end MAKH.AB.Lift
