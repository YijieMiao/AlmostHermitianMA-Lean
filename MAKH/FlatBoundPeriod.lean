module

public import MAKH.TorusLength
public import MAKH.TorusNorms
public import MAKH.JetTaylor

@[expose] public section
noncomputable section
open Set Filter Metric Topology
open scoped ContDiff Manifold
namespace MAKH.Flat

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : Torus n → ℝ}
set_option maxHeartbeats 1200000

/-- An arbitrary choice of linear coordinates on the universal cover
is Lipschitz for the quotient Riemannian distance. -/
theorem flatDist_cover_le (e : V ≃L[ℝ] Cover n) (x y : V) :
    flatDist (project (e x)) (project (e y)) ≤
      ‖(eucl n).comp e.toContinuousLinearMap‖ * ‖x-y‖ := by
  have h : flatDist (project (e x)) (project (e y)) ≤ flatLength (e (x-y)) :=
    (flatDist_isLeast _ _).2 ⟨e (x-y),by rw [mem_ofPred_eq,map_sub,project_sub],rfl⟩
  rw [← eucl_length] at h
  exact h.trans (((eucl n).comp e.toContinuousLinearMap).le_opNorm _)

theorem section_bound_flat (q : Torus n) : ‖sectionVec q‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i =>
    (norm_rep2_le _).trans (by norm_num)

/-- A periodic continuous quantity attains its supremum over the
noncompact universal cover, even in dimension zero. -/
theorem periodic_greatest (e : V ≃L[ℝ] Cover n) {g : V → ℝ} (hg : Continuous g)
    (hp : ∀ x y, project (e x) = project (e y) → g x = g y) :
    ∃ c, IsGreatest (range g) c := by
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:Cover n) 1).exists_isMaxOn
    ⟨0,mem_closedBall_self zero_le_one⟩ (hg.comp e.symm.continuous).continuousOn
  refine ⟨g (e.symm w),⟨_,rfl⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  let y := sectionVec (project (e x))
  have hy : y ∈ closedBall 0 1 := mem_closedBall_zero_iff.mpr (section_bound_flat _)
  rw [hp x (e.symm y) (by simp [y])]
  exact hw hy

theorem lift_smooth_flat (e : V ≃L[ℝ] Cover n)
    (hφ : ContMDiff 𝓘(ℝ,Cover n) 𝓘(ℝ) ∞ φ) :
    ContDiff ℝ ∞ (φ ∘ project ∘ e) :=
  ((smooth_cover _).mp hφ).comp e.contDiff

/-- Translated lifts agree on the entire model vector space, hence
their second jets at zero agree. -/
theorem lift_d2_periodic (e : V ≃L[ℝ] Cover n) (φ : Torus n → ℝ)
    (x y : V) (he : project (e x) = project (e y)) :
    Jet.d2 (φ ∘ project ∘ e) x = Jet.d2 (φ ∘ project ∘ e) y := by
  let u := φ ∘ project ∘ e
  have ht (p : V) : Jet.d2 (fun z => u (p+z)) 0 = Jet.d2 u p := by
    have hd : fderiv ℝ (fun z => u (p + z)) = fun z => fderiv ℝ u (p+z) :=
      funext fun _ => fderiv_comp_add_left p
    rw [Jet.d2,hd,fderiv_comp_add_left,add_zero]
    rfl
  have hh : (fun z => u (x+z)) = (fun z => u (y+z)) := by
    funext z
    simp only [u,Function.comp_apply,map_add,project_add,he]
  exact (ht x).symm.trans ((congrArg (fun f => Jet.d2 f 0) hh).trans (ht y))

theorem lift_d2_greatest (e : V ≃L[ℝ] Cover n)
    (hφ : ContMDiff 𝓘(ℝ,Cover n) 𝓘(ℝ) ∞ φ) :
    ∃ H : ℝ, 0 ≤ H ∧ IsGreatest (range (fun z => ‖Jet.d2 (φ ∘ project ∘ e) z‖)) H := by
  have hs := lift_smooth_flat e hφ
  have hd : ContDiff ℝ ∞ (Jet.d2 (φ ∘ project ∘ e)) :=
    (hs.fderiv_right (m:=∞) (by simp)).fderiv_right (by simp)
  obtain ⟨H,hH⟩ := periodic_greatest e hd.continuous.norm
    (fun x y h => congrArg norm (lift_d2_periodic e φ x y h))
  obtain ⟨z,hz⟩ := hH.1
  refine ⟨H,?_,hH⟩
  rw [← hz]
  exact norm_nonneg _
end MAKH.Flat
