module

public import MAKH.EKMollify
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Comparison
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
namespace MAKH.ViscInterior
open Set Metric Filter Topology InnerProductSpace TauCeti MeasureTheory
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] {r : ℝ}

/-- The difference between harmonic replacement at the origin and evaluation
at the origin is a bounded linear functional on the closed ball. -/
theorem mean_defect (hr : 0 < r) :
    ∃ D : C(↥(closedBall (0:V) r),ℝ) →L[ℝ] ℝ,
    ∀ (w : V → ℝ) (hc : ContinuousOn w (closedBall 0 r)),
      (∀ (h : V → ℝ), HarmonicOnNhd h (ball 0 r) →
        ∀ x ∈ ball (0:V) r, ¬ IsLocalMax (w - h) x) →
      0 < D ⟨_,continuousOn_iff_continuous_domRestrict.mp hc⟩ := by
  classical
  let K := closedBall (0:V) r
  let z : K := ⟨0,mem_closedBall_self hr.le⟩
  have hK := isCompact_closedBall (0:V) r
  have he (g : C(↥K,ℝ)) :
      ∃ h : V → ℝ, HarmonicOnNhd h (ball 0 r) ∧ ContinuousOn h K ∧
      ∀ (y : V) (hy : y ∈ sphere 0 r), h y = g ⟨y,sphere_subset_closedBall hy⟩ := by
    let f := fun y : V => if hy : y ∈ K then g ⟨y,hy⟩ else 0
    have hf : ContinuousOn f K := continuousOn_iff_continuous_domRestrict.mpr (by
      have : K.domRestrict f = ⇑g := by funext x; simp [domRestrict,f,x.property]
      rw [this]
      exact g.continuous)
    obtain ⟨h,hh,hc,hb⟩ := exists_harmonicOnNhd_ball_continuousOn_closedBall_eqOn_sphere
      (hf.mono sphere_subset_closedBall)
    refine ⟨h,hh,hc,fun y hy => ?_⟩
    rw [hb hy]
    exact dite_eq_left (show y ∈ K from sphere_subset_closedBall hy)
  choose H hH hc hb using he
  have hu (g : C(↥K,ℝ)) {h : V → ℝ} (hh : HarmonicOnNhd h (ball 0 r))
      (hcont : ContinuousOn h K)
      (hbd : ∀ y (hy : y ∈ sphere (0:V) r), h y = g ⟨y,sphere_subset_closedBall hy⟩) :
      H g 0 = h 0 := by
    apply eqOn_of_harmonicOnNhd_of_eqOn_frontier hK (hc g) hcont
      (by rw [interior_closedBall _ hr.ne'];exact hH g)
      (by rw [interior_closedBall _ hr.ne'];exact hh) _ (mem_closedBall_self hr.le)
    intro y hy
    rw [frontier_closedBall _ hr.ne'] at hy
    rw [hb g y hy,hbd y hy]
  let A : C(↥K,ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun g => H g 0
    map_add' := by
      intro g g'
      exact hu _ ((hH g).add (hH g')) ((hc g).add (hc g'))
        (fun y hy => by simp only [Pi.add_apply,hb g y hy,hb g' y hy,ContinuousMap.add_apply])
    map_smul' := by
      intro c g
      exact hu _ ((hH g).const_smul (c:=c)) ((hc g).const_smul c)
        (fun y hy => by simp only [Pi.smul_apply,hb g y hy,ContinuousMap.smul_apply]) }
  have ha (g : C(↥K,ℝ)) : ‖A g‖ ≤ 1 * ‖g‖ := by
    rw [one_mul,Real.norm_eq_abs]
    apply abs_le_of_harmonicOnNhd_of_abs_le_frontier hK (hc g)
      (by rw [interior_closedBall _ hr.ne'];exact hH g) _ (mem_closedBall_self hr.le)
    intro y hy
    rw [frontier_closedBall _ hr.ne'] at hy
    rw [hb g y hy,←Real.norm_eq_abs]
    exact g.norm_coe_le_norm _
  refine ⟨A.mkContinuous 1 ha - ContinuousMap.evalCLM ℝ z,?_⟩
  intro w hw hs
  let g : C(↥K,ℝ) := ⟨_,continuousOn_iff_continuous_domRestrict.mp hw⟩
  change 0 < H g 0 - w 0
  obtain ⟨y,hy,hm⟩ := hK.exists_isMaxOn (nonempty_closedBall.mpr hr.le) (hw.sub (hc g))
  have hbd : y ∈ sphere (0:V) r :=
    mem_sphere.mpr ((mem_closedBall.mp hy).eq_or_lt.resolve_right (fun hl =>
      hs _ (hH g) _ (mem_ball.mpr hl) (hm.isLocalMax (closedBall_mem_nhds_of_mem
        (mem_ball.mpr hl)))))
  have ht : (w-H g) y = 0 := by rw [Pi.sub_apply,hb g y hbd]; exact sub_self _
  have hlt : (w-H g) 0 < (w-H g) y := by
    apply lt_of_le_of_ne (hm (mem_closedBall_self hr.le))
    intro heq
    apply hs _ (hH g) _ (mem_ball_self hr)
    filter_upwards [closedBall_mem_nhds (0:V) hr] with x hx
    exact (hm hx).trans_eq heq.symm
  exact sub_pos.mpr (sub_neg.mp (hlt.trans_eq ht))

end MAKH.ViscInterior
