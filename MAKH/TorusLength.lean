module

public import MAKH.TorusComplex
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-! The quotient distance agrees with the intrinsic distance obtained by
integrating the speed in the flat metric. The lower bound works for arbitrary
curves with continuous speed and a derivative in each centered chart.
No lift of a whole curve is assumed. -/

noncomputable section
open Set Filter Metric Topology MeasureTheory
open scoped ContDiff Manifold
namespace MAKH.Flat
variable {n : ℕ}

def eucl (n : ℕ) : Cover n →L[ℝ] EuclideanSpace ℝ (Fin n × Bool) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n × Bool => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => (√2 : ℝ) •
      (if k.2 then (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (component k.1)
        else (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (component k.1)))

theorem eucl_length (X : Cover n) : ‖eucl n X‖ = flatLength X := by
  rw [length_formula,EuclideanSpace.norm_eq,Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  change ‖√2 * (X i).2‖ ^ 2 + ‖√2 * (X i).1‖ ^ 2 = _
  simp only [Real.norm_eq_abs,sq_abs,mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem flatDist_continuous (p : Torus n) : Continuous (fun q => flatDist q p) := by
  unfold flatDist
  fun_prop

theorem flatDist_self (p : Torus n) : flatDist p p = 0 := by
  simp [flatDist]

theorem flatDist_triangle (p q r : Torus n) :
    flatDist p r ≤ flatDist p q + flatDist q r := by
  obtain ⟨X,hX,hx⟩ := (flatDist_isLeast p q).1
  obtain ⟨Y,hY,hy⟩ := (flatDist_isLeast q r).1
  change project X = p - q at hX
  change project Y = q - r at hY
  refine le_trans (b := flatLength (X+Y)) ((flatDist_isLeast p r).2 ⟨X+Y,?_,rfl⟩) ?_
  · change project (X+Y) = p-r
    rw [project_add,hX,hY,sub_add_sub_cancel]
  · rw [← hx,← hy,←eucl_length,←eucl_length,←eucl_length,map_add]
    exact norm_add_le _ _

def pathVelocity (γ : ℝ → Torus n) (x : ℝ) :=
  deriv (fun t => sectionVec (γ t - γ x)) x

def speed (γ : ℝ → Torus n) (x : ℝ) := flatLength (pathVelocity γ x)

def pathLength (γ : ℝ → Torus n) : ℝ := ∫ t in (0:ℝ)..1, speed γ t

theorem flatDist_le_pathLength (γ : ℝ → Torus n) (hc : Continuous γ)
    (hd : ∀ x, DifferentiableAt ℝ (fun t => sectionVec (γ t - γ x)) x)
    (hv : Continuous (speed γ)) : flatDist (γ 1) (γ 0) ≤ pathLength γ := by
  let F := fun t => flatDist (γ t) (γ 0)
  let B := fun x => ∫ t in (0:ℝ)..x, speed γ t
  have hB (x : ℝ) : HasDerivAt B (speed γ x) x :=
    intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable _ _)
      hv.stronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
  refine image_le_of_liminf_slope_right_le_deriv_boundary
    (f := F) (B := B) (B' := speed γ)
    ((flatDist_continuous _).comp hc).continuousOn
    (by simp [F,B,flatDist_self]) (continuous_iff_continuousAt.mpr
      (fun x => (hB x).continuousAt)).continuousOn
    (fun x _ => (hB x).hasDerivWithinAt) ?_ (right_mem_Icc.mpr zero_le_one)
  intro x _ r hr
  let v := fun t => sectionVec (γ t - γ x)
  have hvx : v x = 0 := by simp [v,section_zero]
  have hs : Tendsto (fun t => ‖eucl n (slope v x t)‖) (𝓝[>] x) (𝓝 (speed γ x)) := by
    unfold speed
    rw [←eucl_length]
    exact (((eucl n).continuous.tendsto _).comp
      ((hd x).hasDerivAt.tendsto_slope.mono_left (nhdsGT_le_nhdsNE _))).norm
  apply Eventually.frequently
  filter_upwards [hs.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with t ht htx
  have hp : 0 < t-x := sub_pos.mpr (show x < t from htx)
  have hlow : flatDist (γ t) (γ x) ≤ flatLength (v t) :=
    (flatDist_isLeast _ _).2 ⟨v t,project_section _,rfl⟩
  have hf : F t - F x ≤ flatLength (v t) :=
    (sub_le_iff_le_add.mpr (flatDist_triangle _ _ _)).trans hlow
  refine lt_of_le_of_lt ?_ ht
  rw [slope_def_field,div_eq_inv_mul,slope_def_module,hvx,sub_zero,map_smul,norm_smul,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),eucl_length]
  exact mul_le_mul_of_nonneg_left hf (inv_pos.mpr hp).le


theorem curve_chart_iff (γ : ℝ → Torus n) (x : ℝ) {k : WithTop ℕ∞} :
    ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Cover n) k γ x ↔
      ContinuousAt γ x ∧ ContDiffAt ℝ k (fun t => sectionVec (γ t - γ x)) x := by
  rw [contMDiffAt_iff]
  simp [extChartAt,contDiffWithinAt_univ]
  intro _
  rfl

theorem smooth_speed (γ : ℝ → Torus n) (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Cover n) 1 γ) :
    Continuous (speed γ) := by
  rw [continuous_iff_continuousAt]
  intro x
  let v := fun t => sectionVec (γ t - γ x)
  have hdx : ContDiffAt ℝ 1 v x := ((curve_chart_iff _ _).mp (hc x)).2
  have he : pathVelocity γ =ᶠ[𝓝 x] deriv v := by
    filter_upwards [hc.continuous.continuousAt (x := x) (ball_mem_nhds (γ x)
      (by norm_num : (0:ℝ) < 1/4))] with t ht
    have hs : v =ᶠ[𝓝 t] (fun u => v t + sectionVec (γ u - γ t)) := by
      let w := fun u => sectionVec (γ u - γ t)
      have hw : ContinuousAt w t := ((curve_chart_iff _ _).mp (hc t)).2.continuousAt
      have hz : w t = 0 := by simp [w,section_zero]
      have hm : γ t + project (w t) ∈ ball (γ x) (1/4) := by simpa [hz] using ht
      filter_upwards [(transition_translation _ _ hm).comp_tendsto hw] with u hu
      simpa [w,v,hz,project_section,section_zero] using hu
    rw [hs.deriv_eq,deriv_const_add]
    rfl
  have hdc : ContinuousAt (deriv v) x := (hdx.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hpc : ContinuousAt (pathVelocity γ) x := hdc.congr he.symm
  unfold speed
  simp_rw [← eucl_length]
  exact ((eucl n).continuous.continuousAt.comp hpc).norm

def line (p : Torus n) (X : Cover n) (t : ℝ) := p + project (t • X)

theorem line_chart (p : Torus n) (X : Cover n) (x : ℝ) :
    (fun t => sectionVec (line p X t - line p X x)) =ᶠ[𝓝 x] (fun t => (t-x) • X) := by
  have hc : Continuous (fun t : ℝ => (t-x) • X) := by fun_prop
  filter_upwards [hc.continuousAt (x := x) (ball_mem_nhds ((x-x) • X)
    (by norm_num : (0:ℝ) < 1/2))] with t ht
  simp only [Set.mem_preimage,mem_ball,sub_self,zero_smul,dist_zero_right] at ht
  rw [line,line,add_sub_add_left_eq_sub,←project_sub,←sub_smul,section_project ht]

theorem line_smooth (p : Torus n) (X : Cover n) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Cover n) ∞ (line p X) := by
  intro x
  rw [curve_chart_iff]
  refine ⟨(continuous_const.add (project_lipschitz.continuous.comp
    (continuous_id.smul continuous_const))).continuousAt,?_⟩
  exact ((contDiffAt_id.sub contDiffAt_const).smul contDiffAt_const).congr_of_eventuallyEq
    (line_chart p X x)

theorem line_length (p : Torus n) (X : Cover n) :
    pathLength (line p X) = flatLength X := by
  have h (x : ℝ) : pathVelocity (line p X) x = X := by
    rw [pathVelocity,(line_chart p X x).deriv_eq]
    simpa using (((hasDerivAt_id' x).sub_const x).smul_const X).deriv
  simp [pathLength,speed,h]

theorem distance_isLeast_length (p q : Torus n) :
    IsLeast (pathLength '' {γ : ℝ → Torus n |
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Cover n) 1 γ ∧ γ 0 = q ∧ γ 1 = p}) (flatDist p q) := by
  obtain ⟨X,hX,hx⟩ := (flatDist_isLeast p q).1
  change project X = p-q at hX
  refine ⟨⟨line q X,⟨(line_smooth _ _).of_le (by simp),by simp [line],
    by simp [line,hX]⟩,(line_length q X).trans hx⟩,?_⟩
  rintro _ ⟨γ,⟨hg,rfl,rfl⟩,rfl⟩
  exact flatDist_le_pathLength γ hg.continuous
    (fun x => ((curve_chart_iff _ _).mp (hg x)).2.differentiableAt (by simp))
    (smooth_speed γ hg)

end MAKH.Flat
