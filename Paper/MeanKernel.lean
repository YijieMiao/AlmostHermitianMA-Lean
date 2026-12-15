module
public import Paper.MeanRadial

@[expose] public section
noncomputable section
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff RealInnerProductSpace
namespace MAKH.BT.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {f : E → ℝ} {R : ℝ}
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000

/-- A smooth, nonnegative, radially symmetric mollifier of mass one. -/
structure Kernel (μ : Measure E) where
  q : ℝ → ℝ
  cont : Continuous q
  nonneg : ∀ s, 0 ≤ q s
  cut : ∀ s, 1 ≤ s → q s = 0
  smooth : ContDiff ℝ ∞ (fun x : E => q ‖x‖)
  mass : (∫ x, q ‖x‖ ∂μ) = 1

omit [Nontrivial E] in
theorem kernel_exists (μ : Measure E) [μ.IsAddHaarMeasure] : Nonempty (Kernel μ) := by
  let b : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let a (x : E) := b (‖x‖^2)
  have hd : ContDiff ℝ ∞ a := b.contDiff.comp (contDiff_norm_sq ℝ)
  have hs (s : ℝ) (hh : 1 ≤ s) : b (s^2) = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sq_nonneg s)]
    change 1/2 ≤ s^2
    nlinarith
  have hc : HasCompactSupport a := HasCompactSupport.intro (isCompact_closedBall (0:E) 1)
    fun x hx => hs ‖x‖ (le_of_not_ge fun h => hx (mem_closedBall_zero_iff.mpr h))
  let A := ∫ x, a x ∂μ
  have ha : 0 < A := integral_pos_of_integrable_nonneg_ne_zero hd.continuous
    (hd.continuous.integrable_of_hasCompactSupport hc) (fun _ => b.nonneg)
    (x:=0) (by simp [a,show b 0 = 1 from b.eventuallyEq_one.eq_of_nhds])
  refine ⟨fun s => b (s^2) / A, (b.continuous.comp (continuous_pow _)).div_const _,
    fun _ => div_nonneg b.nonneg ha.le,fun s hh => by rw [hs s hh,zero_div],
    hd.div_const _,?_⟩
  rw [integral_div]
  exact div_self ha.ne'

namespace Kernel
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : Kernel μ)
    {z : E} {e : ℝ}

def mollify (f : E → F) (e : ℝ) (z : E) :=
  ∫ x, k.q ‖x‖ • f (z - e • x) ∂μ

omit [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem integral_ball (f : E → F) (e : ℝ) (z : E) :
    k.mollify f e z = ∫ x in ball (0:E) 1, k.q ‖x‖ • f (z - e • x) ∂μ := by
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    rw [k.cut _ (le_of_not_gt fun h => hx (mem_ball_zero_iff.mpr h)),zero_smul])).symm

omit [MeasurableSpace E] [Nontrivial E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem shift_mem (he : e ∈ Icc 0 R) {x : E} (hx : x ∈ closedBall (0:E) 1) :
    z - e • x ∈ closedBall z R := by
  rw [mem_closedBall,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,
      Real.norm_of_nonneg he.1]
  exact (mul_le_of_le_one_right he.1 (mem_closedBall_zero_iff.mp hx)).trans he.2

theorem polar (h : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 f x) (he : e ∈ Icc 0 R) :
    k.mollify f e z = ∫ s in Ioo (0:ℝ) 1,
      s ^ (Module.finrank ℝ E - 1) * (k.q s *
        sphereIntegral μ (fun x => f (x + z)) (e*s)) := by
  have hn : ContinuousOn (fun x : E => f (e • x + z)) (closedBall (0:E) 1) := by
    intro x hx
    have hh : e • x + z ∈ closedBall z R := by
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_of_nonneg he.1]
      exact (mul_le_of_le_one_right he.1 (mem_closedBall_zero_iff.mp hx)).trans he.2
    have hh₁ : Continuous (fun y : E => e • y + z) := by fun_prop
    exact ((h _ hh).continuousAt.comp (f:=fun y : E => e • y + z) hh₁.continuousAt).continuousWithinAt
  have hi : IntegrableOn (fun x : E => k.q ‖x‖ * f (e • x + z)) (ball (0:E) 1) μ :=
    ((k.smooth.continuous.continuousOn.mul hn).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hneg : k.mollify f e z = ∫ x, k.q ‖x‖ * f (e • x + z) ∂μ := by
    unfold mollify
    rw [← integral_neg_eq_self]
    simp [add_comm]
  rw [hneg, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=ball (0:E) 1)
      (fun x hx => by rw [k.cut _ (le_of_not_gt fun hh => hx (mem_ball_zero_iff.mpr hh)),zero_mul]),
      TauCeti.setIntegral_ball_zero_eq_integral_Ioo hi]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hu (θ : sphere (0:E) 1) : ‖s • (θ:E)‖ = s := by
    rw [norm_smul,norm_eq_of_mem_sphere θ,mul_one,Real.norm_of_nonneg hs.1.le]
  simp_rw [hu,smul_smul]
  rw [integral_const_mul]
  rfl

theorem monotone (h : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 f x)
    (hp : ∀ x ∈ ball z R, 0 ≤ Δ f x) :
    MonotoneOn (fun e => k.mollify f e z) (Icc 0 R) := by
  intro a ha b hb hab
  change k.mollify f a z ≤ k.mollify f b z
  rw [k.polar h ha,k.polar h hb]
  have mem (d) (hd : d ∈ Icc 0 R) (s) (hs : s ∈ Icc (0:ℝ) 1) : d*s ∈ Icc 0 R :=
    ⟨mul_nonneg hd.1 hs.1,(mul_le_of_le_one_right hd.1 hs.2).trans hd.2⟩
  have hi (d) (hd : d ∈ Icc 0 R) : IntegrableOn (fun s =>
      s ^ (Module.finrank ℝ E - 1) * (k.q s *
        sphereIntegral μ (fun x => f (x + z)) (d*s))) (Ioo 0 1) := by
    have hc : ContinuousOn (fun x => f (x+z)) (closedBall (0:E) R) :=
      fun x hx => ((h _ (by simpa [mem_closedBall,dist_eq_norm] using hx)).continuousAt.comp
        (continuous_id.add continuous_const).continuousAt).continuousWithinAt
    exact (((continuous_pow _).continuousOn.mul (k.cont.continuousOn.mul
      (hc.integral_toSphere_smul.comp (continuous_const.mul continuous_id).continuousOn
        (mem d hd)))).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  apply integral_mono_ae (hi a ha) (hi b hb)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (sphere_mono h hp (mem a ha s (Ioo_subset_Icc_self hs)) (mem b hb s (Ioo_subset_Icc_self hs))
      (mul_le_mul_of_nonneg_right hab hs.1.le)) (k.nonneg s)) (pow_nonneg hs.1.le _)

end Kernel
end MAKH.BT.Radial
