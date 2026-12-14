module

public import MAKH.TwoPointCutoff
public import MAKH.TwoPointVolume
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
local notation "μ₀" => riemannianVolume I₀ M

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) 1 E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

private theorem majorize {A L B K r a f b h : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (hB : 0 ≤ B) (hK : 0 ≤ K) (hr : 0 < r) (hr' : r ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : 2*f ≤ b+L*B) (hh : -h ≤ K/r*L) :
    a*(A+f) - (a*b+h)/2 ≤ (A+L*B+K*L)/r := by
  rw [le_div_iff₀ hr]
  have h : a*(A+f) - (a*b+h)/2 ≤ A+L*B+K/r*L := by
    linarith only [mul_le_mul_of_nonneg_left hf ha,hh,mul_nonneg (div_nonneg hK hr.le) hL,
      mul_le_mul_of_nonneg_left ha' (show 0 ≤ 2*A+L*B by positivity),mul_nonneg hL hB]
  apply (mul_le_mul_of_nonneg_right h hr.le).trans
  rw [add_mul,show K/r*L*r = K*L by field_simp]
  exact add_le_add (mul_le_of_le_one_right (by positivity) hr') le_rfl

set_option maxHeartbeats 1000000 in
theorem cutoff_flux {A L B K r : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (x : M) (hr : 0 < r) (hr' : r ≤ 1)
    {u f ζ : M → ℝ} (hu : ContMDiff I₀ 𝓘(ℝ) 2 u) (hf : Continuous f)
    (hp : ∀ y, 0 ≤ A + f y) (hw : ∀ y, ‖mgradient I₀ u y‖ ≤ L)
    (he : ∀ y, 2*f y ≤ laplaceBeltrami I₀ u y + L*B)
    (hζ : ContMDiff I₀ 𝓘(ℝ) ∞ ζ) (hb : ∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1)
    (h₁ : ∀ y ∈ ball x r, ζ y = 1) (h₂ : ∀ y, ‖mgradient I₀ ζ y‖ ≤ K/r)
    (hz : ∀ y ∉ ball x (2*r), ζ y = 0 ∧ mgradient I₀ ζ y = 0) :
    (∫ y in ball x r, A+f y ∂μ₀) ≤ (μ₀).real (ball x (2*r))*((A+L*B+K*L)/r) := by
  let P (y : M) := ζ y * (A+f y)
  let Q (y : M) := ζ y * laplaceBeltrami I₀ u y
  let T (y : M) := inner ℝ (mgradient I₀ ζ y) (mgradient I₀ u y)
  have hi : Integrable P μ₀ := (hζ.continuous.mul (continuous_const.add hf)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have hj : Integrable Q μ₀ := (hζ.continuous.mul (continuous_laplaceBeltrami hu)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ht : Continuous T := by
    have : IsManifold I₀ (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
    have hu' := contMDiff_mgradient (n:=1) (by rwa [one_add_one_eq_two] : ContMDiff I₀ 𝓘(ℝ) (1+1) u)
    have hζ' := contMDiff_mgradient (n:=1) (hζ.of_le (by simp))
    exact Continuous.inner_bundle (F:=E) (E:=fun x : M => TangentSpace I₀ x)
      (b:=id) hζ'.continuous hu'.continuous
  have ht' : Integrable T μ₀ := ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hq : (∫ y, Q y ∂μ₀) = -∫ y, T y ∂μ₀ :=
    integral_mul_laplaceBeltrami (hζ.of_le (by simp)) (HasCompactSupport.of_compactSpace _) hu
  have hsum : (∫ y, P y - (Q y + T y)/2 ∂μ₀) = ∫ y, P y ∂μ₀ := by
    erw [integral_sub hi ((hj.add ht').div_const 2),integral_div,integral_add hj ht',hq]
    ring
  have hle : (∫ y in ball x r, A+f y ∂μ₀) ≤ ∫ y, P y ∂μ₀ := by
    have hsub : (∫ y in ball x r, A+f y ∂μ₀) = ∫ y in ball x r, P y ∂μ₀ := by
      refine setIntegral_congr_fun measurableSet_ball (fun y hy => ?_)
      simp [P,h₁ y hy]
    rw [hsub]
    exact setIntegral_le_integral hi (Eventually.of_forall (fun y => mul_nonneg (hb y).1 (hp y)))
  apply hle.trans
  rw [← hsum]
  let D := (A+L*B+K*L)/r
  have hc : Integrable ((ball x (2*r)).indicator (fun _ => D)) μ₀ :=
    (integrable_const D).indicator measurableSet_ball
  have hbound : (∫ y, P y - (Q y + T y)/2 ∂μ₀) ≤
      ∫ y, (ball x (2*r)).indicator (fun _ => D) y ∂μ₀ := by
    refine integral_mono (hi.sub ((hj.add ht').div_const 2)) hc ?_
    intro y
    by_cases hy : y ∈ ball x (2*r)
    · rw [indicator_of_mem hy]
      apply majorize hA hL hB hK hr hr' (hb y).1 (hb y).2 (he y)
      exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (h₂ y) (hw y) (norm_nonneg _) (by positivity)))
    · rw [indicator_of_notMem hy]
      change P y - (Q y + T y)/2 ≤ 0
      have h₀ : T y = 0 := by unfold T; rw [(hz y hy).2,inner_zero_left]
      rw [show P y = 0 by unfold P; rw [(hz y hy).1,zero_mul],
        show Q y = 0 by unfold Q; rw [(hz y hy).1,zero_mul],h₀]
      norm_num
  rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul] at hbound
  exact hbound

end MAKH.TwoPoint


