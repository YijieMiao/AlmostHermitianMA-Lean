module

public import MAKH.MollifyData
public import MAKH.TwoPointLocal
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)


theorem mgradient_norm_le (f : M → ℝ) (x : M) :
    ‖mgradient I₀ f x‖ ≤ ‖mfderiv I₀ 𝓘(ℝ) f x‖ := by
  rw [norm_mgradient_eq_norm_mvfderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (mfderiv I₀ 𝓘(ℝ) f x))
  intro X
  have h := (mfderiv I₀ 𝓘(ℝ) f x).le_opNorm X
  rw [norm_tangentSpace_vectorSpace] at h
  exact h

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M]

theorem smooth_cutoffs (hd : Mollify.ChartDistance E M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : M, ∀ r : ℝ, 0 < r → ∃ ζ : M → ℝ,
      ContMDiff I₀ 𝓘(ℝ) ∞ ζ ∧ (∀ y, 0 ≤ ζ y ∧ ζ y ≤ 1) ∧
      (∀ y ∈ ball x r, ζ y = 1) ∧ (∀ y, ‖mgradient I₀ ζ y‖ ≤ K/r) ∧
      ∀ y ∉ ball x (2*r), ζ y = 0 ∧ mgradient I₀ ζ y = 0 := by
  let b : ContDiffBump (0:ℝ) := ⟨5/4,7/4,by norm_num,by norm_num⟩
  have hb : ContDiff ℝ ∞ (b : ℝ → ℝ) := b.contDiff
  obtain ⟨C,hC⟩ := (b.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv (by simp))
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hbL : LipschitzWith ⟨C,hc⟩ (b : ℝ → ℝ) :=
    lipschitzWith_of_nnNorm_fderiv_le (hb.differentiable (by simp)) (fun x => hC x)
  obtain ⟨A,hA,ha⟩ := Local.riemannian_holder_approximation hd
    (diam_nonneg (s:=univ (α:=M))) zero_le_one zero_lt_one le_rfl
  obtain ⟨G,hG,hg⟩ := Local.gradient_from_lipschitz hd
  refine ⟨C*A*G,by positivity,?_⟩
  intro x r hr
  obtain ⟨F,_,hf⟩ := ha (fun y => dist y x)
    (fun y => by rw [abs_of_nonneg dist_nonneg]
                 exact dist_le_diam_of_mem isBounded_of_compactSpace (mem_univ y) (mem_univ x))
    (fun y z => by simpa using abs_dist_sub_le y z x)
  obtain ⟨n,hn⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<r/8))).exists
  obtain ⟨hF,_,he,hL⟩ := hf n
  let ζ := fun y => b ((1/r)*F n y)
  have hζ : ContMDiff I₀ 𝓘(ℝ) ∞ ζ := hb.comp_contMDiff (contMDiff_const.mul hF)
  have hdist (y : M) : |F n y - dist y x| < r/8 := (he y).trans_lt hn
  have hL' (y z : M) : |ζ y - ζ z| ≤ C*A/r * dist y z := by
    have h := hbL.dist_le_mul ((1/r)*F n y) ((1/r)*F n z)
    rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 1/r)] at h
    have h' := hL y z
    rw [Real.rpow_one] at h'
    exact h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h'
      (by positivity : 0 ≤ 1/r)) hc).trans_eq (by ring))
  have hz (y : M) (hy : 15*r/8 < dist y x) : ζ y = 0 := by
    apply b.zero_of_le_dist
    rw [Real.dist_eq,sub_zero,one_div,← div_eq_inv_mul]
    exact le_trans ((le_div_iff₀ hr).mpr
      (show (7:ℝ)/4*r ≤ F n y by linarith [(abs_lt.mp (hdist y)).1])) (le_abs_self _)
  refine ⟨ζ,hζ,fun _ => ⟨b.nonneg,b.le_one⟩,?_,?_,?_⟩
  · intro y hy
    apply b.one_of_mem_closedBall
    rw [mem_closedBall,Real.dist_eq,sub_zero,one_div,← div_eq_inv_mul]
    change |F n y/r| ≤ 5/4
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]
    exact abs_le.mpr ⟨by linarith [(abs_lt.mp (hdist y)).1,dist_nonneg (x:=y) (y:=x)],
      by linarith [(abs_lt.mp (hdist y)).2,mem_ball.mp hy]⟩
  · intro y
    exact (mgradient_norm_le _ _).trans ((hg ζ _ (by positivity : 0 ≤ C*A/r)
      (hζ.mdifferentiable (by simp)) hL' y).trans_eq (by ring))
  · intro y hy
    have hdy : 15*r/8 < dist y x := by linarith [not_lt.mp (mt mem_ball.mpr hy)]
    have heq : ζ =ᶠ[𝓝 y] (fun _ => 0) :=
      ((continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds hdy)).mono (fun z h => hz z h)
    refine ⟨hz y hdy,norm_eq_zero.mp ?_⟩
    rw [norm_mgradient_eq_norm_mvfderiv,Filter.EventuallyEq.mvfderiv_eq heq,mvfderiv_const]
    exact @norm_zero (TangentSpace I₀ y →L[ℝ] ℝ) _

end MAKH.TwoPoint



