module
public import DiniEndpoint.ABAUXContinuation
/-!
# Uniform jet bounds for interpolated right hand sides
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

variable {p N j : ℕ} {o F w l : M → ℝ} {Ω : ℝ → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ t μ β : ℝ}

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M] in
theorem smooth_mix (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) (hg : ContMDiff I₀ 𝓘(ℝ) ∞ g) (s : UnitSeg) :
    ContMDiff I₀ 𝓘(ℝ) ∞ (fun x => mix (f x) (g x) s) :=
  ((contMDiff_const (c:=1-s.val)).mul hf).add ((contMDiff_const (c:=s.val)).mul hg)

omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M] in
theorem mix_jet (hf : ContMDiff I₀ 𝓘(ℝ) ∞ f) (hg : ContMDiff I₀ 𝓘(ℝ) ∞ g)
    (s : UnitSeg) (x : M) (X : TangentSpace I₀ x) :
    mvfderiv I₀ (fun y => mix (f y) (g y) s) x X =
      mix (mvfderiv I₀ f x X) (mvfderiv I₀ g x X) s ∧
    hessian I₀ (fun y => mix (f y) (g y) s) x X X =
      mix (hessian I₀ f x X X) (hessian I₀ g x X X) s := by
  have hu : ContMDiff I₀ 𝓘(ℝ) ∞ ((1-s.val) • f) :=
    (contMDiff_const (c:=1-s.val) (I':=𝓘(ℝ))).smul hf
  have hv : ContMDiff I₀ 𝓘(ℝ) ∞ (s.val • g) :=
    (contMDiff_const (c:=s.val) (I':=𝓘(ℝ))).smul hg
  rw [show (fun y => mix (f y) (g y) s) = (1-s.val) • f + s.val • g from rfl]
  rw [mvfderiv_add (hu.mdifferentiable (by simp) x) (hv.mdifferentiable (by simp) x),
    TauCeti.mvfderiv_const_smul_field,TauCeti.mvfderiv_const_smul_field,hessian_add I₀
    (hu.of_le (by simp)) (hv.of_le (by simp)),hessian_smul I₀ _ (hf.of_le (by simp)),
    hessian_smul I₀ _ (hg.of_le (by simp))]
  exact ⟨rfl,rfl⟩

structure ScaleData (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (F f : M → ℝ) (B t μ : ℝ) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ f
  close : ∀ y, |f y-F y| ≤ B*μ
  gradient : ∀ y (X : TangentSpace 𝓘(ℝ,E) y), ‖X‖ = 1 →
    √t*|mvfderiv 𝓘(ℝ,E) f y X| ≤ B*μ
  hess : ∀ y (X : TangentSpace 𝓘(ℝ,E) y), ‖X‖ = 1 →
    t*|hessian 𝓘(ℝ,E) f y X X| ≤ B*μ

private theorem mix_scaled (s : UnitSeg) {a b c d : ℝ} (hc : 0 ≤ c)
    (ha : c*|a| ≤ d) (hb : c*|b| ≤ d) : c*|mix a b s| ≤ d := by
  rw [← abs_of_nonneg hc,← abs_mul,show c*mix a b s = mix (c*a) (c*b) s by unfold mix; ring]
  exact mix_abs s (by rw [abs_mul,abs_of_nonneg hc]; exact ha)
    (by rw [abs_mul,abs_of_nonneg hc]; exact hb)

omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M] in
theorem ScaleData.interp (hf : ScaleData E F f B t μ) (hg : ScaleData E F g B t μ)
    (ht : 0 < t) (s : UnitSeg) : ScaleData E F (fun x => mix (f x) (g x) s) B t μ := by
  refine ⟨smooth_mix hf.smooth hg.smooth s,?_,?_,?_⟩
  · intro y
    rw [show mix (f y) (g y) s-F y = mix (f y-F y) (g y-F y) s by unfold mix; ring]
    exact mix_abs s (hf.close y) (hg.close y)
  · intro y X hX
    rw [(mix_jet hf.smooth hg.smooth s y X).1]
    exact mix_scaled s (by positivity) (hf.gradient y X hX) (hg.gradient y X hX)
  · intro y X hX
    rw [(mix_jet hf.smooth hg.smooth s y X).2]
    exact mix_scaled s ht.le (hf.hess y X hX) (hg.hess y X hX)

theorem Regularized.scale {a : ℝ → M → ℝ} (hf : Regularized E F Ω T B a)
    (hΩ : CommonModulus Ω R) (hB : 0 ≤ B) (hR : T ≤ R^2)
    {r : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 2*r) (hT : t ≤ T) :
    ScaleData E F (a r) (2*B) t (mu Ω t) := by
  have hi : r ∈ Ioc 0 T := ⟨hr,hrt.trans hT⟩
  have hμ := mu_pos hΩ.positive hΩ.nonnegative (t:=r) ⟨hr,hi.2.trans hR⟩
  have hm := mu_mono hΩ.positive hΩ.mono ⟨hr,hi.2.trans hR⟩ ⟨hr.trans_le hrt,hT.trans hR⟩ hrt
  have hc := mul_le_mul_of_nonneg_left hm hB
  have hs : √t ≤ 2*√r := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hr.le]
    exact ⟨by positivity,by linarith only [ht,hr]⟩
  refine ⟨hf.smooth r hi,fun y => (hf.close r hi y).trans
    (by linarith only [hc,mul_nonneg hB hμ.le]),?_,?_⟩
  · intro y X hX
    have he := (mvfderiv I₀ (a r) y).le_opNorm X
    rw [hX,mul_one,Real.norm_eq_abs] at he
    exact (mul_le_mul hs he (abs_nonneg _) (by positivity)).trans
      (by linarith only [hf.gradient r hi y,hc])
  · intro y X hX
    have he := (hessianSup_le_iff_unit (hf.smooth r hi) (hessianSup_nonneg (hf.smooth r hi))).mp
      le_rfl y X hX
    exact (mul_le_mul ht he (abs_nonneg _) (by positivity)).trans
      (by linarith only [hf.hess r hi,hc])

end MAKH.AB.Auxiliary
