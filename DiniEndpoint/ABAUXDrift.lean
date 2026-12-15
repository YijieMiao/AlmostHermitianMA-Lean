module
public import DiniEndpoint.ABAUXTopJets
/-!
# The gradient and right-hand side errors in the differential estimate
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

def gradCost (B D : ℝ) := 4*B+4*D

variable {r : ℝ}

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem jets_difference (hv : JetBound E o v P K C D G t μ)
    (hu : JetBound E o u P K C D G t μ) (hD : 0 ≤ D)
    (hsmall : √(K*t*μ) ≤ √P*β) (x : M) (X : TangentSpace I₀ x)
    (hX : ‖X‖ ≤ 2*√P) (hP : 0 < P) :
    |mvfderiv I₀ v x X-mvfderiv I₀ u x X| ≤ 4*D*β*P := by
  have h := norm_sub_le_norm_sub_add_norm_sub (mvfderiv I₀ v x)
    (mvfderiv I₀ o x) (mvfderiv I₀ u x)
  rw [norm_sub_rev (mvfderiv I₀ o x)] at h
  have he : ‖mvfderiv I₀ v x-mvfderiv I₀ u x‖ ≤ 2*D*(√P*β) := by
    linarith only [h,hv.difference x,hu.difference x,mul_le_mul_of_nonneg_left hsmall hD]
  rw [← Real.norm_eq_abs,← _root_.sub_apply]
  refine ((mvfderiv I₀ v x-mvfderiv I₀ u x).le_opNorm X).trans
    ((mul_le_mul he hX (norm_nonneg _) ((norm_nonneg (mvfderiv I₀ v x-mvfderiv I₀ u x)).trans he)).trans_eq ?_)
  rw [show 2*D*(√P*β)*(2*√P) = 4*D*β*(√P)^2 by ring,Real.sq_sqrt hP.le]

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem gradient_error (hv : JetBound E o v P K C D G t μ)
    (hu : JetBound E o u P K C D G t μ) (hw' : JetBound E o w P K C D G t μ)
    (hf : ScaleData E F f (2*B) t μ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hμ : 0 < μ)
    (hβ : μ ≤ β) (hsmall : √(K*t*μ) ≤ √P*β) (hP : 1 ≤ P)
    (ht : 0 < t) (ht' : t ≤ 1) (hr : 0 < r) (hr' : r ≤ t)
    (s : UnitSeg) (x : M) :
    -(gradCost B D*β/r) ≤ mvfderiv I₀
      (fun y => f y+(v y-mix (u y) (w y) s)/r) x (mgradient I₀ v x)/P := by
  let X := mgradient I₀ v x
  have hX : ‖X‖ ≤ 2*√P := by rw [show X = _ from rfl,norm_mgradient_eq_norm_mvfderiv]; exact hv.grad x
  have hp := zero_lt_one.trans_le hP
  have h1 := jets_difference hv hu hD hsmall x X hX hp
  have h2 := jets_difference hv hw' hD hsmall x X hX hp
  let g := fun y => mix (u y) (w y) s
  have h3 : |mvfderiv I₀ v x X-mvfderiv I₀ g x X| ≤ 4*D*β*P := by
    unfold g
    rw [(mix_jet hu.smooth hw'.smooth s x X).1,show ∀ a b c, a-mix b c s =
      mix (a-b) (a-c) s from by intros; unfold mix; ring]
    exact mix_abs s h1 h2
  have h4 : √t*‖mvfderiv I₀ f x‖ ≤ 2*B*μ := by
    rw [mul_comm,← le_div_iff₀ (Real.sqrt_pos.mpr ht)]
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro Z hZ
    rw [Real.norm_eq_abs,le_div_iff₀ (Real.sqrt_pos.mpr ht),mul_comm]
    exact hf.gradient _ Z hZ
  have h5 : r*|mvfderiv I₀ f x X| ≤ 4*B*β*P := by
    have hr₀ := hr'.trans ((Real.le_sqrt ht.le ht.le).mpr
      (by nlinarith only [ht,ht']))
    have hs : √P ≤ P := Real.sqrt_le_iff.mpr ⟨hp.le,by nlinarith only [hP]⟩
    rw [← Real.norm_eq_abs]
    calc
      _ ≤ √t*(‖mvfderiv I₀ f x‖*‖X‖) := mul_le_mul hr₀
        ((mvfderiv I₀ f x).le_opNorm X) (norm_nonneg _) (Real.sqrt_nonneg _)
      _ ≤ 2*B*β*(2*P) := by
        rw [← mul_assoc]
        exact mul_le_mul (h4.trans (mul_le_mul_of_nonneg_left hβ (by positivity)))
          (hX.trans (mul_le_mul_of_nonneg_left hs zero_le_two)) (norm_nonneg _)
          (mul_nonneg (by positivity) (hμ.le.trans hβ))
      _ = _ := by ring
  have hs := smooth_mix hu.smooth hw'.smooth s
  have he : (fun y => f y+(v y-mix (u y) (w y) s)/r) = f+r⁻¹ • (v-g) := by
    ext y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,g,div_eq_mul_inv]
    ring
  have hg : ContMDiff I₀ 𝓘(ℝ) ∞ (r⁻¹ • (v-g)) :=
    (contMDiff_const (c:=r⁻¹) (I':=𝓘(ℝ))).smul (hv.smooth.sub hs)
  rw [he,mvfderiv_add (hf.smooth.mdifferentiable (by simp) x) (hg.mdifferentiable (by simp) x),
    TauCeti.mvfderiv_const_smul_field,mvfderiv_sub (hv.smooth.mdifferentiable (by simp) x)
      (hs.mdifferentiable (by simp) x),_root_.add_apply,_root_.smul_apply,
    _root_.sub_apply,smul_eq_mul,le_div_iff₀ hp]
  have h6 := mul_le_mul_of_nonneg_left (neg_le_abs (mvfderiv I₀ f x X)) hr.le
  change -(gradCost B D*β/r)*P ≤ mvfderiv I₀ f x X+r⁻¹*(mvfderiv I₀ v x X-mvfderiv I₀ g x X)
  unfold gradCost
  field_simp
  linarith only [h6,h5,(abs_le.mp h3).1]

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem lower_hess_f (hf : ScaleData E F f (2*B) t μ) (hr : 0 < r) (hr' : r ≤ t)
    (x : M) (X : TangentSpace I₀ x) (hX : ‖X‖ = 1) :
    -(2*B*μ)/r ≤ hessian I₀ f x X X := by
  rw [div_le_iff₀ hr]
  have h := (mul_le_mul_of_nonneg_right hr' (abs_nonneg _)).trans (hf.hess x X hX)
  linarith only [h,mul_le_mul_of_nonneg_left (neg_le_abs (hessian I₀ f x X X)) hr.le]

end MAKH.AB.Auxiliary
