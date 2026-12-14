module

public import MAKH.OrbitHorizontal
public import MAKH.OrbitLoss

@[expose] public section
noncomputable section
open MeasureTheory TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint

open MAKH.OrbitCenter CovariantDerivative

/-- Twice the Hermitian quadratic form evaluated on a real vector. -/
def projected (J : EndField E M) (φ : M → ℝ) (x : M) (X : TangentSpace I₀ x) : ℝ :=
  2*‖X‖^2 + hessian I₀ φ x X X + hessian I₀ φ x (J x X) (J x X) +
    mvfderiv I₀ φ x (TwoPoint.raw J x X X)

theorem central_jet {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) ∞ φ) (x : M)
    (X : TangentSpace I₀ x) :
    let U := base (I:=I₀) φ x
    fderiv ℝ U 0 X = mvfderiv I₀ φ x X ∧ Jet.d2 U 0 X X = hessian I₀ φ x X X := by
  intro U
  let W : M → ℝ := fun _ => 1
  let V := tangentPotential I₀ φ W x
  have hw : ContMDiff I₀ 𝓘(ℝ) ∞ W := contMDiff_const
  have hV := tangent_smooth hφ hw (fun _ => zero_lt_one) x
  have he : U = fun y => (1:ℝ) • V y + φ x := by
    funext y
    simp [V,W,tangentPotential,U,base]
  obtain ⟨h1,h2⟩ := dependent_affine (x:=0)
    (hV.of_le (show (2:WithTop ℕ∞) ≤ ∞ by simp)).contDiffAt (Filter.EventuallyEq.of_eq he)
  rw [h1,h2,one_smul,one_smul]
  simpa only [W,div_one] using normal_jet hφ hw (fun _ => zero_lt_one) x X

set_option maxHeartbeats 1000000 in
theorem central_bound (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {C G : ℝ} (hC : 0 ≤ C) (hG : 0 ≤ G) :
    ∃ D : ℝ, 0 < D ∧ ∀ {φ : M → ℝ}, ContMDiff I₀ 𝓘(ℝ) ∞ φ → ∀ x : M, ∀ L : ℝ,
    1 ≤ L → ‖fderiv ℝ (base (I:=I₀) φ x) 0‖ ≤ G →
    ‖Jet.d2 (base (I:=I₀) φ x) 0‖ ≤ 2*C*L →
    ∀ X : TangentSpace I₀ x, ‖X‖ = 1 → projected J φ x X ≤ D*L := by
  obtain ⟨H,hH,hraw⟩ := uniform_raw J hj
  refine ⟨2 + 4*C + G*H,by positivity,?_⟩
  intro φ hφ x L hL h1 h2 X hX
  let U := base (I:=I₀) φ x
  have hjx : ‖J x X‖ = 1 := by
    rw [← hX]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,map_neg,
      hw.2.1,neg_neg]
  have hd (Z : TangentSpace I₀ x) (hz : ‖Z‖ = 1) :
      hessian I₀ φ x Z Z ≤ 2*C*L := by
    rw [← (central_jet hφ x Z).2]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    have hb := (Jet.d2 U 0).le_opNorm₂ Z Z
    simpa only [hz,mul_one] using hb.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2 (norm_nonneg Z)) (norm_nonneg Z))
  have he : mvfderiv I₀ φ x (raw J x X X) ≤ G*H := by
    rw [← (central_jet hφ x _).1]
    apply (le_abs_self _).trans
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ U 0).le_opNorm _).trans
      (mul_le_mul h1 (by simpa only [hX,mul_one] using hraw x X X) (norm_nonneg _) hG)
  rw [projected,hX]
  linarith only [hd X hX,hd _ hjx,he,hL,mul_le_mul_of_nonneg_left hL (mul_nonneg hG hH)]

end MAKH.Profile
