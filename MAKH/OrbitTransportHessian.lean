module

public import MAKH.TraceConverseNorm
public import MAKH.GeoPathCompat
public import MAKH.MaxBasePositive

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open MAKH.Riemannian MAKH.AH
open scoped ContDiff Manifold Topology RealInnerProductSpace
namespace MAKH.Orbit
open MAKH.GeoPath

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1600000

open Profile TwoPoint

/-- Both signs of the real Hessian in local L units, using admissibility,
the first derivative bound and the original weighted peak. -/
theorem hessian_in_units [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {χ : TwoField E M} (hχ : IsPositiveForm J χ) {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ {φ F W : M → ℝ} {b K L : ℝ},
      solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) 2 φ →
      (∀ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖ ≤ G) →
      K ∈ upperBounds (hessianValues (I:=I₀) φ W) → 0 ≤ K → 1 ≤ L →
      ∀ x y : M, 0 < W y → W y ≤ 2 * W x → K * W x ≤ 4*L →
      ∀ Y Z : TangentSpace I₀ y,
        |hessian I₀ φ y Y Z| ≤ A * L * ‖Y‖ * ‖Z‖ := by
  obtain ⟨B,hB,hb⟩ := paired_lower hJ hw hχ (center_metric _ _ hm) hG n
  refine ⟨B+8,by positivity,?_⟩
  intro φ F W b K L hu hφ hg hpeak hK hL x y hy hxy hx
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hl : 0 ≤ (B+8)*L := by positivity
  have hmax (X : TangentSpace I₀ y) (hX : ‖X‖ = 1) : hessian I₀ φ y X X ≤ 8*L := by
    have h : (W y)⁻¹ * hessian I₀ φ y X X ≤ K := hpeak ⟨y,X,hX,rfl⟩
    apply ((inv_mul_le_iff₀ hy).mp h).trans
    linarith only [hx,mul_le_mul_of_nonneg_left hxy hK]
  apply (norm_hessian_iff hl).mp
  apply norm_hessian_of_diagonal hφ hl
  intro X hX
  obtain ⟨Y,hY,hXY⟩ := hb φ F b hu (fun z => mvf_bound (hg z)) y X hX
  exact abs_le.mpr ⟨by linarith only [hXY,hmax Y hY,mul_le_mul_of_nonneg_left hL hB],
    by linarith only [hmax X hX,mul_nonneg hB hL']⟩

/-- Hessian replacement with a coefficient independent of the weight as
soon as the dimensionless product of the two scales is bounded. -/
theorem velocity_hessian {φ : M → ℝ} {y : M} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    {A L C r d D : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) (hC : 0 ≤ C)
    (hH : ∀ Y Z : TangentSpace I₀ y, |hessian I₀ φ y Y Z| ≤ A * L * ‖Y‖ * ‖Z‖)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hd : 0 ≤ d) (hD : d*r ≤ D)
    {Y T : TangentSpace I₀ y}
    (hT : ‖T‖ ≤ 1+d*r) (hY : ‖Y-T‖ ≤ C*r^2*(1+d)) :
    |hessian I₀ φ y Y Y - hessian I₀ φ y T T| ≤
      (A*C*(C+2)*(1+D))*L*r^2*(1+d) := by
  have hD' := (mul_nonneg hd hr).trans hD
  have hg : r^2*(1+d) ≤ 1+D := by
    have h₁ : r^2 ≤ r := by nlinarith
    rw [mul_add,mul_one]
    exact add_le_add (h₁.trans hr') ((mul_le_mul_of_nonneg_right h₁ hd).trans
      (by rwa [mul_comm]))
  have he : hessian I₀ φ y Y Y - hessian I₀ φ y T T =
      hessian I₀ φ y (Y-T) (Y+T) := by
    have hs := hessian_symm y (hφ y) Y T
    simp only [hessian_def,map_sub,inner_sub_left,inner_add_right] at *
    linarith only [hs]
  have hu : ‖Y+T‖ ≤ (C+2)*(1+D) := by
    have hz : ‖Y‖ ≤ ‖Y-T‖ + ‖T‖ := norm_le_norm_sub_add Y T
    linarith only [norm_add_le Y T,hz,hT,hY,hD,mul_le_mul_of_nonneg_left hg hC]
  rw [he]
  refine (hH _ _).trans ?_
  calc
    _ ≤ A*L*(C*r^2*(1+d))*((C+2)*(1+D)) := by gcongr
    _ = _ := by ring

end MAKH.Orbit
