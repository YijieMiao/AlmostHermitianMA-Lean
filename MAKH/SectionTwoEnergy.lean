module

public import MAKH.SectionTwoVolume
public import MAKH.SectionTwoTrace
public import MAKH.CTWRellich

@[expose] public section
noncomputable section

open Bundle Set Filter MeasureTheory Topology Metric Module TauCeti TauCeti.Manifold
open scoped Manifold ContDiff InnerProductSpace
namespace MAKH.Abp
open MAKH.AH MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "dV" => riemannianVolume I₀ M
set_option maxHeartbeats 780000


variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

/-- Global integration by parts on the closed manifold. A pointwise
Young inequality absorbs one half of the full Dirichlet energy. -/
theorem global_energy {u : M → ℝ} (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    {A L : ℝ} (hL : 0 ≤ L) (hb : ∀ x, -A ≤ u x ∧ u x ≤ 0)
    (hl : ∀ x, -laplaceBeltrami I₀ u x ≤ 2*(n:ℝ) + L*‖mgradient I₀ u x‖) :
    (∫ x, ‖mgradient I₀ u x‖^2 ∂dV) ≤
      2*(((dV).real univ) * (A*(2*n) + (A*L)^2 / 2)) := by
  have : IsContMDiffRiemannianBundle I₀ 1 E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.of_le (n:=∞) (by simp)
  have : IsManifold I₀ (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
  let D := fun x => laplaceBeltrami I₀ u x
  let G := fun x => ‖mgradient I₀ u x‖^2
  let C := A*(2*(n:ℝ)) + (A*L)^2 / 2
  have hc : Continuous D := continuous_laplaceBeltrami hu
  have hi (f : M → ℝ) (hf : Continuous f) : Integrable f dV := by
    rw [← integrableOn_univ]
    exact hf.continuousOn.integrableOn_compact isCompact_univ
  have hi₀ := hi D hc
  have hi₁ := hi (fun x => u x * D x) (hu.continuous.mul hc)
  have hi₂ := hi G (continuous_norm_sq_mgradient (hu.of_le (by norm_num)))
  have hfc : HasCompactSupport u := HasCompactSupport.of_compactSpace _
  have he : (∫ x, u x * D x ∂dV) = - ∫ x, G x ∂dV := by
    simpa only [D,G,real_inner_self_eq_norm_sq] using
      integral_mul_laplaceBeltrami (hu.of_le (by norm_num)) hfc hu
  have he₀ : (∫ x, D x ∂dV) = 0 := integral_laplaceBeltrami_eq_zero hu hfc
  have hpt : ∀ x, - (u x * D x + A * D x) ≤ C + (1/2:ℝ) * G x := by
    intro x
    have hx := hb x
    have h₁ := mul_le_mul_of_nonneg_left (hl x) (show 0 ≤ u x + A by linarith)
    have h₂ := mul_le_mul_of_nonneg_right (show u x+A ≤ A by linarith)
      (show 0 ≤ 2*(n:ℝ) + L*‖mgradient I₀ u x‖ by positivity)
    unfold C G D
    linarith only [h₁,h₂,sq_nonneg (A*L - ‖mgradient I₀ u x‖)]
  have h := integral_mono (hi₁.add (hi₀.const_mul A)).neg
    ((integrable_const C).add (hi₂.const_mul (1/2:ℝ))) hpt
  simp only [Pi.neg_apply,Pi.add_apply] at h
  rw [integral_neg,integral_add hi₁ (hi₀.const_mul A),
    integral_add (integrable_const C) (hi₂.const_mul (1/2:ℝ)),
    integral_const_mul,integral_const_mul,he,he₀,integral_const,smul_eq_mul] at h
  change (∫ x, G x ∂dV) ≤ 2*((dV).real univ * C)
  linarith only [h]

variable [ConnectedSpace M]

/-- Uniform full W¹,² estimate for the C² family. All constants precede
the potential and its right hand side. -/
theorem energy_bound (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ K) →
      (∫ x, φ x ^ 2 ∂dV) + (∫ x, ‖mgradient I₀ φ x‖^2 ∂dV) ≤ C := by
  borelize E
  obtain ⟨A,hA,hb⟩ := c0_uniform (volume : Measure E) hd hj hw hχ K
  obtain ⟨L,hL,hl⟩ := laplace_lower hd hj hw hg
  let C := (dV).real univ * A^2 + 2*((dV).real univ * (A*(2*n) + (A*L)^2 / 2))
  refine ⟨|C|+1,by positivity,fun φ F b hs hF => ?_⟩
  have hm := hb φ F b hs hF
  have h₁ : Integrable (fun x => φ x ^ 2) dV := by
    rw [← integrableOn_univ]
    exact (hs.1.continuous.pow 2).continuousOn.integrableOn_compact isCompact_univ
  have h₂ : (∫ x, φ x ^ 2 ∂dV) ≤ (dV).real univ * A^2 := by
    rw [← smul_eq_mul,← integral_const]
    apply integral_mono h₁ (integrable_const _)
    intro x
    exact sq_le_sq' (hm x).1 ((hm x).2.trans hA.le)
  exact (add_le_add h₂ (global_energy hs.1 hL hm (hl hs))).trans
    ((le_abs_self C).trans (by linarith))

open SobolevH1

/-- The same estimate in the norm of the genuine manifold Sobolev space. -/
theorem h1_bound (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ : C^∞⟮I₀,M; ℝ⟯) (F : M → ℝ) (b : ℝ),
      solution n hw hχ φ F b → (∀ x, |F x| ≤ K) → ‖ofSmooth φ‖ ≤ C := by
  obtain ⟨C,hC,h⟩ := energy_bound hd hj hw hχ hg K
  refine ⟨Real.sqrt C, by positivity,fun φ F b hs hF => ?_⟩
  apply Real.le_sqrt_of_sq_le
  rw [← real_inner_self_eq_norm_sq,inner_ofSmooth]
  simpa only [real_inner_self_eq_norm_sq, sq] using h φ F b hs hF

end MAKH.Abp
