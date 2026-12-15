module

public import Paper.Section73
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # The geometric mean normalization in Corollary 7.3

We represent integration against the normalized top form by a regular
Borel probability measure. Both integrals in the Kähler mean normalization
are then taken with respect to this same measure. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter MeasureTheory
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic MAKH.PaperOne
open scoped ContDiff Manifold Topology RealInnerProductSpace CompactlySupported

namespace MAKH.KahlerMass

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  [CompactSpace M] [ConnectedSpace M] [MeasurableSpace M] [BorelSpace M]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000

/-- The normalized volume form determines a unique regular probability measure. -/
theorem normalized_volume_exists (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) :
    ∃! μ : Measure M, IsProbabilityMeasure μ ∧ μ.Regular ∧
      ∀ f : M → ℝ, Continuous f → (∫ x, f x ∂μ) = normalizedIntegral hd hJ hw f := by
  have : NeZero (2*n) := ⟨by omega⟩
  let o := orientation hd hJ hw
  let V := totalVolume hd hJ hw
  have hV : 0 < V := totalVolume_pos hd hn hJ hw
  let β := ((back hw).wedgePow n).1
  let w : C_c(M, ℝ) → RoughForm I₀ M ℝ (2*n) := fun f x => f x • (V⁻¹ • β x)
  let b := Module.finBasisOfFinrankEq ℝ E hd
  have hi (f : C_c(M, ℝ)) : IntegrableTopForm (w f) := by
    have hc : IsSmoothForm I₀ 0 β := ((back hw).wedgePow n).isSmoothForm.of_le (by simp)
    have hc' : IsSmoothForm I₀ 0 (fun x => V⁻¹ • β x) :=
      hc.fun_smul (contMDiff_zero_iff.mpr (continuous_const (y:=V⁻¹)))
    have hf : IsSmoothForm I₀ 0 (w f) :=
      hc'.fun_smul (contMDiff_zero_iff.mpr (map_continuous f))
    exact hf.integrableTopForm (isClosed_tsupport _).isCompact b
  let L : C_c(M, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => integralTopForm o (w f)
      map_add' := by
        intro f g
        have h : w (f+g) = w f + w g := by
          funext x
          exact add_smul (f x) (g x) (V⁻¹ • β x)
        rw [h,integralTopForm_add_of_integrable o (hi f) (hi g)]
      map_smul' := by
        intro c f
        have h : w (c • f) = c • w f := by
          funext x
          exact mul_smul c (f x) (V⁻¹ • β x)
        rw [h,integralTopForm_smul]
        rfl }
  have hp (f) (hf : 0 ≤ f) : 0 ≤ L f := by
    change 0 ≤ integralTopForm o (w f)
    apply integralTopForm_nonneg o
    intro x c ho
    change 0 ≤ f x * (V⁻¹ * β x c)
    exact mul_nonneg (hf x) (mul_nonneg (inv_pos.mpr hV).le (oriented hd hJ hw x c ho).le)
  let Λ := PositiveLinearMap.mk₀ L hp
  let μ := RealRMK.rieszMeasure Λ
  have hr : μ.Regular := by unfold μ; infer_instance
  have he (f : M → ℝ) (hf : Continuous f) :
      (∫ x, f x ∂μ) = normalizedIntegral hd hJ hw f := by
    let g : C_c(M, ℝ) := ⟨⟨f,hf⟩,(isClosed_tsupport f).isCompact⟩
    exact RealRMK.integral_rieszMeasure Λ g
  have hu : IsProbabilityMeasure μ := by
    apply isProbabilityMeasure_iff_real.mpr
    have h := he (fun _ => 1) continuous_const
    rw [integral_const,smul_eq_mul,mul_one] at h
    refine h.trans ?_
    unfold normalizedIntegral
    simp only [one_smul]
    change integralTopForm o (V⁻¹ • β) = 1
    rw [integralTopForm_smul]
    exact inv_mul_cancel₀ hV.ne'
  refine ⟨μ,⟨hu,hr,he⟩,?_⟩
  rintro ν ⟨hν,hreg,h⟩
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  exact (h f (map_continuous f)).trans (he f (map_continuous f)).symm
end MAKH.KahlerMass

open MAKH.Chart MAKH.Strong Metric
open scoped NNReal
namespace MAKH.PaperOne
variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [MeasurableSpace M] [BorelSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000

/-- Corollary 7.3 with the mean and density normalized by the Kähler volume. -/
theorem corollary_7_3_geometric_mean (hd : Module.finrank ℝ V = 2*n) (hn : 0 < n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hcl : KahlerMass.Closed ωg) :
    ∃ μ : Measure M, IsProbabilityMeasure μ ∧ μ.Regular ∧
      (∀ f : M → ℝ, Continuous f → (∫ x, f x ∂μ) = KahlerMass.normalizedIntegral hd hJ hw f) ∧
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun x : s ↦ x.val
    let K := fun x : s ↦ closedBall (chartAt V x.val x.val) (r x.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ A H α : ℝ, 0 ≤ A → 0 ≤ H → 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, (∀ x, |F x| ≤ A) →
      (∀ x y, |F x - F y| ≤ H * dist x y ^ α) →
      (∫ x, Real.exp (F x) ∂μ) = 1 →
      ∀ u : M → ℝ, (∃ a : PotentialCover J ωg, RecursiveSolution n a u F) →
        (∫ y, u y ∂μ) = 0 →
        MeanSolution μ n hw hw u F 0 ∧
        (∀ v c, MeanSolution μ n hw hw v F c → v = u ∧ c = 0) ∧
        chartHolder p K e α u ≤ 2*C ∧ ReferenceBounds J ωg ωg C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨μ,hμ,hr,he⟩ := (KahlerMass.normalized_volume_exists hd hn hJ hw).exists
  obtain ⟨s,r,hr',hK,h⟩ := corollary_7_3_holder_mean hd hn hJ hw hg hcl
  refine ⟨μ,hμ,hr,he,s,r,hr',hK,?_⟩
  intro A H α hA hH hα hα'
  obtain ⟨C,hC,hsol⟩ := h A H α hA hH hα hα'
  refine ⟨C,hC,?_⟩
  intro F hf hhold hm u hu
  have hc := (Mollify.uniform_of_modulus (Frozen.holder_inputs hH hα F hhold).1).continuous
  rw [he _ hc.rexp] at hm
  exact hsol F hf hhold hm u hu μ

end MAKH.PaperOne
