module

public import MAKH.MaxBaseTheorem
public import MAKH.GeoPathGlobal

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

variable [ConnectedSpace M] [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}


set_option maxHeartbeats 2500000 in
/-- Intrinsic maximum for the exact weight exp(Φ(φ)). All solution-dependent
assumptions are now confined to the last line of quantifiers. The Dini
estimate furnishes the C¹ input, and the uniform C⁰ estimate confines the
weight to a fixed compact interval. -/
theorem dini_profile_with_controls (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R 1) (A : ℝ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧ 8*C+4 < B ∧
    ∀ (θ : ℝ → ℝ) (S : ℝ), 0 < S → ContinuousOn θ (Ioi 0) → MonotoneOn θ (Ioc 0 S) →
      (∀ t ∈ Ioc 0 S, 0 ≤ θ t) → IntegrableOn (fun t => θ t / t) (Ioc 0 S) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] 0, c * √t ≤ gaugeI θ t) →
    ∀ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ →
    ∃ ρ L k : ℝ, 0 < ρ ∧ 0 ≤ L ∧ 0 < k ∧
    ∀ (φ F : M → ℝ) (b K : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      let W := fun x => Real.exp (Φ (φ x))
      IsGreatest (tangentPeaks (I:=I₀) φ W) K → k ≤ K →
      ProfileMaximum (I:=I₀) φ W θ K B ρ C L ∧
      16*L ≤ K*ρ*√(1/3) ∧
      ∀ x (v : TangentSpace I₀ x), ‖v‖ ≤ ρ →
        ‖fderiv ℝ (tangentPotential I₀ φ W x) v‖ ≤ L ∧
        ‖Jet.d2 (tangentPotential I₀ φ W x) v‖ ≤ C*K := by
  obtain ⟨G,hG,hgrad⟩ := (TwoPoint.global_estimates hd hn hj hw hχ hg hR hR'
    hm hΩ₀ hΩ A).2 hD
  obtain ⟨D,hD',hzero⟩ := uniform_zero_order hd hj hw hχ A
  obtain ⟨B,C,hB,hC,hgap,hprofile⟩ := profile_on_manifold_with_controls hj hw hχ hg n hG.le
  refine ⟨B,C,hB,hC,hgap,?_⟩
  intro θ S hS hc hmo hn' hi hgain Φ hΦ
  let P (s : ℝ) := Real.exp (Φ s)
  have hp : ContDiff ℝ ∞ P := hΦ.exp
  have hP : ContinuousOn P (Icc (-D) 0) := hp.continuous.continuousOn
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by linarith)) hP
  have hw' : 0 < P s := Real.exp_pos _
  obtain ⟨δ,hδ,hδ'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hP) (P s) hw'
  obtain ⟨ρ,L,k,hρ,_,hL,hk,hf⟩ := hprofile θ S hS hc hmo hn' hi hgain
    (P s) (δ/2/G) hw' (by positivity)
  refine ⟨ρ,L,k,hρ,hL,hk,?_⟩
  intro φ F b K hu hφ hF hmod W hpeak hlarge
  obtain ⟨hl,hg'⟩ := hgrad φ F b hu hF hmod
  have hu' (x) : φ x ∈ Icc (-D) 0 := ((hzero φ F b hu hF).2 x).1
  have hmin (x) : P s ≤ W x := hs (hu' x)
  have hcomp (x y) (hxy : dist x y ≤ δ/2/G) : W y ≤ 2*W x := by
    have hh : dist (φ x) (φ y) < δ := by
      rw [Real.dist_eq]
      have ht := (le_div_iff₀ hG).mp hxy
      linarith only [ht,hl x y,hδ]
    have hpp : dist (W x) (W y) < P s := hδ' (φ x) (hu' x) (φ y) (hu' y) hh
    rw [Real.dist_eq] at hpp
    linarith only [hmin x,(abs_lt.mp hpp).1]
  have hW : ContMDiff I₀ 𝓘(ℝ) ∞ W := hp.contMDiff.comp hφ
  exact hf φ F W b K hu hφ hg' hW hmin hcomp hpeak hlarge

set_option maxHeartbeats 2500000 in
/-- Intrinsic maximum for the exact weight exp(Φ(φ)). All solution-dependent
assumptions are now confined to the last line of quantifiers. The Dini
estimate furnishes the C¹ input, and the uniform C⁰ estimate confines the
weight to a fixed compact interval. -/
theorem dini_profile (hd : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R 1) (A : ℝ) :
    ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ (θ : ℝ → ℝ) (S : ℝ), 0 < S → ContinuousOn θ (Ioi 0) → MonotoneOn θ (Ioc 0 S) →
      (∀ t ∈ Ioc 0 S, 0 ≤ θ t) → IntegrableOn (fun t => θ t / t) (Ioc 0 S) →
      (∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] 0, c * √t ≤ gaugeI θ t) →
    ∀ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ →
    ∃ ρ L k : ℝ, 0 < ρ ∧ 0 ≤ L ∧ 0 < k ∧
    ∀ (φ F : M → ℝ) (b K : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
      let W := fun x => Real.exp (Φ (φ x))
      IsGreatest (tangentPeaks (I:=I₀) φ W) K → k ≤ K →
      ProfileMaximum (I:=I₀) φ W θ K B ρ C L := by
  obtain ⟨B,C,hB,hC,_,H⟩ := dini_profile_with_controls hd hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD A
  refine ⟨B,C,hB,hC,?_⟩
  intro θ S hS hc hmo hn' hi hgain Φ hΦ
  obtain ⟨ρ,L,k,hρ,hL,hk,h⟩ := H θ S hS hc hmo hn' hi hgain Φ hΦ
  exact ⟨ρ,L,k,hρ,hL,hk,fun φ F b K hu hφ hF hmod hpeak hlarge =>
    (h φ F b K hu hφ hF hmod hpeak hlarge).1⟩

end MAKH.Profile
