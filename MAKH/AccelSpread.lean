module
public import MAKH.AccelPeak
public import MAKH.OrbitHSGiven

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000
open MAKH.Riemannian MAKH.AH MeasureTheory MAKH.Profile
open scoped RealInnerProductSpace
open MAKH.Paired (law_int ae_segment)
local notation "S₀" => MAKH.Paired.segment

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MAKH.Paired (matVal)
open MAKH.OrbitCenter (base)
variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.Accel MAKH.TwoPoint
open scoped Real
variable [ConnectedSpace M]
set_option synthInstance.maxSize 4096

set_option maxHeartbeats 4200000 in
/-- MA Lemma 3.4. The estimate applies to every measurable maximizing
profile, without fixing its smooth representative in the statement.
The constants are simultaneous for all real orthonormal bases. -/
theorem lemma_3_4_at_peaks (hdim : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (K_F : ℝ) :
    ∃ B C₀ G M₀ : ℝ, 0 < B ∧ 0 < C₀ ∧ 8*C₀+4 < B ∧ 0 < G ∧ 0 < M₀ ∧
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧ (∀ t, 0 < t → 0 < θ t) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧
      (fun t => √(Ω t + t)) =o[𝓝[>] 0] θ ∧
      Tendsto (fun t => t * deriv θ t) (𝓝[>] 0) (𝓝 0) ∧
    ∃ a d ρ D G₁ : ℝ, 0 < a ∧ 0 < d ∧ 0 < ρ ∧ 0 < D ∧ 0 ≤ G₁ ∧
    ∀ η : ℝ, 0 < η → ∃ k : ℝ, 0 < k ∧
    ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ →
    (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
    let w := fun y => profilePhi a d (φ y)
    let W := fun x => Real.exp (w x)
    let K := sSup (hessianValues (I:=I₀) φ W)
    let m := sSup (paperValues (I:=I₀) φ W θ B ρ)
    IsGreatest (hessianValues (I:=I₀) φ W) K ∧
    (∀ y, φ y ∈ Icc (-M₀) 0 ∧ ‖mvfderiv I₀ φ y‖ ≤ G ∧ ‖mfderiv I₀ 𝓘(ℝ) φ y‖ ≤ G) ∧
    (k < K → K/2 < m ∧ m ≤ 2*C₀*K ∧ IsGreatest (paperValues (I:=I₀) φ W θ B ρ) m ∧
    ProfileMaximum (I:=I₀) φ W θ K B ρ C₀ G₁ ∧ 16*G₁ ≤ K*ρ*√(1/3) ∧
    (∀ y (v : TangentSpace I₀ y), ‖v‖ ≤ ρ →
      ‖Jet.d2 (tangentPotential I₀ φ W y) v‖ ≤ C₀*K) ∧
    ∀ x (u : ℝ → TangentSpace I₀ x), AEStronglyMeasurable u intervalLaw →
    (∫ t, u t ∂intervalLaw) = 0 → (∀ᵐ t ∂intervalLaw, ‖u t‖ ≤ ρ) →
    0 < cost intervalLaw id B u → paperRatio (I:=I₀) φ W θ B x u = m →
    let r := √(cost intervalLaw id B u)
    let p := 2-θ r
    let L := m * W x * Real.exp (-gaugeI θ r)
    0 < r ∧ r < η ∧ 8*r ≤ ρ ∧ 4*r ≤ R ∧ r ≤ 4*G₁/K ∧
    1 ≤ p ∧ 1 ≤ p*Real.exp (-gaugeI θ r) ∧ K * W x ≤ 4*L ∧ 1 ≤ L ∧ L*r ≤ 4*G₁ ∧
    ∀ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I₀ x)),
      fiberSpread e (base (I:=I₀) φ x) u ≤ D*L*√(Ω r+r)) := by
  obtain ⟨B,C₀,A,G,Z,hB,hC₀,hBC,hA,hG,hZ,θ,hs,hmon,hp,hi,ho,ht,a,d,ρ,C,H₀,G₁,ha,hd,
    hρ,hC,_,hG₁,hpeak⟩ := lemma_3_3 hdim hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD K_F
  obtain ⟨D,δ,hD',hδ,hspread⟩ := spread_given_geometry (n:=n) (M₀:=Z)
    hj hw hg hA.le hG.le hB.le ha hd hC.le
  refine ⟨B,C₀,G,Z,hB,hC₀,hBC,hG,hZ,θ,hs,hmon,hp,hi,ho,ht,a,d,ρ,D,G₁,ha,hd,hρ,hD',hG₁,?_⟩
  intro η hη
  obtain ⟨k,hk,hbig⟩ := hpeak _ (lt_min hη hδ)
  refine ⟨k,hk,?_⟩
  intro φ F b hu hφ hF hmod w W K m
  obtain ⟨hK,hval,hmax⟩ := hbig φ F b hu hφ hF hmod
  refine ⟨hK,hval,?_⟩
  intro hlarge
  obtain ⟨hlo,hhi,hatt,hprof,htest,hjets,hcompare⟩ := hmax hlarge
  refine ⟨hlo,hhi,hatt,hprof,htest,hjets,?_⟩
  intro x u hme hz hb hpos he r p L
  obtain ⟨hr,hr',h8ρ,h4R,hrs,hp',hsl,hq,hKW,hL,hgain,hlocal,_,h,hhu,hrep,
    hmean,hcost,hval',hgeo⟩ := hcompare x u hme hz hb hpos he
  obtain ⟨hrη,hrδ⟩ := lt_min_iff.mp hr'
  have hrR : r ∈ Ioo 0 (R/2) := ⟨hr,by linarith only [hr,h4R]⟩
  have hσ : 0 ≤ Ω r := hΩ₀ r ⟨hr,by linarith only [hr,h4R]⟩
  have hr₁ : r ≤ 1 := by linarith only [h4R,hR']
  have hh : ContinuousOn h S₀ := fun z hzs => (hrep z hzs).1.continuousAt.continuousWithinAt
  refine ⟨hr,hrη,h8ρ,h4R,hrs,hp',hsl,hKW,hL,hgain,?_⟩
  intro ι inst e
  rw [← fiberSpread_congr _ _ hhu]
  exact hspread hφ (fun y => (hval y).2.1) x h (hval x).1.1 hh hmean
    (fun z hzs => (hrep z hzs).2.1) hcost hrR hσ hr₁ hrδ h8ρ hs hmon hi
    (hp r hr) hp' hq hatt hval' hL hlocal hgeo e

end MAKH.Profile
