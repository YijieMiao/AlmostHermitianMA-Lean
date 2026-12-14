module
public import MAKH.AccelSpread
public import MAKH.PeakRadius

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

open MAKH.Intrinsic
set_option maxHeartbeats 4800000 in
/-- The quantitative estimate in §4.6 with the original scale
√(Ω(r)+r). The weighted peak threshold and all constants precede
both the density and the solution. -/
theorem uniform_smooth_estimate_exact (hdim : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (K_F : ℝ) :
    ∃ T : ℝ, 0 < T ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
      hessianSup (E:=E) φ ≤ T ∧ ∃ τ, TraceDensity n hw hχ φ τ ∧ (⨆ x, τ x) ≤ T := by
  obtain ⟨B,C₀,G,Z,hB,hC₀,hBC,hG,_,θ,hs,_,hp,hi,ho,_,a,d,ρ,D,G₁,ha,hd,
    hρ,hD',_,hpeak⟩ := lemma_3_4_at_peaks hdim hn hj hw hχ hg hR hR' hm hΩ₀ hΩ hD K_F
  -- First shrink the cost window inside the geometric chart radius.
  obtain ⟨σ,hσ,hwindow⟩ := Manuscript.hessian_radius_window hB.le hρ hΩ
    (gaugeI_zero_limit (half_pos hR) hi)
  obtain ⟨k,hk,hbig⟩ := hpeak σ hσ.1
  let w₀ := Real.exp (-(a/d)*(Real.exp (d*Z)-1))
  let C₁ := max G (4*G₁)
  have hconst : 0 ≤ maxConstant B (4*C₀) D := by
    unfold maxConstant radialConstant lineConstant
    positivity
  -- The lower scale and the resulting bound precede φ, F and b.
  obtain ⟨rbar,_,_,hbound⟩ := Manuscript.uniform_peak_bound
    (K₀:=k+1) (C₁:=C₁) (w:=w₀) hB.le hσ.1.le hR (Real.exp_pos _) hconst
    hwindow (fun r hr => hp r hr.1) ho
  let P := max 1 (max (k+1) (3*C₁/(w₀*rbar)))
  have hP : 0 < P := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨T,hT,hcontrol⟩ := controlled_peak hdim hj hw hχ hg hG.le hP
  refine ⟨T,hT,?_⟩
  intro φ F b hu hφ hF hmod
  let w := fun y => profilePhi a d (φ y)
  let W := fun y => Real.exp (w y)
  let K := sSup (hessianValues (I:=I₀) φ W)
  obtain ⟨hK,hval,hmax⟩ := hbig φ F b hu hφ hF hmod
  apply hcontrol φ F W b hu hφ (fun y => (hval y).2.2)
    (fun y => ⟨Real.exp_pos _,(profile_weight_interval a d Z _ ha hd (hval y).1.1
      (hval y).1.2).2⟩)
  suffices h : K ≤ P from fun _ hy => (hK.2 hy).trans h
  apply hbound K
  intro hlarge
  have hstrict : k < K := lt_of_lt_of_le (lt_add_one k) hlarge
  obtain ⟨hm,_,hatt,hprof,h16,hjets,hspread⟩ := hmax hstrict
  obtain ⟨x,u,hme,hz,hb,hpos,he⟩ := hatt.1
  let r := √(cost intervalLaw id B u)
  obtain ⟨hr,hrσ,_,h4R,_,hp',hsl,_,_,hgain,hvar⟩ := hspread x u hme hz hb hpos he
  have hcost : r^2 ≤ (1+B)*σ^2 :=
    (pow_le_pow_left₀ hr.le hrσ.le 2).trans
      (le_mul_of_one_le_left (sq_nonneg σ) (le_add_of_nonneg_right hB.le))
  refine ⟨_,W x,r,_,hm,(profile_weight_interval a d Z _ ha hd
    (hval x).1.1 (hval x).1.2).1,hr,hcost,rfl,hgain.trans (le_max_right _ _),?_⟩
  intro hε
  have hW : ContMDiff I₀ 𝓘(ℝ) ∞ W := (profilePhi_smooth a d).exp.contMDiff.comp hφ
  let e := stdOrthonormalBasis ℝ (TangentSpace I₀ x)
  exact scale_on_manifold hφ hW (fun _ => Real.exp_pos _) hρ (hk.trans hstrict)
    hC₀ hBC hprof h16 hjets hs.continuousOn hi hme hz hb hpos he e hD'.le hε
    (Real.sqrt_nonneg _) (by linarith only [h4R,hr]) (hp r hr)
    (by linarith only [hp']) hsl (hvar e)

set_option maxHeartbeats 2800000 in
/-- The complete smooth estimate (MA, Theorem 1.2(ii)) with the
normalizing constant and both suprema in a single bound. -/
theorem smooth_dini_bound (hdim : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (R K_F : ℝ) (Ω : ℝ → ℝ) (hD : DiniAt Ω R (1/2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      ContMDiff I₀ 𝓘(ℝ) ∞ φ → (∀ x, |F x| ≤ K_F) → IsDataModulus F Ω R →
      ∃! τ, TraceDensity n hw hχ φ τ ∧
        |b| + (⨆ x, |φ x|) + (⨆ x, ‖mfderiv I₀ 𝓘(ℝ) φ x‖) +
          hessianSup (E:=E) φ + (⨆ x, τ x) ≤ C := by
  by_cases hex : ∃ F : M → ℝ, IsDataModulus F Ω R
  · obtain ⟨_,hR,hR',hnn,hm,_,hΩ,_⟩ := hex
    have hm' := hm.mono (Ioc_subset_Icc_self (a:=0) (b:=R))
    have hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t := fun t h => hnn t (Ioc_subset_Icc_self h)
    obtain ⟨T,hT,hest⟩ := uniform_smooth_estimate_exact hdim hn hj hw hχ hg hR hR'
      hm' hΩ₀ hΩ hD K_F
    obtain ⟨L,hL,hc⟩ := dini_c1 hdim hn hj hw hχ hg R K_F Ω (dini_half_implies_one hR hm' hΩ₀ hD)
    refine ⟨L+T+T,by positivity,?_⟩
    intro φ F b hu hφ hF hmod
    obtain ⟨hH,τ,hτ,ht⟩ := hest φ F b hu hφ hF hmod
    exact ⟨τ,⟨hτ,add_le_add (add_le_add (hc φ F b hu hF hmod) hH) ht⟩,
      fun _ he => (trace_exists hdim hj hw hχ φ).unique he.1 hτ⟩
  · exact ⟨1,zero_lt_one,fun _ F _ _ _ _ hF => (hex ⟨F,hF⟩).elim⟩

end MAKH.Profile
