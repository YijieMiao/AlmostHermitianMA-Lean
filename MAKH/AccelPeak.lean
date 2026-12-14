module
public import MAKH.AccelGeometry
public import MAKH.OrbitTransportHessian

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

omit [ConnectedSpace M] [IsRiemannianManifold I₀ M] [CompactSpace M] in
private theorem weight_ball {a d G Z : ℝ} (ha : 0 < a) (hd : 0 < d) (hG : 0 < G) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ {φ : M → ℝ}, (∀ x, φ x ∈ Icc (-Z) 0) →
    (∀ x y, |φ x-φ y| ≤ G*dist x y) →
    ∀ x y : M, dist x y ≤ 8*τ →
      Real.exp (profilePhi a d (φ y)) ≤ 2*Real.exp (profilePhi a d (φ x)) := by
  let P (s : ℝ) := Real.exp (profilePhi a d s)
  let l := Real.exp (-(a/d)*(Real.exp (d*Z)-1))
  have hl : 0 < l := Real.exp_pos _
  have hp : ContinuousOn P (Icc (-Z) 0) := (profilePhi_smooth _ _).exp.continuous.continuousOn
  obtain ⟨δ,hδ,hc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hp) l hl
  refine ⟨δ/(16*G),by positivity,?_⟩
  intro φ hv hg x y hxy
  have h : dist (φ x) (φ y) < δ := by
    rw [Real.dist_eq]
    have he : G * (8*(δ/(16*G))) = δ/2 := by field_simp; norm_num
    exact (hg x y).trans_lt ((mul_le_mul_of_nonneg_left hxy hG.le).trans_lt
      (he.trans_lt (half_lt_self hδ)))
  have h' := hc _ (hv x) _ (hv y) h
  rw [Real.dist_eq] at h'
  have hx : l ≤ P (φ x) := (profile_weight_interval a d Z _ ha hd (hv x).1 (hv x).2).1
  change P (φ y) ≤ 2*P (φ x)
  linarith only [hx,(abs_lt.mp h').1]

set_option maxHeartbeats 11000000 in
/-- MA Lemma 3.3. One fixed choice of the weight works for all admissible
solutions and every maximizing pair at sufficiently large weighted
Hessian peak. Shrinking the requested test scale only increases the
threshold. No derivative control on the data is assumed. -/
theorem lemma_3_3 (hdim : Module.finrank ℝ E = 2*n) (hn : 0 < n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {R : ℝ} (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hΩ₀ : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (hD : DiniAt Ω R (1/2)) (K_F : ℝ) :
    ∃ B C₀ A G M₀ : ℝ, 0 < B ∧ 0 < C₀ ∧ 8*C₀+4 < B ∧ 0 < A ∧ 0 < G ∧ 0 < M₀ ∧
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ (Ioi 0) ∧ Monotone θ ∧ (∀ t, 0 < t → 0 < θ t) ∧
      IntegrableOn (fun t => θ t / t) (Ioc 0 (R/2)) ∧
      (fun t => √(Ω t + t)) =o[𝓝[>] 0] θ ∧
      Tendsto (fun t => t * deriv θ t) (𝓝[>] 0) (𝓝 0) ∧
    ∃ a d ρ C H₀ G₁ : ℝ, 0 < a ∧ 0 < d ∧ 0 < ρ ∧ 0 < C ∧ 0 < H₀ ∧ 0 ≤ G₁ ∧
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
    let q := r * deriv (fun t => 2-θ t) r
    let ξ := fderiv ℝ (base (I:=I₀) w x) 0
    let L := m * W x * Real.exp (-gaugeI θ r)
    let s := 1 + a * Real.exp (-d*φ x) * (L*r^2)
    0 < r ∧ r < η ∧ 8*r ≤ ρ ∧ 4*r ≤ R ∧ r ≤ 4*G₁/K ∧
    1 ≤ p ∧ 1 ≤ p*Real.exp (-gaugeI θ r) ∧ |r*deriv θ r| ≤ 1 ∧ K * W x ≤ 4*L ∧ 1 ≤ L ∧ L*r ≤ 4*G₁ ∧
    (∀ y : M, dist x y ≤ 8*r → ∀ Y Z : TangentSpace I₀ y,
      |hessian I₀ φ y Y Z| ≤ A*L*‖Y‖*‖Z‖) ∧
    (∀ v, ‖v‖ ≤ ρ → ‖fderiv ℝ (base (I:=I₀) φ x) v‖ ≤ G₁ ∧
      ‖Jet.d2 (base (I:=I₀) φ x) v‖ ≤ 2*(2*C₀)*L) ∧
    ∃ h : ℝ → TangentSpace I₀ x, h =ᵐ[intervalLaw] u ∧
    (∀ z ∈ S₀, ContDiffAt ℝ ∞ h z ∧ ‖h z‖ ≤ 4*r ∧ ‖deriv h z‖ ≤ 4*r) ∧
    (∫ z,h z ∂intervalLaw) = 0 ∧ cost intervalLaw id B h = r^2 ∧
    paperRatio (I:=I₀) φ W θ B x h = m ∧
    let H := Paired.chosen (J x) (nablaJ J x) ξ p h
    IsLinearMap ℝ H ∧
    (∀ X, ContinuousOn (H X) S₀ ∧ (∫ z,H X z ∂intervalLaw) = 0 ∧
      ∀ z ∈ S₀, ‖H X z‖ ≤ H₀*r*‖X‖) ∧
    ∃ T : ∀ z, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x (h z)),
    (∀ z ∈ S₀, ∀ X, J (riemannianExp I₀ M x (h z)) (T z X) = T z (J x X)) ∧
    ∀ P₀ : ∀ Z : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
      TangentSpace I₀ (maximalGeodesic I₀ M x Z t), (∀ Z, Radial (x:=x) Z (P₀ Z)) →
    let Q := radialValue x φ w B r p q L h H P₀
    (∀ X, 0 ≤ Q X) ∧
    ∃ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (A₀ N : Matrix (Fin n) (Fin n) ℂ),
      (∀ X, f (J x X) = Complex.I • f X) ∧ (∀ X, matVal 1 (f X) = ‖X‖^2) ∧
      A₀.PosDef ∧ (∀ X, 2*matVal A₀ (f X) = projected J φ x X) ∧
      (∀ X, 2*matVal N (f X) =
        ∫ z,projected J φ (riemannianExp I₀ M x (h z)) (T z X) ∂intervalLaw) ∧
      (∃ W : ℝ → Matrix (Fin n) (Fin n) ℂ, ContinuousOn W S₀ ∧ N = (∫ z,W z ∂intervalLaw) ∧
        ∀ z ∈ S₀, ∀ X, 2*matVal (W z) (f X) =
          projected J φ (riemannianExp I₀ M x (h z)) (T z X)) ∧
      (∀ X, ‖X‖ = 1 → 0 ≤ Q X + Q (J x X) ∧
        Q X + Q (J x X) ≤ 2*matVal (s • A₀ - N) (f X)) ∧
      N.PosDef ∧ N ≤ s • A₀ ∧
      0 ≤ Real.log ((s • A₀).det.re / N.det.re) ∧
      Real.log ((s • A₀).det.re / N.det.re) ≤ C*(L*r^2+Ω r+r)) := by
  have hD₁ := dini_half_implies_one hR hm hΩ₀ hD
  obtain ⟨B,C₀,hB,hC₀,hBC,hprofile⟩ := dini_profile_with_controls hdim hn hj hw hχ hg hR hR'
    hm hΩ₀ hΩ hD₁ K_F
  obtain ⟨hmo,hl',hi'⟩ := (scale_inputs hR hm hΩ₀).2 hD
  obtain ⟨θ,hs,hmon,hp,hi,ho,ht,hgain,_⟩ := scale_lemma hR hmo hl' hi'
  obtain ⟨σ,hσ,hσR,hslope⟩ := gauge_slope_window (half_pos hR) (hmon.monotoneOn _)
    (fun t h => (hp t h.1).le) hi
  obtain ⟨σ',hσ',hslow⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (ht.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num)))
  obtain ⟨G,hG,hgrad⟩ := (global_estimates hdim hn hj hw hχ hg hR hR' hm hΩ₀ hΩ K_F).2 hD₁
  obtain ⟨Z,hZ,hzero⟩ := uniform_zero_order hdim hj hw hχ K_F
  obtain ⟨A,hA,hlocal⟩ := Orbit.hessian_in_units hj hw hg hχ hG.le n
  obtain ⟨a,d,ha,hd,hwgt⟩ := geometry hdim hj hw hχ hg hA.le hG.le hB.le
  obtain ⟨δ,k,C,H₀,hδ,hk,hC,hH₀,hgeom⟩ := hwgt Z
  obtain ⟨ρ,G₁,N,hρ,hG₁,hN,hmx⟩ := hprofile θ _ (half_pos hR) hs.continuousOn
    (hmon.monotoneOn _) (fun t h => (hp t h.1).le) hi hgain (profilePhi a d) (profilePhi_smooth _ _)
  obtain ⟨τ,hτ,hball⟩ := weight_ball (M:=M) (Z:=Z) ha hd hG
  let w₀ := Real.exp (-(a/d)*(Real.exp (d*Z)-1))
  have hw₀ : 0 < w₀ := Real.exp_pos _
  refine ⟨B,C₀,A,G,Z,hB,hC₀,hBC,hA,hG,hZ,θ,hs,hmon,hp,hi,ho,ht,
    a,d,ρ,C,H₀,G₁,ha,hd,hρ,hC,hH₀,hG₁,?_⟩
  intro η hη
  let ε := min η (min δ (min (ρ/8) (min (R/4) (min σ (min σ' τ)))))
  have hε : 0 < ε :=
    lt_min hη (lt_min hδ (lt_min (by positivity) (lt_min (by positivity)
      (lt_min hσ (lt_min hσ' hτ)))))
  let P := max N (max (4*G₁/ε) (4*(1+k)/w₀))
  have hP : 0 < P := lt_max_of_lt_left hN
  refine ⟨P,hP,?_⟩
  intro φ F b hu hφ hF hmod w W K m
  obtain ⟨hlip,hg'⟩ := hgrad φ F b hu hF hmod
  have hval (y) : φ y ∈ Icc (-Z) 0 := ((hzero φ F b hu hF).2 y).1
  have hG' (y) := mvf_bound (hg' y)
  have hW : ContMDiff I₀ 𝓘(ℝ) ∞ W := (profilePhi_smooth a d).exp.contMDiff.comp hφ
  have hw' (x) : 0 < W x := Real.exp_pos _
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨l,hl⟩ := tangent_peak_exists hφ hW hw'
  have hpeak := hessianValues_eq hφ hW hw'
  have hK : IsGreatest (tangentPeaks (I:=I₀) φ W) K := by
    unfold K
    rw [hpeak,hl.csSup_eq]
    exact hl
  have hpK : IsGreatest (hessianValues (I:=I₀) φ W) K := by rwa [hpeak]
  refine ⟨hpK,fun y => ⟨hval y,hG' y,hg' y⟩,?_⟩
  intro hlarge
  obtain ⟨hNK,hεK,hkK⟩ := (max_lt_iff.mp hlarge).imp_right max_lt_iff.mp
  have hK₀ := hP.trans hlarge
  obtain ⟨hprof,hlarge',hder⟩ := hmx φ F b K hu hφ hF hmod hK hNK.le
  obtain ⟨hlo,hhi,hatt,hmax⟩ := paper_profile hφ hprof
  refine ⟨hlo,hhi,hatt,hprof,hlarge',fun y v hv => (hder y v hv).2,?_⟩
  intro x u hme hz hb hpos he r p q ξ L s
  obtain ⟨hrs,h,hhu,hrep⟩ := hmax x u hme hz hb hpos he
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hrε : r < ε := hrs.trans_lt ((div_lt_iff₀ hK₀).mpr (by
    rw [mul_comm ε]; exact (div_lt_iff₀ hε).mp hεK))
  simp only [ε,lt_min_iff] at hrε
  obtain ⟨hrη,hrδ,hrρ,hrR,hrσ,hrσ',hrτ⟩ := hrε
  have h8ρ : 8*r ≤ ρ := by linarith only [hrρ]
  have h4R : 4*r ≤ R := by linarith only [hrR]
  have hr' : r ∈ Ioo 0 (R/2) := ⟨hr,hrσ.trans_le hσR⟩
  obtain ⟨hθr,hsl⟩ := hslope r ⟨hr,hrσ.le⟩
  have hp' : 1 ≤ p := by unfold p; linarith only [hθr]
  have hq : |r * deriv θ r| < 1 := hslow (show r ∈ Ioc 0 σ' from ⟨hr,hrσ'.le⟩)
  have hwx : w₀ ≤ W x ∧ W x ≤ 1 := profile_weight_interval a d Z _ ha hd (hval x).1 (hval x).2
  have hKW : K * W x ≤ 4*L := scaled_weight hK₀ hlo (hw' x) (hp r hr) (Real.exp_pos _) hsl
  have hL₀ : 1+k ≤ L := by
    linarith only [hKW,(div_lt_iff₀ hw₀).mp hkK,mul_le_mul_of_nonneg_left hwx.1 hK₀.le]
  have hL : 1 ≤ L := (le_add_of_nonneg_right hk.le).trans hL₀
  have hA' (y : M) (hy : dist x y ≤ 8*r) :=
    hlocal hu (hφ.of_le (by simp)) hg' hpK.2 hK₀.le hL x y (hw' y)
      (hball hval hlip x y (hy.trans (by gcongr))) hKW
  have hdU (v) (hv : ‖v‖ ≤ ρ) :
      ‖fderiv ℝ (base (I:=I₀) φ x) v‖ ≤ G₁ ∧ ‖Jet.d2 (base (I:=I₀) φ x) v‖ ≤ 2*(2*C₀)*L := by
    obtain ⟨_,h1,h2⟩ := fiber_derivatives hφ hW hw' x v
    unfold base
    rw [h1,h2]
    obtain ⟨hg₁,hh₁⟩ := hder x v hv
    constructor
    · exact (mul_le_mul_of_nonneg_left hg₁ (hw' x).le).trans (mul_le_of_le_one_left hG₁ hwx.2)
    · linarith only [mul_le_mul_of_nonneg_left hh₁ (hw' x).le,mul_le_mul_of_nonneg_left hKW hC₀.le]
  have hh : ContinuousOn h S₀ := fun z hzs => (hrep z hzs).1.continuousAt.continuousWithinAt
  have hc : cost intervalLaw id B h = r^2 :=
    (profile_cost_congr hhu B).trans (Real.sq_sqrt hpos.le).symm
  have hm' : (∫ z,h z ∂intervalLaw) = 0 := (integral_congr_ae hhu).trans hz
  have he' : paperRatio (I:=I₀) φ W θ B x h = m := (paperRatio_congr hhu).trans he
  have hsize (z) (hz' : z ∈ S₀) : ‖h z‖ ≤ 4*r := (hrep z hz').2.1.trans (small_profile hr)
  have hLg : L*r ≤ 4*G₁ := gain_bound hφ (hw' x) hG₁ hr hρ hh
    (fun z hz' => ⟨(hsize z hz').trans (by linarith only [hr,h8ρ]), (hrep z hz').2.1⟩)
    hc he' (fun v hv => (hdU v hv).1)
  refine ⟨hr,hrη,h8ρ,h4R,hrs,hp',hsl,hq.le,hKW,hL,hLg,hA',hdU,h,hhu,?_,hm',hc,he',?_⟩
  · exact fun z hz' => ⟨(hrep z hz').1,hsize z hz',(hrep z hz').2.2.trans (small_profile hr)⟩
  exact hgeom hu hφ hmod hG' x h (hval x).1 (hval x).2 hh hm' hsize hc hr' h4R hrδ h8ρ
    hs hmon hi (hp r hr).le hp' hq.le hatt he' ((le_add_of_nonneg_left zero_le_one).trans hL₀)
    (fun y hy => hA' y (hy.trans (by linarith only [hr])))

end MAKH.Profile
