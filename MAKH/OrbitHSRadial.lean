module

public import MAKH.OrbitRadial
public import MAKH.OrbitCentral
public import MAKH.UnitaryMetric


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


set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

/-- The mixed estimate for actual maximizers, in any orthonormal basis.
The sole remaining horizontal input is the paired *radial* inequality.
Neither a vertical comparison nor a mixed bound is an assumption. -/
theorem spread_of_radial (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {A B C G₁ G₂ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hG₁ : 0 ≤ G₁)
    (hG₂ : 0 ≤ G₂) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
    ∀ {φ w : M → ℝ} {θ : ℝ → ℝ} {m r R σ ρ : ℝ} {x : M} {h : ℝ → TangentSpace I₀ x},
    ContMDiff I₀ 𝓘(ℝ) ∞ φ → ContMDiff I₀ 𝓘(ℝ) ∞ w →
    ContinuousOn h Paired.segment → (∀ z ∈ Paired.segment, ‖h z‖ ≤ 4*r) →
    (∫ z,h z ∂intervalLaw) = 0 → r ∈ Ioo 0 R → r < δ → 8*r ≤ ρ → r ≤ 1 → 0 ≤ σ →
    cost intervalLaw id B h = r^2 → ContDiffOn ℝ ∞ θ (Ioi 0) → Monotone θ →
    IntegrableOn (fun t => θ t/t) (Ioc 0 R) →
    IsGreatest (paperValues (I:=I₀) φ (fun y => Real.exp (w y)) θ B ρ) m → 0 < m →
    paperRatio (I:=I₀) φ (fun y => Real.exp (w y)) θ B x h = m →
    0 < θ r → θ r ≤ 1 → |r * deriv θ r| ≤ 1 →
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let U := base (I:=I₀) φ x
    let W := base (I:=I₀) w x
    let H := Paired.chosen (J x) (nablaJ J x) (fderiv ℝ W 0) p h
    1 ≤ L → (∀ v, ‖v‖ ≤ 8*r → ‖fderiv ℝ U v‖ ≤ G₁ ∧ ‖Jet.d2 U v‖ ≤ 2*C*L) →
    ‖fderiv ℝ W 0‖ ≤ G₂ →
    ∀ (P : ∀ X : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
      TangentSpace I₀ (maximalGeodesic I₀ M x X t)), (∀ X, Accel.Radial X (P X)) →
    (∀ X, ‖X‖ = 1 → radialValue x φ w B r p q L h H P X +
      radialValue x φ w B r p q L h H P (J x X) ≤ A*L*(σ+r)) →
    ∀ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I₀ x)),
      fiberSpread e U h ≤ K*L*√(σ+r) := by
  obtain ⟨S,D,hS,hD,hu⟩ := uniform_cov_frames (I:=I₀) (M:=M)
  obtain ⟨N,hN,hcorr⟩ := corrected_metric hj hw hg
  let T₁ := (4*C+G₁)*D*4
  let M₁ := (2*G₂+N/2+D)*4
  have hT : 0 ≤ T₁ := by unfold T₁; positivity
  have hM : 0 ≤ M₁ := by unfold M₁; positivity
  let K := Paired.varianceConstant (Module.finrank ℝ E) A B (2*C) M₁ G₂ 2 T₁
  have hK : 0 ≤ K := by unfold K Paired.varianceConstant; dsimp only; positivity
  refine ⟨K+1,S/8,by positivity,by positivity,?_⟩
  intro φ w θ m r R σ ρ x h hφ hw' hh hb' hz hr hδ hdρ hr₁ hσ hc hs hmo hi hm hmpos he hp hp' hq
    L p q U W H hL hH hg' P hP hrad ι inst e
  let δ := 8*r
  have hd : 0 < δ := by unfold δ; exact mul_pos (by norm_num) hr.1
  have hdS : δ ≤ S := by unfold δ; linarith only [hδ]
  obtain ⟨F,hF,hcov,hmix⟩ := hu x
  have hFr : SmoothFrame δ F := ⟨hF.1,fun X hX => hF.2 X (hX.trans_le hdS)⟩
  have hb (z) (hz : z ∈ Paired.segment) : ‖h z‖ ≤ δ/2 := (hb' z hz).trans (by unfold δ; linarith only)
  obtain ⟨Y,hY⟩ := radial_test hj hw hg hFr hd hdρ hφ hw' hh hb hb' hz hr hc hs hmo hi hm he
    hD.le hcov (hcorr x).1 (by linarith only [hp']) hg' P hP
  have hj' (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,map_neg,
      hw.2.1,neg_neg]
  have hε : r ≤ √(σ+r) := Real.le_sqrt_of_sq_le (by nlinarith only [hσ,hr.1,hr₁])
  have hcι : Fintype.card ι = Module.finrank ℝ E :=
    (Module.finrank_eq_card_basis e.toBasis).symm
  have hLL : 0 < L := zero_lt_one.trans_le hL
  have hres := spread_of_comparison e hFr hd hdρ hφ hw' hh hb hz hr hc hs hmo hi hm hmpos he hp hp'
    hε hA hB (show 0 ≤ 2*C by positivity) hM hG₂ (by norm_num : (0:ℝ) ≤ 2) hT (J x) hj' Y
    (fun X hX => ⟨(hY X hX).1,(hY X hX).2.1,(hY X hX).2.2.1⟩)
    (fun z hz => (hH _ ((hb z hz).trans (by change δ/2 ≤ δ; linarith only [hd]))).2) hg'
    (beta_bound hr hs hmo hi hp hp' hq)
  apply le_trans (b:=K*L*√(σ+r)) _ (by gcongr; linarith only)
  rw [hcι] at hres
  apply hres
  · intro X hX
    rw [(hY X hX).2.2.2,(hY (J x X) ((hj' X).trans hX)).2.2.2,
      Real.sq_sqrt (add_nonneg hσ hr.1.le)]
    exact hrad X hX
  intro X hX
  obtain ⟨g,hg''⟩ := hmix φ hφ G₁ (2*C*L) δ hdS
    (hH 0 (by simpa using hr.1.le)).1 (fun v hv => (hH v hv.le).2) X hX
  refine ⟨g,?_⟩
  intro z hz' Z
  apply (hg'' (h z) ((hb z hz').trans_lt (half_lt_self hd)) Z).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have h1 : 2*(2*C*L)+G₁ ≤ (4*C+G₁)*L := by
    linarith only [mul_le_mul_of_nonneg_left hL hG₁]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right h1 hD.le) (hb' z hz') (norm_nonneg _)
    (by positivity)).trans
  change _ ≤ T₁ * L * r
  unfold T₁
  exact le_of_eq (by ring)

end MAKH.Profile
