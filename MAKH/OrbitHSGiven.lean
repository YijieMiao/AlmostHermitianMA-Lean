module
public import MAKH.OrbitHSRadial
public import MAKH.OrbitHSFiber
public import MAKH.OrbitHSDeficit
public import MAKH.AccelGeometry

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
open MAKH.Riemannian MAKH.AH MeasureTheory MAKH.Accel
open scoped RealInnerProductSpace Real
open MAKH.Paired (law_int ae_segment)
local notation "S₀" => MAKH.Paired.segment

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open MAKH.Paired (matVal)
open MAKH.OrbitCenter (base)
variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000 in
/-- Lemma 3.4 as a direct consequence of the geometric comparison of
Lemma 3.3. Its constants are uniform in the solution and the maximizing
pair. The scale σ denotes the actual value Ω(r). -/
theorem spread_given_geometry (hj : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {n : ℕ} {A G B a d C M₀ : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B)
    (ha : 0 < a) (hd : 0 < d) (hC : 0 ≤ C) :
    ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧
    ∀ {φ : M → ℝ} {m r ρ R σ : ℝ} {θ : ℝ → ℝ},
    ContMDiff I₀ 𝓘(ℝ) ∞ φ →
    (∀ y, ‖mvfderiv I₀ φ y‖ ≤ G) →
    ∀ (x : M) (h : ℝ → TangentSpace I₀ x), -M₀ ≤ φ x →
    ContinuousOn h S₀ → (∫ z,h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
    cost intervalLaw id B h = r^2 → r ∈ Ioo 0 R → 0 ≤ σ → r ≤ 1 → r < δ → 8*r ≤ ρ →
    ContDiffOn ℝ ∞ θ (Ioi 0) → Monotone θ → IntegrableOn (fun t => θ t/t) (Ioc 0 R) →
    0 < θ r → 1 ≤ 2-θ r → |r * deriv θ r| ≤ 1 →
    let w := fun y => profilePhi a d (φ y)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let ξ := fderiv ℝ (base (I:=I₀) w x) 0
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    let s := 1 + a * Real.exp (-d*φ x) * (L*r^2)
    let H := Paired.chosen (J x) (nablaJ J x) ξ p h
    IsGreatest (paperValues (I:=I₀) φ (fun y => Real.exp (w y)) θ B ρ) m →
    paperRatio (I:=I₀) φ (fun y => Real.exp (w y)) θ B x h = m → 1 ≤ L →
    (∀ y : M, dist x y ≤ 8*r → ∀ Y Z : TangentSpace I₀ y,
      |hessian I₀ φ y Y Z| ≤ A*L*‖Y‖*‖Z‖) →
    ∀ {H₀ : ℝ}, (IsLinearMap ℝ H ∧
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
      Real.log ((s • A₀).det.re / N.det.re) ≤ C*(L*r^2+σ+r)) →
    ∀ {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ (TangentSpace I₀ x)),
      fiberSpread e (base (I:=I₀) φ x) h ≤ K*L*√(σ+r) := by
  obtain ⟨G₁,U,η,hG₁,hU,hη,hjet⟩ := spread_jet (M:=M) (E:=E) hG hA
  obtain ⟨D,hD,hD'⟩ := central_bound hj hw hg hU hG₁
  let Λ := a * Real.exp (d*M₀)
  have hΛ : 0 < Λ := by unfold Λ; positivity
  let A' := C*(4*G₁+1)*(1+Λ*(4*G₁))*D
  have hA' : 0 ≤ A' := by unfold A'; positivity
  obtain ⟨K,δ,hK,hδ,hrd⟩ := spread_of_radial hj hw hg hA' hB hU hG₁ (mul_nonneg hΛ.le hG)
  refine ⟨K,min δ η,hK,lt_min hδ hη,?_⟩
  intro φ m r ρ R σ θ hφ hgrad x h hlow hh hz hb hc hr hσ hr₁ hrδ hrρ hs hmo hi hp hp' hq
    w p q ξ L s H hm he hL hlocal H₀ hgeo ι inst e
  obtain ⟨hrδ',hrη⟩ := lt_min_iff.mp hrδ
  have hLL := zero_lt_one.trans_le hL
  have hmpos : 0 < m := by
    by_contra! h
    have ht : L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos _).le) (Real.exp_pos _).le
    exact hLL.not_ge ht
  obtain ⟨hl,hξ⟩ := weight_bounds hφ ha hd hlow (hgrad x)
  have hw' : ContMDiff I₀ 𝓘(ℝ) ∞ w := (profilePhi_smooth a d).contMDiff.comp hφ
  have hjet' := hjet hφ hgrad hL hrη hlocal
  have hr₀ := hr.1
  have hr₈ : 0 < 8*r := by positivity
  have hu := hjet' 0 (by rw [norm_zero]; exact hr₈.le)
  have hcent := hD' hφ x L hL hu.1 hu.2
  have hgain : L*r ≤ 4*G₁ := gain_from_sup (W:=fun y => Real.exp (w y)) (x:=x) hφ (show 0 < Real.exp (w x) from Real.exp_pos _)
    hG₁ hr₀ hr₈ hh (fun z hz => ⟨(hb z hz).trans (by linarith only [hr₀]),hb z hz⟩) hc he
    (fun v hv => (hjet' v hv).1)
  choose P hP using fun X : TangentSpace I₀ x => Accel.radial_exists (x:=x) X
  obtain ⟨_,_,T,_,ht⟩ := hgeo
  obtain ⟨_,f,A₀,N,_,_,hA₀,hprojected,_,_,hQ,hN,hle,_,hlog⟩ := ht P hP
  have hm' : 0 < s := by unfold s; positivity
  have hrad (X : TangentSpace I₀ x) (hX : ‖X‖ = 1) :
      radialValue x φ w B r p q L h H P X +
      radialValue x φ w B r p q L h H P (J x X) ≤ A'*L*(σ+r) := by
    have hv : 2*matVal A₀ (f X) ≤ D*L := (hprojected X).trans_le (hcent X hX)
    apply (hQ X hX).2.trans
    apply (Paired.absolute_gap (δ:=C*(L*r^2+σ+r)) hA₀ hm' hN hle (by positivity) hlog hv).trans
    exact Paired.gap_scale (l:=a*Real.exp (-d*φ x)) hC hG₁ hD.le (by positivity) hl hLL.le hr₀ hr₁ hσ hgain
  exact hrd hφ hw' hh hb hz hr hrδ' hrρ hr₁ hσ hc hs hmo hi hm hmpos he hp
    (by linarith only [hp']) hq hL hjet' hξ P hP hrad e

end MAKH.Profile
