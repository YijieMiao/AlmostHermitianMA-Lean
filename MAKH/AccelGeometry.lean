module
public import MAKH.AccelStationary
public import MAKH.AccelScales

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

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

open MAKH.TwoPoint
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 9000000 in
/-- Lemma 3.3 in local L-units. The parameters are fixed before the solution,
the centre and the orbit. The bounds hold for any choice of the parallel
development defining the second variation. Both the complex isometry of the
coordinates and the matrix integral are included. -/
theorem geometry (hdim : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {A G B : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B) :
    ∃ a d : ℝ, 0 < a ∧ 0 < d ∧ ∀ M₀ : ℝ, ∃ δ k C H₀ : ℝ,
    0 < δ ∧ 0 < k ∧ 0 < C ∧ 0 < H₀ ∧
    ∀ {φ F : M → ℝ} {b m r ρ R R₀ : ℝ} {Ω θ : ℝ → ℝ},
    solution n hw hχ φ F b → ContMDiff I₀ 𝓘(ℝ) ∞ φ → IsDataModulus F Ω R₀ →
    (∀ y, ‖mvfderiv I₀ φ y‖ ≤ G) →
    ∀ (x : M) (h : ℝ → TangentSpace I₀ x), -M₀ ≤ φ x → φ x ≤ 0 →
    ContinuousOn h S₀ → (∫ z,h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
    cost intervalLaw id B h = r^2 → r ∈ Ioo 0 R → 4*r ≤ R₀ → r < δ → 8*r ≤ ρ →
    ContDiffOn ℝ ∞ θ (Ioi 0) → Monotone θ → IntegrableOn (fun t => θ t/t) (Ioc 0 R) →
    0 ≤ θ r → 1 ≤ 2-θ r → |r * deriv θ r| ≤ 1 →
    let w := fun y => profilePhi a d (φ y)
    let p := 2-θ r
    let q := r * deriv (fun t => 2-θ t) r
    let ξ := fderiv ℝ (base (I:=I₀) w x) 0
    let L := m * Real.exp (w x) * Real.exp (-gaugeI θ r)
    let s := 1 + a * Real.exp (-d*φ x) * (L*r^2)
    let H := Paired.chosen (J x) (nablaJ J x) ξ p h
    IsGreatest (paperValues (I:=I₀) φ (fun y => Real.exp (w y)) θ B ρ) m →
    paperRatio (I:=I₀) φ (fun y => Real.exp (w y)) θ B x h = m → k ≤ L →
    (∀ y : M, dist x y ≤ 4*r → ∀ Y Z : TangentSpace I₀ y,
      |hessian I₀ φ y Y Z| ≤ A*L*‖Y‖*‖Z‖) →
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
      Real.log ((s • A₀).det.re / N.det.re) ≤ C*(L*r^2+Ω r+r) := by
  obtain ⟨B₁,K₁,ρ₁,hB₁,hK₁,hρ₁,hfam⟩ := Orbit.radial_family_full hj hw hm
  obtain ⟨D,ρ₂,hD,hρ₂,hdr⟩ := drift_control hj hw hm hA hG hB₁.le hK₁.le
  obtain ⟨C,ρ₃,hC,hρ₃,hpair⟩ := pair_error hj hw hm hA hG hB₁.le hK₁.le hD.le
  obtain ⟨N,hN,hn⟩ := corrected_metric hj hw hm
  let K := absorptionConstant B C N
  have hK : 0 ≤ K := absorption_nonneg hB hC.le hN.le
  let a := 2*(K+1)
  let d := 2*K^2+1
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < d := by unfold d; positivity
  refine ⟨a,d,ha,hd,?_⟩
  intro M₀
  let Λ := a * Real.exp (d*M₀)
  let G₂ := Λ*G
  have hΛ : 0 < Λ := by unfold Λ; positivity
  have hG₂ : 0 ≤ G₂ := mul_nonneg hΛ.le hG
  obtain ⟨δi,hδi,hstat⟩ := stationary (E:=E) (M:=M)
  obtain ⟨δj,k,hδj,hk,hsmall⟩ := scales hK hG₂
  obtain ⟨C₁,δm,hC₁,hδm,hdet⟩ := projected_gap hdim hj hw hχ hm hG₂ hΛ.le
  refine ⟨min (ρ₁/4) (min (ρ₂/4) (min ρ₃ (min (δi/8) (min δj δm)))),k,C₁,4*(2*G₂+N/2),
    by positivity,hk,hC₁,by positivity,?_⟩
  intro φ F b m r ρ R R₀ Ω θ hsol hφ hmod hg x h h₀ hφx hh hz hs he hr h4R hr' h8ρ
    hθ hθ' hi hpos hp hder w p q ξ L s H hmax hvalue hL hℓ
  simp only [lt_min_iff] at hr'
  obtain ⟨hr₁,hr₂,hr₃,hri,hrj,hrm⟩ := hr'
  have hr₁' : 4*r < ρ₁ := by linarith only [hr₁]
  have hr₂' : 4*r < ρ₂ := by linarith only [hr₂]
  have hri' : 8*r ≤ δi := by linarith only [hri]
  have hL' := hk.trans_le hL
  have ho (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hm,← hm,hj.2,map_neg,
      hw.2.1,neg_neg]
  obtain ⟨hLam,hξ⟩ := weight_bounds hφ ha hd h₀ (hg x)
  change ‖ξ‖ ≤ G₂ at hξ
  obtain ⟨hlin,hassign⟩ := real_assignment (d:=nablaJ J x) ho hξ (hn x).1 hN.le hp hh hz hs
  obtain ⟨P,U,hP,h0,hv,hpc,huc,hb⟩ := hfam (s:=S₀) isCompact_Icc x h hh
    (fun z hz => (hs z hz).trans_lt hr₁')
  let T : ∀ z, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (riemannianExp I₀ M x (h z)) :=
    fun z => (P z 1).comp (MAKH.Transport.T (J x) ξ p (h z) (U z)).toLinearMap
  refine ⟨hlin,hassign,T,?_,?_⟩
  · intro z hzs X
    let V := MAKH.Transport.V (J x) ξ p (h z)
    change J (riemannianExp I₀ M x (h z)) (P z 1 (U z (X + V X))) =
      P z 1 (U z (J x X + V (J x X)))
    rw [((hb z hzs).1 _).2,map_add (J x)]
    have hV : J x (V X) = V (J x X) := MAKH.Transport.V_complex (hj.2 x) ξ p (h z) X
    rw [hV]
  intro P₀ hP₀ Q
  have hw' : ContMDiff I₀ 𝓘(ℝ) ∞ w := (profilePhi_smooth a d).contMDiff.comp hφ
  have hst := hstat hφ hw' hh hs hz hr hri' h8ρ he hθ hθ' hi hmax hvalue P₀ hP₀
  have hQ (X) : 0 ≤ Q X := (hst X).2.2 H (hassign X).1 (hassign X).2.1
  refine ⟨hQ,?_⟩
  have hs₀ : 0 < s := by unfold s; positivity
  have hsΛ : s-1 ≤ Λ*(L*r^2) := by
    unfold s
    rw [add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_right hLam (by positivity)
  apply hdet hsol hmod hr.1 hrm h4R hL'.le hs₀ hsΛ x h hh hz hs P U hP
    (fun z hzs => (hb z hzs).1) (fun X => hpc _ (huc.clm_apply continuousOn_const))
    ξ hp hξ (fun X => Q X + Q (J x X))
  intro X hX
  refine ⟨add_nonneg (hQ X) (hQ _),?_⟩
  let t := |ξ X|+|ξ (J x X)|
  have ht : t ≤ 2*G₂ := by
    have hf (Y : TangentSpace I₀ x) (hY : ‖Y‖ = 1) : |ξ Y| ≤ G₂ := by
      rw [← Real.norm_eq_abs]
      exact (ξ.le_opNorm Y).trans (by rw [hY,mul_one]; exact hξ)
    exact (add_le_add (hf X hX) (hf _ ((ho X).trans hX))).trans_eq (two_mul _).symm
  obtain ⟨hξ₁,hL₁,htt,htL,habs⟩ := hsmall hr.1 hrj hL (t:=t) (by unfold t; positivity) ht
  have hξr := (mul_le_mul_of_nonneg_left hξ hr.1.le).trans hξ₁
  obtain ⟨hcu,heu,_⟩ := hst (raw J x X X)
  obtain ⟨hc',hg'⟩ := hdr x h hr.1 hr₂' hh hz hs P U hP h0 hv hpc huc hb ξ hp hL₁
    P₀ hP₀ φ hφ hg hℓ X hX htt htL hcu heu
  have hEnd := hpair x h hr.1 hr₃ hh hz hs P U hP h0 hpc huc hb ξ hξr hp hL₁
    P₀ hP₀ φ hφ (hg x) hℓ X hX hc' hg'
  obtain ⟨_,_,_,_,hqe,hq'⟩ := OrbitCenter.quadratic_gauge hr hθ hθ' hi
  have hqm : -1 ≤ q := by
    change q = -r * deriv θ r at hqe
    linarith only [hqe,(abs_le.mp hder).2]
  have hdp : 2*K^2 ≤ d := le_add_of_nonneg_right zero_le_one
  exact radial_absorption hj hw hm hφ hφx hB hC.le hN.le (hn x).1 hr.1 hL' hp
    (sub_le_self _ hpos) hqm hq' hh hs he (le_refl a) hdp hd P₀ X hX
    (∫ z,endProjected J φ x h P U ξ p z X ∂intervalLaw) habs hEnd

end MAKH.Accel
