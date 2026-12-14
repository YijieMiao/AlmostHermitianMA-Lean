module

import MAKH
import Mathlib.Util.AssertNoSorry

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
set_option maxHeartbeats 4400000

open MeasureTheory Profile


open Module MAKH.Intrinsic


open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 5200000

/- Integration test. No transport data, matrices, or error fields are
given. One radial frame suffices for both the determinant and drift. -/
example [CompactSpace M] [IsRiemannianManifold I₀ M]
    {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ} (hd : Module.finrank ℝ E = 2*n)
    (hj : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C D ρ : ℝ, 0 ≤ C ∧ 0 < D ∧ 0 < ρ ∧
    ∀ {φ F : M → ℝ} {b R R₀ : ℝ} {Ω : ℝ → ℝ}, solution n hw hχ φ F b →
      IsDataModulus F Ω R₀ → R ≤ R₀ → R < ρ →
    ∀ (x : M) (h : ℝ → TangentSpace I₀ x), ContinuousOn h Paired.segment →
      (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ Paired.segment, ‖h z‖ ≤ R) →
    ∃ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
      (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
    (∀ z ∈ Paired.segment, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) ∧
    (∀ z ∈ Paired.segment, ∀ X, P z 0 X = X) ∧
    (∀ z ∈ Paired.segment, ∀ X, ‖U z X‖ = ‖X‖ ∧
      J (riemannianExp I₀ M x (h z)) (P z 1 (U z X)) = P z 1 (U z (J x X))) ∧
    ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, 1 ≤ p → 2*‖ξ‖*R ≤ 1/2 →
    ∃ (f : TangentSpace I₀ x ≃ₗ[ℝ] (Fin n → ℂ)) (A N : Matrix (Fin n) (Fin n) ℂ),
    A.PosDef ∧ N.PosDef ∧
    (∀ X, Paired.matVal 1 (f X) = ‖X‖^2) ∧
    (∀ X, 2*Paired.matVal A (f X) = projected J φ x X) ∧
    (∀ X, 2*Paired.matVal N (f X) =
      ∫ z, endProjected J φ x h P U ξ p z X ∂intervalLaw) ∧
    Real.log A.det.re - Real.log N.det.re ≤ Ω R + C*R + 8*n*(2*‖ξ‖*R)^2 ∧
    ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
      let d := |ξ X|+|ξ (J x X)|
      ∃ W : ℝ → TangentSpace I₀ x, ContinuousOn W Paired.segment ∧
      (∀ z ∈ Paired.segment,
        let T := MAKH.Transport.T (J x) ξ p (h z) (U z)
        P z 1 (W z) = TwoPoint.raw J (riemannianExp I₀ M x (h z)) (P z 1 (T X)) (P z 1 (T X))) ∧
      (∀ z ∈ Paired.segment, ‖W z - TwoPoint.raw J x X X‖ ≤ D*R*(1+d)) ∧
      ‖∫ z, W z - TwoPoint.raw J x X X ∂intervalLaw‖ ≤ D*R^2*(1+d^2) := by
  have ho (x : M) (X : TangentSpace I₀ x) : ‖J x X‖ = ‖X‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hg,← hg,hj.2,
      map_neg,hw.2.1,neg_neg]
  obtain ⟨B,K,ρ,hB,hK,hρ,hfam⟩ := radial_family_full hj hw hg
  obtain ⟨C,hC,hpull⟩ := pullback_family_c2 hd hj hw hχ hg
  obtain ⟨D,hD,hraw⟩ := raw_family hj hw hg hB.le hK.le
  refine ⟨C,D,ρ,hC,hD,hρ,?_⟩
  intro φ F b R R₀ Ω hs hmod hR hr x h hh hm hb
  obtain ⟨P,U,hP,h0,hv,hc,hu,hi⟩ :=
    hfam (s:=Paired.segment) isCompact_Icc x h hh (fun z hz => (hb z hz).trans_lt hr)
  have hU (z) (hz : z ∈ Paired.segment) := (hi z hz).1
  refine ⟨P,U,hP,h0,hU,?_⟩
  intro ξ p hp hξ
  obtain ⟨f,A,Y,V,hn,hA,cY,hY,cV,hmV,hV,hcent,hend⟩ :=
    hpull hs hmod hR x h hh hm hb P U hP hU
      (fun X => hc _ (hu.clm_apply continuousOn_const)) ξ hp
  obtain ⟨hN,hl⟩ := Paired.interval_deficit hA zero_lt_one hY cY cV hmV hV hξ
    (fun z hz => (hend z hz).1)
  let Q := fun z => star (1+V z)*Y z*(1+V z)
  have cI : ContinuousOn (fun z => 1+V z) Paired.segment := continuousOn_const.add cV
  have cQ : ContinuousOn Q Paired.segment := (cI.star.mul cY).mul cI
  refine ⟨f,A,∫ z, Q z ∂intervalLaw,hA,hN,hn,hcent,?_,?_,?_⟩
  · intro X
    rw [Paired.matVal_mean cQ,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Paired.ae_segment] with z hz
    exact (hend z hz).2 X
  · simpa only [one_smul,sub_self,mul_zero,zero_add,Fintype.card_fin,Q] using hl
  intro X hX d
  have hR₀ : 0 ≤ R := (norm_nonneg _).trans (hb 0 (by simp [Paired.segment]))
  have hd' : d*R ≤ 1 := by
    have hx := ξ.le_opNorm X
    have hy := ξ.le_opNorm (J x X)
    rw [ho] at hy
    rw [Real.norm_eq_abs,hX,mul_one] at hx hy
    exact (mul_le_mul_of_nonneg_right (show d ≤ 2*‖ξ‖ by unfold d;linarith only [hx,hy])
      hR₀).trans (hξ.trans (by norm_num))
  exact hraw hh hm hb hP h0 hv hc hu hi ξ hp X hX hd'

end MAKH.Orbit

