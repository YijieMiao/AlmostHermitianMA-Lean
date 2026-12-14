module
public import MAKH.AccelMean
public import MAKH.OrbitIntrinsic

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
open MAKH.TwoPoint

private theorem pair_scalar {r L t C D S X Y Z a b c d e : ℝ}
    (hr : 0 < r) (hL : 1 ≤ L) (ht : 0 ≤ t) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hs : S = 2*Z + X + Y + c)
    (hz : Z-1 ≤ (t*(4*r))^2)
    (ha : |a-X| ≤ C*L*r^2*(1+t))
    (hb : |b-Y| ≤ C*L*r^2*(1+t))
    (hc : c ≤ d+e+D*L*r^2*(1+t)) :
    S-2-d-e-(2*C+D+32)*L*r^2*(1+t+(r+L⁻¹)*t^2) ≤ a+b := by
  have hL' := zero_lt_one.trans_le hL
  have hf : (2*C+D)*L*r^2*(1+t)+32*r^2*t^2 ≤ (2*C+D+32)*L*r^2*(1+t+(r+L⁻¹)*t^2) := by
    calc
      _ = (2*C+D)*L*r^2*(1+t)+32*L*r^2*(L⁻¹*t^2) := by field_simp
      _ ≤ (2*C+D+32)*L*r^2*(1+t)+(2*C+D+32)*L*r^2*((r+L⁻¹)*t^2) := by
        have h1 : 2*C+D ≤ 2*C+D+32 := by linarith
        have h2 : (32:ℝ) ≤ 2*C+D+32 := by linarith
        have h3 : L⁻¹ ≤ r+L⁻¹ := by linarith
        gcongr
      _ = _ := by ring
  linarith only [hs,hz,(abs_le.mp ha).1,(abs_le.mp hb).1,hc,hf]
set_option maxHeartbeats 4300000 in
/-- The paired endpoint estimate required by `Profile.radial_absorption`.
The drift bound is the remaining first-order input. No assumption on t²/L
is needed for this implication. -/
theorem pair_error
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {A G B K D : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B) (hK : 0 ≤ K) (hD : 0 ≤ D) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x) {r : ℝ}, 0 < r → r < ρ →
      ContinuousOn h S₀ → (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t))
        (U : ℝ → TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x),
      (∀ z ∈ S₀, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ S₀, ∀ W, P z 0 W = W) →
      (∀ W : ℝ → TangentSpace I₀ x, ContinuousOn W S₀ →
        ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (W z)⟩ :
          TangentBundle I₀ M)) S₀) →
      ContinuousOn U S₀ →
      (∀ z ∈ S₀,
        (∀ W, ‖U z W‖ = ‖W‖ ∧ J (riemannianExp I₀ M x (h z)) (P z 1 (U z W)) =
          P z 1 (U z (J x W))) ∧
        ‖U z - ContinuousLinearMap.id ℝ _‖ ≤ B * ‖h z‖ ∧
        ‖U z - (ContinuousLinearMap.id ℝ _ + MAKH.Transport.R (J x) (nablaJ J x) (h z))‖ ≤
          K * ‖h z‖^2) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p L : ℝ}, r*‖ξ‖ ≤ 1 → 1 ≤ p → 1 ≤ L →
      ∀ P₀ : ∀ Z : TangentSpace I₀ x, ∀ t, TangentSpace I₀ x →ₗ[ℝ]
        TangentSpace I₀ (maximalGeodesic I₀ M x Z t), (∀ Z, Radial (x:=x) Z (P₀ Z)) →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ → ‖mvfderiv I₀ φ x‖ ≤ G →
      (∀ y : M, dist x y ≤ 4*r → ∀ W Z : TangentSpace I₀ y,
        |hessian I₀ φ y W Z| ≤ A*L*‖W‖*‖Z‖) →
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 →
      let H := Paired.chosen (J x) (nablaJ J x) ξ p h
      let R := fun Z z => deriv (deriv (φ ∘ endpoint x Z (P₀ Z) (h z) (H Z z))) 0
      let t := |ξ X|+|ξ (J x X)|
      let Y := fun z => riemannianExp I₀ M x (h z)
      let V := fun z => P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
      let g := fun z => mvfderiv I₀ φ (Y z) (raw J (Y z) (V z) (V z))
      let S := ∫ z, endProjected J φ x h P U ξ p z X ∂intervalLaw
      ContinuousOn g S₀ →
      (∫ z,g z ∂intervalLaw) ≤ mvfderiv I₀ φ x (raw J x X X) +
        L*r^2 * ξ (raw J x X X) + D*L*r^2*(1+t) →
      S - 2 - mvfderiv I₀ φ x (raw J x X X) - L*r^2*ξ (raw J x X X) -
        C*L*r^2*(1+t+(r+L⁻¹)*t^2) ≤
        (∫ z,R X z ∂intervalLaw) + (∫ z,R (J x X) z ∂intervalLaw) := by
  obtain ⟨C,ρ,hC,hρ,hi⟩ := chosen_error hJ hw hm hA hG hB hK
  refine ⟨2*C+D+32,ρ,by positivity,hρ,?_⟩
  intro x h r hr hr' hh hmean hs P U hP h0 hpc huc hb ξ p L hξ hp hL P₀ hP₀ φ hφ hg hℓ X hX
    H R t Y V g S hc hd
  have ho (W : TangentSpace I₀ x) : ‖J x W‖ = ‖W‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hm,← hm,hJ.2,
      map_neg,hw.2.1,neg_neg]
  let T := fun z => MAKH.Transport.T (J x) ξ p (h z) (U z)
  let F := fun Z z => hessian I₀ φ (Y z) (P z 1 (T z Z)) (P z 1 (T z Z))
  have hf (Z : TangentSpace I₀ x) (hZ : ‖Z‖ = 1) :
      ContinuousOn (F Z) S₀ ∧
      |(∫ z, R Z z ∂intervalLaw) - ∫ z,F Z z ∂intervalLaw| ≤
        C*L*r^2*(1+(|ξ Z|+|ξ (J x Z)|)) :=
    (hi x h hr hr' hh hmean hs P U hP h0 hpc huc hb ξ hξ hp hL Z hZ (P₀ Z) (hP₀ Z)
      φ hφ hg hℓ).2
  obtain ⟨hf₁,he₁⟩ := hf X hX
  obtain ⟨hf₂,he₂⟩ := hf (J x X) ((ho X).trans hX)
  rw [hJ.2,map_neg,abs_neg,add_comm |ξ (J x X)|] at he₂
  obtain ⟨_,_,hcT,hf'⟩ := Orbit.fields ho (nablaJ J x) ξ hp hh hmean huc
    (fun z hz W => ((hb z hz).1 W).1) hs
  obtain ⟨_,_,he,hv⟩ := hf' X
  rw [hX,one_pow] at he
  let b := fun z => ‖T z X‖^2
  have hbi : Integrable b intervalLaw := law_int ((hcT.clm_apply continuousOn_const).norm.pow 2)
  have hgi := law_int hc
  have hf₁i := law_int hf₁
  have hf₂i := law_int hf₂
  have hs' : S = 2*(∫ z,b z ∂intervalLaw) + (∫ z,F X z ∂intervalLaw) +
      (∫ z,F (J x X) z ∂intervalLaw) + ∫ z,g z ∂intervalLaw := by
    erw [← integral_const_mul,← integral_add (hbi.const_mul 2) hf₁i,
      ← integral_add ((hbi.const_mul 2).add hf₁i) hf₂i,
      ← integral_add (((hbi.const_mul 2).add hf₁i).add hf₂i) hgi]
    apply integral_congr_ae
    filter_upwards [ae_segment] with z hz
    let Z : TangentSpace I₀ (Y z) := P z 1 (T z X)
    have hn : ‖Z‖ = ‖T z X‖ := by
      unfold Z Y
      rw [riemannianExp_def]
      exact (hP z hz).norm (right_mem_Icc.mpr zero_le_one) _
    have hcomm : J (Y z) (V z) = P z 1 (T z (J x X)) := by
      let A := MAKH.Transport.V (J x) ξ p (h z)
      change J (Y z) (P z 1 (U z (X + A X))) = P z 1 (U z (J x X + A (J x X)))
      rw [((hb z hz).1 _).2,map_add (J x)]
      have hj : J x (A X) = A (J x X) := MAKH.Transport.V_complex (hJ.2 x) ξ p (h z) X
      rw [hj]
    change 2*‖Z‖^2 + F X z +
      hessian I₀ φ (Y z) (J (Y z) (V z)) (J (Y z) (V z)) + g z = _
    rw [hn,hcomm]
    rfl
  exact pair_scalar hr hL (t:=t) (by unfold t; positivity) hC.le hD hs'
    (he.trans_le hv) he₁ he₂ hd

end MAKH.Accel
