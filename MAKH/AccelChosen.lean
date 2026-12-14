module
public import MAKH.AccelReplacement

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
set_option maxHeartbeats 3300000 in
/-- The complete endpoint error in MA Lemma 3.3 for the chosen field.
Transport and the complex correction are arbitrary outputs of
`Orbit.radial_family`. The coefficient and radius precede ξ and p. -/
theorem chosen_error
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {A G B K : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hB : 0 ≤ B) (hK : 0 ≤ K) :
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
      ∀ X : TangentSpace I₀ x, ‖X‖ = 1 → ∀ P₀, Radial (x:=x) X P₀ →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ → ‖mvfderiv I₀ φ x‖ ≤ G →
      (∀ y : M, dist x y ≤ 4*r → ∀ W Z : TangentSpace I₀ y,
        |hessian I₀ φ y W Z| ≤ A*L*‖W‖*‖Z‖) →
      let H := Paired.chosen (J x) (nablaJ J x) ξ p h X
      let R := fun z => deriv (deriv (φ ∘ endpoint x X P₀ (h z) (H z))) 0
      let V := fun z => P z 1 (MAKH.Transport.T (J x) ξ p (h z) (U z) X)
      let Q := fun z => hessian I₀ φ (riemannianExp I₀ M x (h z)) (V z) (V z)
      ContinuousOn R S₀ ∧ ContinuousOn Q S₀ ∧
      |(∫ z,R z ∂intervalLaw) - ∫ z,Q z ∂intervalLaw| ≤ C*L*r^2*(1+(|ξ X|+|ξ (J x X)|)) := by
  obtain ⟨N,hN,hn⟩ := corrected_metric hJ hw hm
  obtain ⟨C,δ,hC,hδ,hblocks⟩ := Orbit.affine_blocks (E:=E) (M:=M)
  obtain ⟨K',ρ,hK',hρ,hi⟩ := replacement (E:=E) (M:=M) (N:=N/2) (C:=C*(1+N/2)+K+B)
    hA hG (by positivity) (by positivity)
  refine ⟨K',min ρ (min δ 1/4),hK',by positivity,?_⟩
  intro x h r hr hr' hh hmean hs P U hP h0 hpc huc hb ξ p L hξ hp hL X hX P₀ hP₀ φ hφ hg hℓ H R V Q
  obtain ⟨hr₁,hr₂⟩ := lt_min_iff.mp hr'
  have hδ' : 4*r < δ := by linarith only [hr₂,min_le_left δ 1]
  have hr₃ : 4*r ≤ 1 := by linarith only [hr₂,min_le_right δ 1]
  have ho (W : TangentSpace I₀ x) : ‖J x W‖ = ‖W‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hm,← hm,hJ.2,
      map_neg,hw.2.1,neg_neg]
  let d := |ξ X|+|ξ (J x X)|
  have hd : d*r ≤ 2 := by
    have ha := ξ.le_opNorm X
    have hb' := ξ.le_opNorm (J x X)
    rw [Real.norm_eq_abs,hX,mul_one] at ha
    rw [Real.norm_eq_abs,ho,hX,mul_one] at hb'
    exact (mul_le_mul_of_nonneg_right (add_le_add ha hb') hr.le).trans (by linarith only [hξ])
  obtain ⟨_,_,hcT,hf⟩ := Orbit.fields ho (nablaJ J x) ξ hp hh hmean huc
    (fun z hz W => ((hb z hz).1 W).1) hs
  have hv : ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (h z) 1,V z⟩ :
      TangentBundle I₀ M)) S₀ := by
    refine (hpc _ (hcT.clm_apply (continuousOn_const (c:=X)))).congr fun z _ => ?_
    dsimp only [V]
    rw [riemannianExp_def]
  have he (z) (hz : z ∈ S₀) :
      let Y : TangentSpace I₀ (maximalGeodesic I₀ M x (h z) 1) :=
        curveVelocity I₀ (endpoint x X P₀ (h z) (H z)) 0
      ‖H z‖ ≤ (d+N/2)*‖h z‖ ∧ ‖V z‖ ≤ 1+d*‖h z‖ ∧
      ‖Y-V z‖ ≤ (C*(1+N/2)+K+B)*‖h z‖^2*(1+d) := by
    intro Y
    have hY := hblocks hP₀ (h z) (H z) ((hs z hz).trans_lt hδ') (hP z hz) (h0 z hz)
    rw [riemannianExp_def x (h z)] at hY
    obtain ⟨hi',h₁,h₂⟩ := hb z hz
    exact Orbit.vector_error ho ξ hp hN.le hB hK hC.le (hn x).1 hX ((hs z hz).trans hr₃)
      (fun Z => (hi' Z).1) h₁ h₂ (P:=P z 1) ((hP z hz).norm (right_mem_Icc.mpr zero_le_one))
      (Y:=Y) hY
  have hQ : Q = fun z => hessian I₀ φ (maximalGeodesic I₀ M x (h z) 1) (V z) (V z) := by
    ext z
    unfold Q
    rw [riemannianExp_def]
  rw [hQ]
  exact hi x h hr hr₁ (by unfold d; positivity) hd hL hh hmean hs X hX P₀ hP₀ H (hf X).1
    V hv he φ hφ hg hℓ

end MAKH.Accel
