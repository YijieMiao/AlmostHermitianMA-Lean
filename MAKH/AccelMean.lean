module
public import MAKH.AccelChosen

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
set_option maxHeartbeats 2100000 in
/-- The two bounds in (acc) and the uniform first-order expansion.
Z is the actual acceleration transported to x. The linear term D is
chosen before the orbit, ξ, p and the parallel families. -/
theorem chosen_acceleration
    {J : EndField E M} {ωg : TwoField E M}
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧
      ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ = 1 →
      ∃ D : TangentSpace I₀ x →L[ℝ] TangentSpace I₀ x, ‖D‖ ≤ C ∧
      ∀ (h : ℝ → TangentSpace I₀ x) {r : ℝ}, 0 < r → r < ρ →
      ContinuousOn h S₀ → (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
      ∀ (P : ∀ z t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x (h z) t)),
      (∀ z ∈ S₀, Transport (x:=x) (I:=I₀) (maximalGeodesic I₀ M x (h z)) (P z)) →
      (∀ z ∈ S₀, ∀ W, P z 0 W = W) →
      (∀ W : ℝ → TangentSpace I₀ x, ContinuousOn W S₀ →
        ContinuousOn (fun z => (⟨riemannianExp I₀ M x (h z),P z 1 (W z)⟩ :
          TangentBundle I₀ M)) S₀) →
      ∀ (ξ : TangentSpace I₀ x →L[ℝ] ℝ) {p : ℝ}, r*‖ξ‖ ≤ 1 → 1 ≤ p →
      ∀ P₀, Radial (x:=x) X P₀ →
      let H := Paired.chosen (J x) (nablaJ J x) ξ p h X
      let d := |ξ X|+|ξ (J x X)|
      ∃ Z : ℝ → TangentSpace I₀ x, ContinuousOn Z S₀ ∧
        (∀ z ∈ S₀, P z 1 (Z z) =
          acceleration (leviCivitaConnection I₀ M) (endpoint x X P₀ (h z) (H z)) 0 ∧
          ‖Z z‖ ≤ C*r ∧ ‖Z z‖ ≤ C*r*(1+r*d)^2 ∧ ‖Z z - D (h z)‖ ≤ C*r^2*(1+d)) ∧
        ‖∫ z,Z z ∂intervalLaw‖ ≤ C*r^2*(1+d) ∧
        ‖∫ z,Z z ∂intervalLaw‖ ≤ C*r^2*(1+d+r*d^2) := by
  obtain ⟨N,hN,hn⟩ := corrected_metric hJ hw hm
  obtain ⟨ρ,K,hρ,hK,hi⟩ := averaged (E:=E) (M:=M) (B:=8+N/2) (by positivity)
  let C := 16*K*(1+N/2)
  have hC : 0 < C := by unfold C; positivity
  have hC' : 4*K ≤ C := by unfold C; linarith only [hK,mul_pos hK hN]
  refine ⟨C,min ρ 1 / 4,hC,by positivity,?_⟩
  intro x X hX
  obtain ⟨D,hD,hd⟩ := hi x X (by linarith only [hX,hN])
  refine ⟨D,hD.trans (by linarith only [hK,hC']),?_⟩
  intro h r hr hr' hh hmean hs P hP h0 hpc ξ p hξ hp P₀ hP₀ H d
  have ho (W : TangentSpace I₀ x) : ‖J x W‖ = ‖W‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← hm,← hm,hJ.2,
      map_neg,hw.2.1,neg_neg]
  have hr₁ : 4*r < ρ := by linarith only [hr', min_le_left ρ 1]
  have hr₂ : 4*r ≤ 1 := by linarith only [hr', min_le_right ρ 1]
  have hd₀ : 0 ≤ d := by unfold d; positivity
  have hd₁ : d*r ≤ 2 := by
    have ha := ξ.le_opNorm X
    have hb := ξ.le_opNorm (J x X)
    rw [Real.norm_eq_abs,hX,mul_one] at ha
    rw [Real.norm_eq_abs,ho,hX,mul_one] at hb
    exact (mul_le_mul_of_nonneg_right (add_le_add ha hb) hr.le).trans (by linarith only [hξ])
  have hc : ContinuousOn H S₀ :=
    ((MAKH.Transport.H (J x) (nablaJ J x) ξ p).flip X).continuous.comp_continuousOn hh
  have hb : (d+N/2)*(4*r) ≤ 8+N/2 := by
    linarith only [hd₁,mul_le_of_le_one_right hN.le hr₂]
  have he (z) (hz : z ∈ S₀) : ‖H z‖ ≤ (d+N/2)*(4*r) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs z hz) (by positivity))
    change ‖MAKH.Transport.V (J x) ξ p (h z) X +
      MAKH.Transport.generator (J x) (nablaJ J x (h z)) X‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [add_mul]
    refine add_le_add (MAKH.Transport.V_bound ho ξ hp _ _)
      (((MAKH.Transport.generator (J x) (nablaJ J x (h z))).le_opNorm X).trans ?_)
    rw [hX,mul_one]
    exact (MAKH.Transport.generator_norm ho).trans
      ((div_le_div_of_nonneg_right ((hn x).1 _) zero_le_two).trans_eq (by ring))
  have ht (W) : ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (h z) 1,P z 1 W⟩ :
      TangentBundle I₀ M)) S₀ := by
    refine (hpc (fun _ => W) continuousOn_const).congr fun z _ => ?_
    dsimp only
    rw [riemannianExp_def]
  obtain ⟨Z,hZ,hz,hz',_⟩ := hd h H hh hc hmean (4*r) ((d+N/2)*(4*r)) (by positivity)
    hr₁ (by positivity) hb hs he P₀ hP₀ P hP h0 ht
  have hs' : K*(4*r+(d+N/2)*(4*r))*(4*r) ≤ C*r^2*(1+d) := by
    calc
      _ = 16*K*r^2*(1+d+N/2) := by ring
      _ ≤ 16*K*r^2*((1+N/2)*(1+d)) := by
        gcongr
        linarith only [mul_nonneg hN.le hd₀]
      _ = _ := by unfold C;ring
  refine ⟨Z,hZ,?_,hz'.trans hs',(hz'.trans hs').trans ?_⟩
  · intro z hzs
    obtain ⟨h₀,h₁,h₂⟩ := hz z hzs
    have h₁' : ‖Z z‖ ≤ C*r := h₁.trans (by linarith only [mul_le_mul_of_nonneg_right hC' hr.le])
    refine ⟨h₀,h₁',h₁'.trans (le_mul_of_one_le_right (by positivity) ?_),h₂.trans hs'⟩
    exact one_le_pow₀ (by linarith only [mul_nonneg hr.le hd₀])
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end MAKH.Accel
