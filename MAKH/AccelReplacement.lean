module
public import MAKH.AccelHessian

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

private theorem combine {a b c G A K C L r d N : ℝ}
    (hG : 0 ≤ G) (hA : 0 ≤ A) (hK : 0 ≤ K) (_hC : 0 ≤ C)
    (hL : 1 ≤ L) (_hr : 0 ≤ r) (hd : 0 ≤ d) (hN : 0 ≤ N)
    (hab : |a-b| ≤ G * (K*(4*r+(d+N)*(4*r))*(4*r)) + A*L*(4*r)*(K*(4*r)))
    (hbc : |b-c| ≤ A*C*(C+2)*(1+8)*L*(4*r)^2*(1+d)) :
    |a-c| ≤ (16*K*(G*(1+N)+A)+144*A*C*(C+2)+1)*L*r^2*(1+d) := by
  have hL' := zero_le_one.trans hL
  calc
    |a-c| ≤ |a-b| + |b-c| := abs_sub_le a b c
    _ ≤ _ := add_le_add hab hbc
    _ = 16*K*(G*(1+d+N)*1+A*L)*r^2 + 144*A*C*(C+2)*L*r^2*(1+d) := by ring
    _ ≤ 16*K*(G*((1+N)*(1+d))*L+A*L*(1+d))*r^2 + 144*A*C*(C+2)*L*r^2*(1+d) := by
      have h : 1+d+N ≤ (1+N)*(1+d) := by linarith only [mul_nonneg hN hd]
      have hA' : A*L ≤ A*L*(1+d) := le_mul_of_one_le_right (by positivity) (by linarith)
      gcongr
    _ = (16*K*(G*(1+N)+A)+144*A*C*(C+2))*L*r^2*(1+d) := by ring
    _ ≤ _ := by gcongr ?_ * _ * _ * _; linarith

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
set_option maxHeartbeats 2200000 in
/-- Replace the velocity in the averaged Hessian by any continuous vector
field with the quadratic comparison error. The coefficient is uniform in
the direction cost d provided d r ≤ 2. -/
theorem replacement {A G N C : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G) (hN : 0 ≤ N) (hC : 0 ≤ C) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧
      ∀ (x : M) (h : ℝ → TangentSpace I₀ x) {r d L : ℝ},
      0 < r → r < ρ → 0 ≤ d → d*r ≤ 2 → 1 ≤ L →
      ContinuousOn h S₀ → (∫ z, h z ∂intervalLaw) = 0 → (∀ z ∈ S₀, ‖h z‖ ≤ 4*r) →
      ∀ (X : TangentSpace I₀ x), ‖X‖ = 1 → ∀ P, Radial (x:=x) X P →
      ∀ H : ℝ → TangentSpace I₀ x, ContinuousOn H S₀ →
      ∀ V : ∀ z, TangentSpace I₀ (maximalGeodesic I₀ M x (h z) 1),
      ContinuousOn (fun z => (⟨maximalGeodesic I₀ M x (h z) 1,V z⟩ : TangentBundle I₀ M)) S₀ →
      (∀ z ∈ S₀,
        let Y : TangentSpace I₀ (maximalGeodesic I₀ M x (h z) 1) :=
          curveVelocity I₀ (endpoint x X P (h z) (H z)) 0
        ‖H z‖ ≤ (d+N)*‖h z‖ ∧ ‖V z‖ ≤ 1+d*‖h z‖ ∧ ‖Y-V z‖ ≤ C*‖h z‖^2*(1+d)) →
      ∀ (φ : M → ℝ), ContMDiff I₀ 𝓘(ℝ) ∞ φ → ‖mvfderiv I₀ φ x‖ ≤ G →
      (∀ y : M, dist x y ≤ 4*r → ∀ W Z : TangentSpace I₀ y,
        |hessian I₀ φ y W Z| ≤ A*L*‖W‖*‖Z‖) →
      let R := fun z => deriv (deriv (φ ∘ endpoint x X P (h z) (H z))) 0
      let Q := fun z => hessian I₀ φ (maximalGeodesic I₀ M x (h z) 1) (V z) (V z)
      ContinuousOn R S₀ ∧ ContinuousOn Q S₀ ∧
      |(∫ z,R z ∂intervalLaw) - ∫ z,Q z ∂intervalLaw| ≤ K*L*r^2*(1+d) := by
  obtain ⟨ρ,K,hρ,hK,hi⟩ := radial_hessian (E:=E) (M:=M) (B:=8+N) (by positivity)
  refine ⟨16*K*(G*(1+N)+A)+144*A*C*(C+2)+1,min ρ 1 / 4,by positivity,by positivity,?_⟩
  intro x h r d L hr hr' hd hd' hL hh hm hs X hX P hP H hH V hv he φ hφ hg hℓ R Q
  have hL' := zero_le_one.trans hL
  have hr₁ : 4*r < ρ := by linarith only [hr', min_le_left ρ 1]
  have hr₂ : 4*r ≤ 1 := by linarith only [hr', min_le_right ρ 1]
  have hb : (d+N)*(4*r) ≤ 8+N := by linarith only [hd',mul_le_of_le_one_right hN hr₂]
  let T := fun z =>
    let Y : TangentSpace I₀ (maximalGeodesic I₀ M x (h z) 1) :=
      curveVelocity I₀ (endpoint x X P (h z) (H z)) 0
    hessian I₀ φ (maximalGeodesic I₀ M x (h z) 1) Y Y
  obtain ⟨hR,hT,ht⟩ := hi x X (by linarith only [hX,hN]) h H hh hH hm
    (4*r) ((d+N)*(4*r)) (by positivity) hr₁ (by positivity) hb hs
    (fun z hz => (he z hz).1.trans (mul_le_mul_of_nonneg_left (hs z hz) (by positivity)))
    P hP φ hφ (A*L) (by positivity) hℓ
  have hφ' : ContMDiff I₀ 𝓘(ℝ) 2 φ := hφ.of_le (by simp)
  have hQ : ContinuousOn Q S₀ := hessian_pair_cont (X:=V) (Y:=V) hφ' hv hv
  refine ⟨hR,hQ,combine (b:=∫ z,T z ∂intervalLaw) hG hA hK.le hC hL hr.le hd hN
    (ht.trans (add_le_add_left (mul_le_mul_of_nonneg_right hg (by positivity)) _)) ?_⟩
  rw [← integral_sub (law_int hT) (law_int hQ), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=A*C*(C+2)*(1+8)*L*(4*r)^2*(1+d)) ?_).trans_eq (by simp)
  filter_upwards [ae_segment] with z hz
  rw [Real.norm_eq_abs]
  have hdist : dist x (maximalGeodesic I₀ M x (h z) 1) ≤ 4*r := by
    rw [← riemannianExp_def]
    exact (dist_riemannianExp_le (I:=I₀) x (h z)).trans (hs z hz)
  have hd₁ : d*‖h z‖ ≤ 8 := by
    linarith only [mul_le_mul_of_nonneg_left (hs z hz) hd,hd']
  obtain ⟨_,h₁,h₂⟩ := he z hz
  refine (Orbit.velocity_hessian hφ' hA hL' hC (hℓ _ hdist) (norm_nonneg _) ((hs z hz).trans hr₂)
    hd hd₁ h₁ h₂).trans ?_
  gcongr
  exact hs z hz

end MAKH.Accel
