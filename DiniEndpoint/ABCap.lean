module
public import DiniEndpoint.ABEntries
public import DiniEndpoint.ABAUXRefine
/-! Differentiating the penalty at a comparison point. -/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n p N : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {u v w o F : M → ℝ} {f : ℝ → M → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B μ β ρ t L U Q : ℝ} {Ω : ℝ → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

variable {x : M} {X z : TangentSpace I₀ x} {m : ℝ} {hw : IsPositiveForm J ωg}
open OrbitCenter

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem phase_smooth (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (P κ A C : ℝ) :
    ContMDiff I₀ 𝓘(ℝ) ∞ (phase E P κ A C v) := by
  let _ : IsManifold I₀ (∞+1) M := by simp; infer_instance
  have he : ContMDiff I₀ 𝓘(ℝ) ∞ (fun y => ‖mvfderiv I₀ v y‖^2) := by
    simpa only [norm_mgradient_eq_norm_mvfderiv] using
      contMDiff_norm_sq_mgradient (n:=∞) (by simpa using hv :
        ContMDiff I₀ 𝓘(ℝ) (∞+1) v)
  exact ((contMDiff_const.mul he).div_const _).add
    (Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul (contMDiff_const.sub hv)))

omit [CompactSpace M] [IsRiemannianManifold I₀ M] [ConnectedSpace M] in
theorem cap_smooth (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (P κ A C m : ℝ) (p : ℕ) :
    ContMDiff I₀ 𝓘(ℝ) ∞ (fun y => cap p m (phase E P κ A C v y)) :=
  contMDiff_const.mul (Real.contDiff_exp.contMDiff.comp (phase_smooth hv P κ A C).neg)

omit [ConnectedSpace M] in
theorem directional (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (X : TangentSpace I₀ x) :
    HasDerivAt (v ∘ maximalGeodesic I₀ M x X) (mvfderiv I₀ v x X) 0 := by
  rw [← (along_geodesic (hv.of_le (by simp)) X).1]
  exact ((path_regular hv X).differentiable (by simp) _).hasDerivAt

omit [ConnectedSpace M] in
theorem phase_differential (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (X : TangentSpace I₀ x) :
    mvfderiv I₀ (phase E P κ A C v) x X =
      κ*(2*hessian I₀ v x X (mgradient I₀ v x))/P -
      Real.exp (A*(C-v x))*A*mvfderiv I₀ v x X := by
  let _ : IsManifold I₀ (∞+1) M := by simp; infer_instance
  have he : ContMDiff I₀ 𝓘(ℝ) ∞ (fun y => ‖mgradient I₀ v y‖^2) :=
    contMDiff_norm_sq_mgradient (n:=∞) (by simpa using hv)
  have h₁ := directional he X
  rw [energy_deriv (hv.of_le (by simp))] at h₁
  simp only [norm_mgradient_eq_norm_mvfderiv] at h₁
  have h₂ := (((directional hv X).const_sub C).const_mul A).exp
  have hd := (((h₁.const_mul κ).div_const P).add h₂)
  have hj := (directional (phase_smooth hv P κ A C) X).unique hd
  simp only [Function.comp_apply,maximalGeodesic_zero] at hj
  rw [hj]; ring

omit [ConnectedSpace M] in
theorem cap_differential (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (X : TangentSpace I₀ x) :
    mvfderiv I₀ (fun y => cap p m (phase E P κ A C v y)) x X =
      -cap p m (phase E P κ A C v x) * mvfderiv I₀ (phase E P κ A C v) x X := by
  have hd := ((directional (phase_smooth hv P κ A C) X).neg.exp).const_mul (m^(1/(p:ℝ)))
  have hj := (directional (cap_smooth hv P κ A C m p) X).unique hd
  simp only [Pi.neg_apply,Function.comp_apply,maximalGeodesic_zero] at hj
  rw [hj]; unfold cap; ring

theorem cap_size (hp : 0 < p) (hH : 1 ≤ H) (h₀ : 0 ≤ m) (hm : m ≤ H)
    {q : ℝ} (hq : 0 ≤ q) : |cap p m q| ≤ H := by
  have hp' : 1 ≤ (p:ℝ) := by exact_mod_cast hp
  have hr : m ^ (1/(p:ℝ)) ≤ H := by
    refine (Real.rpow_le_rpow h₀ hm (by positivity : 0 ≤ 1/(p:ℝ))).trans ?_
    simpa using Real.rpow_le_rpow_of_exponent_le hH (one_div_le_one_div_of_le zero_lt_one hp')
  unfold cap
  rw [abs_of_nonneg (by positivity)]
  simpa using mul_le_mul hr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hq))
    (Real.exp_pos _).le (zero_le_one.trans hH)

theorem JetBound.phase_norm (hv : JetBound E o v P K C D G t μ)
    (hP : 0 < P) (hK : P ≤ K) (hG : 0 < G)
    (hκ : κ ∈ Icc 0 1) (hA : 0 ≤ A) (x : M) :
    ‖mvfderiv I₀ (phase E P κ A C v) x‖ ≤ phaseConstant G 0 A C * K / √P := by
  have hK₀ := hP.trans_le hK
  have hs := Real.sqrt_pos.mpr hP
  have hsq := Real.sq_sqrt hP.le
  have hnn : 0 ≤ phaseConstant G 0 A C := by unfold phaseConstant; positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  rw [Real.norm_eq_abs,phase_differential hv.smooth]
  have hh := (hessianSup_le_iff hv.smooth (mul_nonneg hG.le hK₀.le)).mp hv.hess x X
    (mgradient I₀ v x)
  rw [norm_mgradient_eq_norm_mvfderiv] at hh
  have hh' := hh.trans (mul_le_mul_of_nonneg_left (hv.grad x) (by positivity))
  have hd : |mvfderiv I₀ v x X| ≤ 2*√P*‖X‖ := by
    rw [← Real.norm_eq_abs]
    exact ((mvfderiv I₀ v x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hv.grad x) (by positivity))
  have he : Real.exp (A*(C-v x)) ≤ Real.exp (2*A*C) := by
    rw [Real.exp_le_exp,show 2*A*C = A*(2*C) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hv.value x)).1]) hA
  apply (abs_sub _ _).trans
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg hκ.1,abs_of_pos two_pos,
    abs_of_pos hP,abs_of_pos (Real.exp_pos _),abs_of_nonneg hA]
  calc
    _ ≤ 1*(2*(G*K*‖X‖*(2*√P)))/P + Real.exp (2*A*C)*A*(2*√P*‖X‖) := by
      have hk := hκ.2
      gcongr
    _ ≤ _ := by
      rw [← mul_div_right_comm,le_div_iff₀ hs,add_mul,div_mul_eq_mul_div,
        show 1*(2*(G*K*‖X‖*(2*√P)))*√P/P = 4*G*K*‖X‖ by
          rw [show 1*(2*(G*K*‖X‖*(2*√P)))*√P = 4*G*K*‖X‖*(√P)^2 by ring,hsq]
          field_simp]
      unfold phaseConstant
      nlinarith only [mul_le_mul_of_nonneg_left (hsq.le.trans hK)
        (show 0 ≤ Real.exp (2*A*C)*A*‖X‖ by positivity)]

theorem JetBound.cap_cost {z : TangentSpace I₀ x} (hv : JetBound E o v P K C D G t μ)
    (hP : 0 < P) (hK : P ≤ K) (hG : 0 < G)
    (hκ : κ ∈ Icc 0 1) (hA : 0 ≤ A) (hp : 0 < p) (hH : 1 ≤ H)
    (h₀ : 0 ≤ m) (hm : m ≤ H) (hz : K*‖z‖ ≤ √P*β) :
    ‖z‖ * ‖mvfderiv I₀ (fun y => cap p m (phase E P κ A C v y)) x‖ ≤
      H*phaseConstant G 0 A C * β := by
  have hK₀ := hP.trans_le hK
  have hs := Real.sqrt_pos.mpr hP
  have hnn : 0 ≤ phaseConstant G 0 A C := by unfold phaseConstant; positivity
  have hc := cap_size hp hH h₀ hm (phase_pos (E:=E) hP hκ.1 A C v x).le
  calc
    _ ≤ ‖z‖ * (H * (phaseConstant G 0 A C * K / √P)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro X
      rw [Real.norm_eq_abs,cap_differential hv.smooth,abs_mul,abs_neg,← Real.norm_eq_abs
        (mvfderiv I₀ (phase E P κ A C v) x X),mul_assoc H]
      exact mul_le_mul hc (((mvfderiv I₀ (phase E P κ A C v) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hv.phase_norm hP hK hG hκ hA x) (norm_nonneg _)))
        (norm_nonneg _) (by linarith)
    _ = H*phaseConstant G 0 A C * (K*‖z‖/√P) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hs).mpr (by rwa [mul_comm β])) (by positivity)

end MAKH.AB.Auxiliary
