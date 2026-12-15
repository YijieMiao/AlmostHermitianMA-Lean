module
public import DiniEndpoint.ABAUXRegularize
public import DiniEndpoint.ABFirstGeodesic
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
/-!
# Uniform convergence of the first weight

The estimate uses the value bound and the one-sided second derivative
bound. A bound on the weighted maxima itself supplies the latter.
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold Metric
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {U : ℕ → M → ℝ} {u v : M → ℝ} {P K κ A C : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

def phase (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {M : Type*}
    [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (P κ A C : ℝ) (v : M → ℝ) (x : M) :=
  κ * ‖mvfderiv 𝓘(ℝ,E) v x‖^2 / P + Real.exp (A*(C-v x))

omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] in
theorem norm_gradient_continuous (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) :
    Continuous (fun x => ‖mvfderiv I₀ u x‖) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I₀ x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB:=I₀) (n:=∞) (F:=E)
      (V:=fun x : M ↦ TangentSpace I₀ x)
  simpa only [norm_mgradient_eq_norm_mvfderiv] using
    continuous_norm_mgradient (hu.of_le (by simp))

omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] in
theorem phase_continuous (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (P κ A C : ℝ) :
    Continuous (phase E P κ A C u) := by
  exact ((continuous_const.mul ((norm_gradient_continuous hu).pow 2)).div_const _).add
    (continuous_const.mul (continuous_const.sub hu.continuous)).rexp

/-- Uniformly in both base point and tangent direction. -/
theorem gradient_norm_uniform (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hs : ∀ᶠ N in atTop, ContMDiff I₀ 𝓘(ℝ) ∞ (U N))
    (hc : TendstoUniformly U u atTop) {B : ℝ} (hB : 0 < B)
    (hlo : ∀ y (X : TangentSpace I₀ y), -(B * ‖X‖^2) ≤ hessian I₀ u y X X)
    (hhi : ∀ᶠ N in atTop, ∀ y (X : TangentSpace I₀ y), hessian I₀ (U N) y X X ≤ B * ‖X‖^2) :
    TendstoUniformly (fun N x => ‖mvfderiv I₀ (U N) x‖) (fun x => ‖mvfderiv I₀ u x‖) atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  let s := ε/(2*B)
  have hp : 0 < s := by unfold s; positivity
  filter_upwards [hs,hhi,Metric.tendstoUniformly_iff.mp hc (ε*s/8) (by positivity)]
    with N hN hn hc' x
  rw [dist_comm,Real.dist_eq]
  refine (abs_norm_sub_norm_le (mvfderiv I₀ (U N) x) (mvfderiv I₀ u x)).trans_lt ?_
  have htest : ∀ y, |U N y-u y| ≤ ε*s/8 := by
    intro y
    have ht := (hc' y).le
    rw [dist_comm,Real.dist_eq] at ht
    exact ht
  refine lt_of_le_of_lt (b:=2*(ε*s/8)/s+B*s) ?_ ?_
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro X hX
    rw [Real.norm_eq_abs,_root_.sub_apply]
    exact gradient_test hN hu htest hn hlo hp X hX
  · rw [show 2*(ε*s/8)/s = ε/4 by field_simp; ring,
      show B*s = ε/2 by dsimp [s]; field_simp]
    linarith

theorem phase_uniform (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hs : ∀ᶠ N in atTop, ContMDiff I₀ 𝓘(ℝ) ∞ (U N))
    (hc : TendstoUniformly U u atTop) {B : ℝ} (hB : 0 < B)
    (hlo : ∀ y (X : TangentSpace I₀ y), -(B * ‖X‖^2) ≤ hessian I₀ u y X X)
    (hhi : ∀ᶠ N in atTop, ∀ y (X : TangentSpace I₀ y), hessian I₀ (U N) y X X ≤ B * ‖X‖^2)
    (P κ A C : ℝ) :
    TendstoUniformly (fun N => phase E P κ A C (U N)) (phase E P κ A C u) atTop := by
  let Φ := fun z : ℝ × ℝ => κ * z.1^2 / P + Real.exp (A*(C-z.2))
  have hΦ : Continuous Φ := by unfold Φ; fun_prop
  let g := fun x => (‖mvfderiv I₀ u x‖,u x)
  let f := fun N x => (‖mvfderiv I₀ (U N) x‖,U N x)
  have hK := (isCompact_range ((norm_gradient_continuous hu).prodMk hu.continuous)).cthickening
    (r:=1)
  have hf : TendstoUniformly f g atTop :=
    fun a ha => (((gradient_norm_uniform hu hs hc hB hlo hhi).prodMk hc) a ha).diag_of_prod
  apply UniformContinuousOn.comp_tendstoUniformly_eventually (g:=Φ) _ _
    (hK.uniformContinuousOn_of_continuous hΦ.continuousOn) hf
  · filter_upwards [Metric.tendstoUniformly_iff.mp hf 1 one_pos] with N h x
    exact mem_cthickening_of_dist_le _ (g x) _ _ (mem_range_self x)
      (by rw [dist_comm]; exact (h x).le)
  · intro x
    exact mem_cthickening_of_dist_le _ (g x) _ _ (mem_range_self x) (by simp)


omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] in
/-- A bound on the weighted maximum already bounds the real Hessian
from above in all directions, including those of non-unit length. -/
theorem upper_from_score {p : ℕ} {D : ℝ} (hp : 0 < p)
    (hK : 0 < K) (hP : 0 < P) (hk : 0 ≤ κ) (hD : 1 ≤ D)
    (hm : ∀ y (X : TangentSpace I₀ y), ‖X‖ = 1 →
      score p K v (phase E P κ A C v) y X ≤ D) :
    ∀ y (X : TangentSpace I₀ y), hessian I₀ v y X X ≤ D*K*‖X‖^2 := by
  intro y X
  have hh (Y : TangentSpace I₀ y) (hY : ‖Y‖ = 1) :
      hessian I₀ v y Y Y ≤ D*K := by
    let l := hessian I₀ v y Y Y / K
    rw [← div_le_iff₀ hK]
    change l ≤ D
    by_contra! hn
    have hq : 0 ≤ phase E P κ A C v y := by unfold phase; positivity
    have h₁ : 1 ≤ Real.exp (p*phase E P κ A C v y) :=
      Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hq)
    have h₂ : l ≤ l^p := by
      simpa using pow_le_pow_right₀ (hD.trans hn.le) (show 1 ≤ p from hp)
    have hm' := hm y Y hY
    change Real.exp (p*phase E P κ A C v y) * max l 0 ^ p ≤ D at hm'
    have h₀ : 0 ≤ l := zero_le_one.trans (hD.trans hn.le)
    rw [max_eq_left h₀] at hm'
    exact hn.not_ge (h₂.trans ((le_mul_of_one_le_left (by positivity) h₁).trans hm'))
  by_cases hx : X = 0
  · simp [hx,hessian_def]
  have hn := norm_ne_zero_iff.mpr hx
  let Y := ‖X‖⁻¹ • X
  have hY : ‖Y‖ = 1 := by simp [Y,norm_smul,hx]
  have hu : hessian I₀ v y X X = hessian I₀ v y Y Y * ‖X‖^2 := by
    conv_lhs =>
      rw [show X = ‖X‖ • Y from (smul_inv_smul₀ hn _).symm]
    rw [hessian_def,hessian_def,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  exact hu.trans_le (mul_le_mul_of_nonneg_right (hh Y hY) (sq_nonneg _))

/-- The initial loss tends to zero once the same upper bound for
the first corrected weighted maxima holds for all large refinements. -/
theorem first_drop [Nonempty M] {p : ℕ} {Y : ℕ → ℕ → ℝ} {D : ℝ}
    (hp : 0 < p) (hK : 0 < K) (hP : 0 < P) (hk : 0 ≤ κ)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hs : ∀ᶠ N in atTop, ContMDiff I₀ 𝓘(ℝ) ∞ (U N))
    (hc : TendstoUniformly U u atTop)
    {x : M} (X : TangentSpace I₀ x) (hX : ‖X‖ = 1)
    (hy : ∀ᶠ N in atTop, Y N 0 = score p K u (phase E P κ A C u) x X)
    (hmax : ∀ᶠ N in atTop, ∀ y (Z : TangentSpace I₀ y), ‖Z‖ = 1 →
      score p K (U N) (phase E P κ A C (U N)) y Z ≤ Y N 1)
    (hlim : ∀ᶠ N in atTop, Y N 1 ≤ D) :
    FirstStep p Y := by
  let H := hessianSup (E:=E) u
  let B := max (max 1 D*K) H
  have hB : 0 < B := (mul_pos (zero_lt_one.trans_le (le_max_left 1 D)) hK).trans_le
    (le_max_left _ _)
  have hlo (y) (Z : TangentSpace I₀ y) : -(B*‖Z‖^2) ≤ hessian I₀ u y Z Z := by
    have hh := (hessianSup_le_iff hu hB.le).mp (le_max_right _ _) y Z Z
    rw [sq,← mul_assoc]
    exact (abs_le.mp hh).1
  have hhi : ∀ᶠ N in atTop, ∀ y (Z : TangentSpace I₀ y),
      hessian I₀ (U N) y Z Z ≤ B*‖Z‖^2 := by
    filter_upwards [hmax,hlim] with N hN hD y Z
    exact (upper_from_score (A:=A) (C:=C) (v:=U N) hp hK hP hk (le_max_left 1 D)
      (fun z W hW => (hN z W hW).trans (hD.trans (le_max_right _ _))) y Z).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  exact first_from_geodesic hu hs hc hB hlo hhi (phase_continuous hu P κ A C)
    (phase_uniform hu hs hc hB hlo hhi P κ A C) X hX hy hmax

end MAKH.AB.Auxiliary
