module
public import DiniEndpoint.ABAUXRefine
public import DiniEndpoint.ABCap
/-!
# Stationarity in the displacement variable
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

variable {p N j : ℕ} {o F w l : M → ℝ} {Ω : ℝ → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ t μ β : ℝ}

variable {R₀ C₀ B₀ ε₀ r : ℝ} {x : M} {X z : TangentSpace 𝓘(ℝ,E) x}
open OrbitCenter
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 5200000

variable {ρ : ℝ} {data : ℝ → M → ℝ}

omit [ConnectedSpace M] in
theorem ComparisonPoint.stationary
    (h : ComparisonPoint n hw o F u v w data Ω T B p K P κ A C H D G t μ β ρ L U Q x X z)
    (hp : DiskParameters p κ A C B H D G L U Q) (hsmall : L^3*β ≤ 1) :
    ‖fderiv ℝ (OrbitCenter.base (I:=I₀) w x) z - fderiv ℝ (OrbitCenter.base (I:=I₀) v x) 0‖ ≤
      (H+1)*K*‖z‖ := by
  let q := phase E P κ A C v
  let m := maximum E p K P κ A C v
  let c := cap p m (q x)+L^3*β
  let W := OrbitCenter.base (I:=I₀) w x
  let a := fun y => W y - mvfderiv I₀ v x y - (K/2)*‖y‖^2*c
  have hL := zero_lt_one.trans_le hp.large
  have hM : IsLocalMax a z := by
    filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds h.peak.interior)] with y hy
    have h₁ := h.peak.maximum x X y h.peak.unit hy.le
    have h₂ := (mul_le_mul_iff_right₀ (div_pos hL h.positive)).mp (le_of_add_le_add_left h₁)
    change W y-v x-mvfderiv I₀ v x y-K*‖y‖^2/2*c ≤
      W z-v x-mvfderiv I₀ v x z-K*‖z‖^2/2*c at h₂
    change a y ≤ a z
    unfold a
    linarith only [h₂]
  have hder := (((base_smooth h.nextJets.smooth x).differentiable (by simp) z).hasFDerivAt.sub
    (mvfderiv I₀ v x).hasFDerivAt).sub
      ((((hasStrictFDerivAt_norm_sq z).hasFDerivAt).const_mul (K/2)).mul_const c)
  have hz := hder.fderiv.symm.trans hM.fderiv_eq_zero
  have hP := zero_lt_one.trans_le h.original.positive
  have hK := hP.trans_le h.original.order
  have hH := hp.height
  have hh := cap_size hp.exponent (by linarith : 1 ≤ H)
    (by linarith only [h.active]) h.bound (phase_pos (E:=E) hP hp.kappa.1 A C v x).le
  have hb := h.muPositive.trans_le h.majorant
  have hc : |c| ≤ H+1 := (abs_add_le _ _).trans (add_le_add hh
    ((abs_of_nonneg (show 0 ≤ L^3*β by positivity)).le.trans hsmall))
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro Y hY
  have hh' := DFunLike.congr_fun hz Y
  simp only [_root_.sub_apply,_root_.smul_apply,smul_eq_mul,innerSL_apply_apply,
    _root_.zero_apply] at hh'
  simp only [two_smul] at hh'
  rw [_root_.sub_apply,(central_jet h.jets.smooth x Y).1,Real.norm_eq_abs]
  have he : fderiv ℝ (OrbitCenter.base (I:=I₀) w x) z Y - mvfderiv I₀ v x Y =
      c*K*inner ℝ z Y := by linarith only [hh']
  rw [he,abs_mul,abs_mul,abs_of_pos hK]
  have hi := abs_real_inner_le_norm z Y
  rw [hY,mul_one] at hi
  exact mul_le_mul (mul_le_mul_of_nonneg_right hc hK.le) hi (abs_nonneg _) (by positivity)

end MAKH.AB.Auxiliary
