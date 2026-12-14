module

public import MAKH.OrbitFirst
public import MAKH.AccelDifferential
public import MAKH.OrbitIntrinsic
public import MAKH.AccelSlope
public import MAKH.OrbitTransportFamily


@[expose] public section
noncomputable section
open MeasureTheory TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

open MAKH.TwoPoint
open MAKH.Accel

set_option maxHeartbeats 1200000 in
theorem horizontal_error :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
    ∀ {φ : M → ℝ} {G : ℝ}, ContMDiff I₀ 𝓘(ℝ) 2 φ → 0 ≤ G →
      (∀ y, ‖mvfderiv I₀ φ y‖ ≤ G) →
    ∀ (x : M) (Z : TangentSpace I₀ x)
      {F : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x Z t)},
      Radial Z F → ∀ v : TangentSpace I₀ x, ‖v‖ < R →
    ∀ {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (maximalGeodesic I₀ M x v t)},
      GeoPath.Transport (I:=I₀) (x:=x) (maximalGeodesic I₀ M x v) P → (∀ X, P 0 X = X) →
      |mvfderiv I₀ φ (maximalGeodesic I₀ M x v 1) (P 1 Z) -
        deriv (φ ∘ Accel.endpoint x Z F v 0) 0| ≤ G*C*‖v‖^2*‖Z‖ := by
  obtain ⟨C,R,hC,hR,hblock⟩ := Orbit.affine_blocks (E:=E) (M:=M)
  refine ⟨C,R,hC,hR,?_⟩
  intro φ G hφ hG hg x Z F hF v hv P hP h0
  let γ := Accel.endpoint x Z F v 0
  let y := maximalGeodesic I₀ M x v 1
  let Y : TangentSpace I₀ y := curveVelocity I₀ γ 0
  have hy : ‖Y - P 1 Z‖ ≤ C * ‖v‖^2 * ‖Z‖ := by
    let nw (a : M) (X : E) := ‖(show TangentSpace I₀ a from X)‖
    have heq := congrArg (fun a => nw a (Y - P 1 Z)) (riemannianExp_def x v)
    apply heq.symm.trans_le
    have hb := hblock hF v 0 hv hP h0
    simp only [norm_zero,add_zero] at hb
    exact hb
  obtain ⟨hs,he⟩ := Accel.endpoint_smooth x hF v 0
  have hd : deriv (φ ∘ γ) 0 = mvfderiv I₀ φ (γ 0) (curveVelocity I₀ γ 0) :=
    (hasDerivAt_comp_curve (hφ.contMDiffAt.mdifferentiableAt (by norm_num))
      (hasMFDerivAt_curveVelocity (hs.mdifferentiableAt (by simp)))).deriv
  let df (a : M) (X : E) := mvfderiv I₀ φ a X
  have hx : deriv (φ ∘ γ) 0 = df y Y := hd.trans (congrArg (fun a => df a Y) he)
  change |mvfderiv I₀ φ y (P 1 Z) - deriv (φ ∘ γ) 0| ≤ _
  rw [hx,abs_sub_comm]
  unfold df
  rw [← map_sub,← Real.norm_eq_abs]
  apply ((mvfderiv I₀ φ y).le_opNorm _).trans
  exact (mul_le_mul (hg y) hy (norm_nonneg _) hG).trans_eq (by ring)

end MAKH.Profile
