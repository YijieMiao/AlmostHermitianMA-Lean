module
public import DiniEndpoint.ABDetScalar

/-! Entry derivatives on the solution, with the drift vector retained. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology Manifold TauCeti.Manifold
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic MAKH.Frozen MAKH.ABSharp MAKH.Riemannian Cov

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

def Cov.polar (hJ : IsComplexField J) (X Y : Cov.Field I₀ x) : Cov.Field I₀ x where
  val y := polarDrift J y (X.val y) (Y.val y)
  smooth := by
    filter_upwards [X.smooth,Y.smooth] with y h₁ h₂
    exact polar_smooth hJ h₁ h₂

private def twice (i k : Fin n) (L : ℂ →L[ℝ] ℝ) : Mat →L[ℝ] ℝ :=
  (2:ℝ) • L.comp (LinearMap.toContinuousLinearMap
    { toFun := fun A => A i k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl })

namespace DiagonalGauge
variable (P : DiagonalGauge n J ωg u F x)

def fx (P : DiagonalGauge n J ωg u F x) (i : Fin n) : Cov.Field I₀ x :=
  ⟨P.X i,P.X_smooth i⟩

def fy (P : DiagonalGauge n J ωg u F x) (hJ : IsComplexField J) (i : Fin n) : Cov.Field I₀ x :=
  ⟨P.Y i,P.Y_smooth hJ i⟩

theorem real_derivatives (hJ : IsComplexField J) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (V : Cov.Field I₀ x) (i k : Fin n) :
    let f := Scalar.of_global hu x
    let X := P.fx
    let Y := P.fy hJ
    let Z := polar hJ (X i) (X k)
    2 * (deriv (P.curve (V.val x)) 0 i k).re =
      (diff V (hess f (X i) (X k))).val x + (diff V (hess f (Y i) (Y k))).val x +
        (diff V (diff Z f)).val x ∧
    2 * (deriv (deriv (P.curve (V.val x))) 0 i k).re =
      (hess (hess f (X i) (X k)) V V).val x + (hess (hess f (Y i) (Y k)) V V).val x +
        (hess (diff Z f) V V).val x := by
  have huc : ContMDiff I₀ 𝓘(ℝ) 2 u := hu.of_le (by simp)
  intro f X Y Z
  let l := hess f (X i) (X k) + hess f (Y i) (Y k) + diff Z f
  let γ := maximalGeodesic I₀ M x (V.val x)
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa only [maximalGeodesic_zero] using (GeoPath.geodesic_smooth (V.val x)).continuousAt.tendsto
  have he : (fun t => twice i k Complex.reCLM (P.curve (V.val x) t) - 2 * (if i=k then 1 else 0)) =ᶠ[𝓝 0]
      l.val ∘ γ := by
    filter_upwards [ht.eventually (P.projected hJ huc hg i k)] with t h
    exact (mul_sub (2:ℝ) _ _).symm.trans h.1
  have h := scalar_curve l V (P.curve_spec (V.val x)).1 _ he
  unfold l at h
  rw [diff_add,diff_add,hess_plus,hess_plus] at h
  exact h

theorem imag_derivative (hJ : IsComplexField J) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (V : Cov.Field I₀ x) (i k : Fin n) :
    let f := Scalar.of_global hu x
    let X := P.fx
    let Y := P.fy hJ
    let Z := polar hJ (X i) (Y k)
    2 * (deriv (P.curve (V.val x)) 0 i k).im =
      (diff V (hess f (Y i) (X k))).val x - (diff V (hess f (X i) (Y k))).val x -
        (diff V (diff Z f)).val x := by
  have huc : ContMDiff I₀ 𝓘(ℝ) 2 u := hu.of_le (by simp)
  intro f X Y Z
  let l := hess f (Y i) (X k) - hess f (X i) (Y k) - diff Z f
  let γ := maximalGeodesic I₀ M x (V.val x)
  have ht : Tendsto γ (𝓝 0) (𝓝 x) := by
    simpa only [maximalGeodesic_zero] using (GeoPath.geodesic_smooth (V.val x)).continuousAt.tendsto
  have he : (fun t => twice i k Complex.imCLM (P.curve (V.val x) t) - 0) =ᶠ[𝓝 0] l.val ∘ γ := by
    filter_upwards [ht.eventually (P.projected hJ huc hg i k)] with t h
    exact (sub_zero _).trans h.2
  have h := (scalar_curve l V (P.curve_spec (V.val x)).1 _ he).1
  unfold l at h
  rw [diff_sub,diff_sub] at h
  exact h

end DiagonalGauge
end MAKH.AB
