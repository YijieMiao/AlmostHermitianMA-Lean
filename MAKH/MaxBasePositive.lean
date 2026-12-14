module

public import MAKH.MaxBaseDriftNorm
public import MAKH.MaxBaseCenter

@[expose] public section
noncomputable section
open TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set MAKH.AH MAKH.Riemannian
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.Profile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable [CompactSpace M] {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}


set_option maxHeartbeats 1500000 in
/-- Uniform lower bound for the Hessian on a real unit vector and its
complex partner. Only admissibility and the gradient enter the estimate. -/
theorem paired_lower (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hχ : IsPositiveForm J χ)
    (hω : ∀ (x : M) (X : TangentSpace I₀ x),
      atCenter ωg x X (inFrame J x (chartAt E x x) X) = ‖X‖^2)
    {G : ℝ} (hG : 0 ≤ G) (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, ‖mvfderiv I₀ φ x‖ ≤ G) →
      ∀ (x : M) (X : TangentSpace I₀ x), ‖X‖ = 1 →
        ∃ Y : TangentSpace I₀ x, ‖Y‖ = 1 ∧ -A ≤ hessian I₀ φ x X X + hessian I₀ φ x Y Y := by
  obtain ⟨H,hH,hraw⟩ := uniform_raw J hJ
  refine ⟨2+G*H,by positivity,?_⟩
  intro φ F b hs hg x X hx
  let z := chartAt E x x
  let j := inFrame J x
  let Y : TangentSpace I₀ x := j z X
  have hY : ‖Y‖ = 1 := by
    have hsq : ‖Y‖^2 = ‖X‖^2 :=
      (hω x Y).symm.trans ((center_type hw x X Y).trans (hω x X))
    rw [hx] at hsq
    nlinarith [norm_nonneg Y]
  refine ⟨Y,hY,?_⟩
  let u := localPotential E φ x
  let Γ := chartGamma E x
  let Z := TwoPoint.raw J x X X
  have hz : z ∈ (extChartAt I₀ x).target := mem_extChartAt_target _
  have hu : ContDiffAt ℝ 2 u z :=
    (chartAt E x).open_target.contDiffOn_iff.mp
      (potential_smoothOn hs.1 x subset_rfl) (mem_chart_target E x)
  have hj : DifferentiableAt ℝ j z :=
    ((chartMetric_isChartMetric (E:=E) x).1.contDiffOn_iff.mp (hJ.1 x) hz).differentiableAt (by simp)
  have hproj := Chart.real_projection (chartGamma_symm x) (frame_square hJ x hz)
    hu hj (fun U V => atCenter ωg x U V) X
  have hh (U : TangentSpace I₀ x) : Chart.realHessian Γ u z U U = hessian I₀ φ x U U :=
    (chart_jet hs.1 U).2.symm.trans (along_geodesic hs.1 U).2
  have hd : fderiv ℝ u z Z = mvfderiv I₀ φ x Z :=
    (chart_jet hs.1 Z).1.symm.trans (along_geodesic hs.1 Z).1
  have hne : X ≠ (0 : TangentSpace I₀ x) := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hp : 0 < atCenter ωg x X Y + Chart.complexHessian j u z X Y :=
    (hs.2.2.1 x X hne).trans_eq (potentialForm_apply φ (inFrame J) (atCenter ωg) x X Y)
  have hZ : ‖Z‖ ≤ H := by simpa only [hx,mul_one] using hraw x X X
  have hhZ : mvfderiv I₀ φ x Z ≤ G * H := by
    exact (le_abs_self _).trans (((mvfderiv I₀ φ x).le_opNorm Z).trans
      (mul_le_mul (hg x) hZ (norm_nonneg _) hG))
  change 2 * (atCenter ωg x X Y + Chart.complexHessian j u z X Y) =
    2 * atCenter ωg x X Y + Chart.realHessian Γ u z X X +
      Chart.realHessian Γ u z Y Y + fderiv ℝ u z Z at hproj
  have hw' : atCenter ωg x X Y = 1 := (hω x X).trans (by rw [hx,one_pow])
  erw [hh X, hh Y, hd] at hproj
  linarith only [hproj,hw',hp,hhZ]

end MAKH.Profile
