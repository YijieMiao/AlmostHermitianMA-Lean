module

public import MAKH.MaxBasePositive
public import MAKH.GeoPathCompat
public import MAKH.TwoPointTrace

@[expose] public section
noncomputable section
open TauCeti.Manifold MAKH.Intrinsic MAKH.GeoPath Metric Bundle Manifold Filter Topology Set
open MAKH.AH MAKH.Riemannian MAKH.CTW Module
open scoped InnerProductSpace Real Manifold ContDiff
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

variable {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

set_option maxHeartbeats 1500000 in
/-- Absolute potential form bound at the centre of an arbitrary chart. The first-order
term is controlled using the operator norm of the intrinsic bilinear drift tensor. -/
theorem potential_diagonal_estimate (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hm : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    {φ : M → ℝ} (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    {G H D : ℝ} (hG : 0 ≤ G) (x : M)
    (hg : ‖mvfderiv I₀ φ x‖ ≤ G)
    (hhess : ∀ X Y : TangentSpace I₀ x, |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖)
    (hraw : ∀ X Y : TangentSpace I₀ x, ‖raw J x X Y‖ ≤ D*‖X‖*‖Y‖)
    (X : TangentSpace I₀ x) :
    |potentialForm φ (inFrame J) (atCenter ωg) x X (inFrame J x (chartAt E x x) X)| ≤
      (1 + H + G*D/2) * ‖X‖^2 := by
  let z := chartAt E x x
  let j := inFrame J x
  let Y : TangentSpace I₀ x := j z X
  have hω := center_metric J ωg hm
  have hY : ‖Y‖ = ‖X‖ := by
    have hsq : ‖Y‖^2 = ‖X‖^2 :=
      (hω x Y).symm.trans ((center_type hw x X Y).trans (hω x X))
    nlinarith [norm_nonneg Y,norm_nonneg X]
  let u := localPotential E φ x
  let Γ := chartGamma E x
  let Z := raw J x X X
  have hz : z ∈ (extChartAt I₀ x).target := mem_extChartAt_target _
  have hu : ContDiffAt ℝ 2 u z :=
    (chartAt E x).open_target.contDiffOn_iff.mp
      (potential_smoothOn hφ x subset_rfl) (mem_chart_target E x)
  have hj : DifferentiableAt ℝ j z :=
    ((chartMetric_isChartMetric (E:=E) x).1.contDiffOn_iff.mp (hJ.1 x) hz).differentiableAt (by simp)
  have hproj := Chart.real_projection (chartGamma_symm x) (frame_square hJ x hz)
    hu hj (fun U V => atCenter ωg x U V) X
  have hh (U : TangentSpace I₀ x) : Chart.realHessian Γ u z U U = hessian I₀ φ x U U :=
    (chart_jet hφ U).2.symm.trans (along_geodesic hφ U).2
  have hd : fderiv ℝ u z Z = mvfderiv I₀ φ x Z :=
    (chart_jet hφ Z).1.symm.trans (along_geodesic hφ Z).1
  have hhZ : |mvfderiv I₀ φ x Z| ≤ G * (D*‖X‖*‖X‖) :=
    ((mvfderiv I₀ φ x).le_opNorm Z).trans
      (mul_le_mul hg (hraw X X) (norm_nonneg _) hG)
  change 2 * (atCenter ωg x X Y + Chart.complexHessian j u z X Y) =
    2 * atCenter ωg x X Y + Chart.realHessian Γ u z X X +
      Chart.realHessian Γ u z Y Y + fderiv ℝ u z Z at hproj
  erw [hh X, hh Y, hd] at hproj
  erw [potentialForm_apply φ (inFrame J) (atCenter ωg) x X Y]
  change |atCenter ωg x X Y + Chart.complexHessian j u z X Y| ≤ _
  have hw' : atCenter ωg x X Y = ‖X‖^2 := hω x X
  have hX := abs_le.mp (hhess X X)
  have hY' := abs_le.mp (hhess Y Y)
  rw [hY] at hY'
  exact abs_le.mpr ⟨by linarith only [hproj,hw',hX.1,hY'.1,(abs_le.mp hhZ).1,sq_nonneg ‖X‖],
    by linarith only [hproj,hw',hX.2,hY'.2,(abs_le.mp hhZ).2]⟩

omit [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
/-- Evaluate the logarithmic derivative in a χ-unitary basis. This compares
the actual trace to any bound on the potential form in χ-unit directions. -/
theorem trace_of_projection (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    {φ τ : M → ℝ} (ht : TraceDensity n hw hχ φ τ) {R : ℝ} (x : M)
    (hb : ∀ X : E, atCenter χ x X (inFrame J x (chartAt E x x) X) = 1 →
      |potentialForm φ (inFrame J) (atCenter ωg) x X (inFrame J x (chartAt E x x) X)| ≤ R) :
    |τ x| ≤ n*R := by
  have hs := frame_square hJ x (mem_extChartAt_target x)
  let j := inFrame J x (chartAt E x x)
  obtain ⟨T,hT⟩ := exists_metric_frame j hs _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x)
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hs T)
    (frameJ_orthogonal j hs _ (center_skew hχ x) T hT) hd
  have heq := (logVariation_iff_trace j hs _ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x) (potentialForm_skew φ (inFrame J) _ x (center_skew hw x))
    (potentialForm_type φ _ _ x hs (center_type hw x)) T hT e he _).mp (ht x)
  rw [heq, show (n:ℝ)*R = ∑ _i : Fin n, R by simp]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hb _ ?_)
  rw [hT,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow]

set_option maxHeartbeats 1000000 in
/-- Pointwise estimate in terms of real first and second derivatives. The
two constants use only the geometry, independently of the right hand side. -/
theorem trace_of_jets [CompactSpace M] (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hm : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y) :
    ∃ K D : ℝ, 0 < K ∧ 0 ≤ D ∧
      ∀ (φ τ : M → ℝ) (G H : ℝ), ContMDiff I₀ 𝓘(ℝ) 2 φ → TraceDensity n hw hχ φ τ →
      0 ≤ G → 0 ≤ H → ∀ x, ‖mvfderiv I₀ φ x‖ ≤ G →
      (∀ X Y : TangentSpace I₀ x, |hessian I₀ φ x X Y| ≤ H*‖X‖*‖Y‖) →
        |τ x| ≤ n*((1 + H + G*D/2)*K) := by
  obtain ⟨K,hK,hcmp⟩ := uniform_compare hJ hw hχ
  obtain ⟨D,hD,hraw⟩ := uniform_raw J hJ
  refine ⟨K,D,hK,hD,?_⟩
  intro φ τ G H hφ ht hG hH x hg hh
  apply trace_of_projection hd hJ hw hχ ht x
  intro X hx
  have hcomp : atCenter ωg x X (inFrame J x (chartAt E x x) X) ≤
      K * atCenter χ x X (inFrame J x (chartAt E x x) X) := by
    let a := extChartAt I₀ x x
    change ωg _ (chartTangent x a X) (chartTangent x a (inFrame J x a X))
      ≤ K * χ _ (chartTangent x a X) (chartTangent x a (inFrame J x a X))
    rw [frame_intertwines J x (mem_extChartAt_target x)]
    exact hcmp _ _
  rw [hx,mul_one] at hcomp
  have hnorm := (center_metric J ωg hm x X).symm.trans_le hcomp
  exact (potential_diagonal_estimate hJ hw hm hφ hG x hg hh (hraw x) X).trans
    (mul_le_mul_of_nonneg_left hnorm (by positivity))

end MAKH.TwoPoint
