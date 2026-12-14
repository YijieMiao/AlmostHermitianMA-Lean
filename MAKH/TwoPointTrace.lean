module

public import MAKH.CTWSolveContinuous
public import MAKH.AlmostBounds

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric Module TauCeti TauCeti.Manifold MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace
namespace MAKH.TwoPoint
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)

open MAKH.AH MAKH.Intrinsic MAKH.CTW
variable {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}

/-- The intrinsic trace of the positive potential form relative to χ.
The equivalence with the sum in any adapted χ-unitary frame follows
from CTW.logVariation_iff_trace. -/
def TraceDensity (n : ℕ) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (φ τ : M → ℝ) : Prop :=
  ∀ x, LogVariation n (atCenter χ x) (potentialForm φ (inFrame J) (atCenter ωg) x)
    (center_skew hχ x) (potentialForm_skew φ _ _ x (center_skew hw x)) (τ x)

theorem trace_exists (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) (φ : M → ℝ) :
    ∃! τ, TraceDensity n hw hχ φ τ := by
  have h (x : M) :=
    exists_unique_logVariation hd _ (frame_square hj x (mem_extChartAt_target x))
      _ _ (center_skew hχ x) (center_type hχ x) (center_positive hχ x)
      (potentialForm_skew φ (inFrame J) _ x (center_skew hw x))
      (potentialForm_type φ _ _ x (frame_square hj x (mem_extChartAt_target x)) (center_type hw x))
  choose τ ht using fun x => (h x).exists
  exact ⟨τ,ht,fun _ hu => funext (fun x => (h x).unique (hu x) (ht x))⟩

/-- The additive background error is independent of φ and of F. -/
theorem trace_majorant [CompactSpace M] (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {φ F : M → ℝ} {b : ℝ}, solution n hw hχ φ F b →
      ∀ {τ f : M → ℝ}, TraceDensity n hw hχ φ τ → Canonical n hχ φ f →
        ∀ x, 0 ≤ τ x ∧ τ x ≤ A + f x := by
  obtain ⟨K,hK,h⟩ := uniform_compare hj hw hχ
  refine ⟨n*K,by positivity,?_⟩
  intro φ F b hs τ f ht hf x
  have hJ := frame_square hj x (mem_extChartAt_target x)
  let z := chartAt E x x
  let j := inFrame J x z
  obtain ⟨T,hT⟩ := exists_metric_frame j hJ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x)
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hJ T)
    (frameJ_orthogonal j hJ _ (center_skew hχ x) T hT) hd
  have ht' := (logVariation_iff_trace j hJ _ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x) (potentialForm_skew φ (inFrame J) _ x (center_skew hw x))
    (potentialForm_type φ _ _ x hJ (center_type hw x)) T hT e he _).mp (ht x)
  have hf' := (logVariation_iff_trace j hJ _ _ (center_skew hχ x) (center_type hχ x)
    (center_positive hχ x) _ (direction_type _ hJ) T hT e he _).mp (hf x)
  rw [ht',hf']
  constructor
  · refine Finset.sum_nonneg fun i _ => (hs.2.2.1 x _ ?_).le
    exact fun hz => e.orthonormal.ne_zero _ (T.injective (hz.trans (map_zero T).symm))
  have hcmp (X : E) : atCenter ωg x X (j X) ≤ K*atCenter χ x X (j X) := by
    let a := extChartAt I₀ x x
    change ωg _ (Riemannian.chartTangent x a X) (Riemannian.chartTangent x a (inFrame J x a X))
      ≤ K * χ _ (Riemannian.chartTangent x a X) (Riemannian.chartTangent x a (inFrame J x a X))
    rw [frame_intertwines J x (mem_extChartAt_target x)]
    exact h _ _
  rw [show (n:ℝ)*K = ∑ _i : Fin n, K by simp,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [potentialForm_apply,direction_apply]
  apply add_le_add_left
  have hh := hcmp (T (e (.inl i)))
  change _ ≤ K*atCenter χ x _ (inFrame J x (chartAt E x x) _) at hh
  rw [hT,real_inner_self_eq_norm_sq,e.norm_eq_one,one_pow,mul_one] at hh
  exact hh

end MAKH.TwoPoint
