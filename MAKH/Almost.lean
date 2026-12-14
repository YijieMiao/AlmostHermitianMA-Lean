module

public import MAKH.IntrinsicNormalization
public import MAKH.LeviPullback
public import MAKH.LeviTransition

@[expose] public section

/-! Almost Hermitian data on actual tangent spaces.
Smoothness of the tensor fields is expressed in the chart trivializations
obtained by differentiating inverse charts. Neither admissibility nor any
elliptic estimate is included in the hypotheses on the background. -/

noncomputable section
open Bundle Filter Topology ContinuousLinearMap
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Riemannian MAKH.Intrinsic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

abbrev EndField (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x
abbrev TwoField (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ

def inFrame (J : EndField E M) (p : M) (z : E) : E →L[ℝ] E :=
  (chartTangent p z).inverse.comp
    ((J ((extChartAt 𝓘(ℝ, E) p).symm z)).comp (chartTangent p z))

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]

def inFrameForm (ωg : TwoField E M) (p : M) (z : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  ((compL ℝ E _ ℝ).flip (chartTangent p z)).comp
    ((ωg ((extChartAt 𝓘(ℝ, E) p).symm z)).comp (chartTangent p z))

def IsComplexField (J : EndField E M) : Prop :=
  (∀ p, ContDiffOn ℝ ∞ (inFrame J p) (extChartAt 𝓘(ℝ, E) p).target) ∧
  ∀ p v, J p (J p v) = -v

def IsPositiveForm (J : EndField E M) (ωg : TwoField E M) : Prop :=
  (∀ p, ContDiffOn ℝ ∞ (inFrameForm ωg p) (extChartAt 𝓘(ℝ, E) p).target) ∧
  (∀ p v w, ωg p v w = -ωg p w v) ∧ (∀ p v w, ωg p (J p v) (J p w) = ωg p v w) ∧
  ∀ p v, v ≠ 0 → 0 < ωg p v (J p v)

def atCenter (ωg : TwoField E M) (p : M) := inFrameForm ωg p (chartAt E p p)

variable [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : EndField E M} {ωg χ : TwoField E M}

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem frame_intertwines (J : EndField E M) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (X : E) :
    chartTangent p z (inFrame J p z X) =
      J ((extChartAt 𝓘(ℝ, E) p).symm z) (chartTangent p z X) := by
  exact ((chartTangent_invertible p hz).inverse_apply_eq.mp rfl).symm

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
theorem frame_square (h : IsComplexField J) (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (X : E) :
    inFrame J p z (inFrame J p z X) = -X := by
  apply (chartTangent_invertible p hz).injective
  rw [frame_intertwines J p hz,frame_intertwines J p hz,h.2,map_neg]

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem center_skew (h : IsPositiveForm J ωg) (p : M) (X Y : E) :
    atCenter ωg p X Y = -atCenter ωg p Y X := h.2.1 _ _ _

theorem center_type (h : IsPositiveForm J ωg) (p : M) (X Y : E) :
    atCenter ωg p (inFrame J p (chartAt E p p) X) (inFrame J p (chartAt E p p) Y) =
      atCenter ωg p X Y := by
  let z := extChartAt 𝓘(ℝ, E) p p
  let T := chartTangent p z
  change ωg _ (chartTangent p z (inFrame J p z X)) (chartTangent p z (inFrame J p z Y)) =
    ωg _ (T X) (T Y)
  rw [frame_intertwines J p (mem_extChartAt_target p),
    frame_intertwines J p (mem_extChartAt_target p)]
  exact h.2.2.1 _ _ _

theorem center_positive (h : IsPositiveForm J ωg) (p : M) (X : E) (hx : X ≠ 0) :
    0 < atCenter ωg p X (inFrame J p (chartAt E p p) X) := by
  let z := extChartAt 𝓘(ℝ, E) p p
  change 0 < ωg _ (chartTangent p z X) (chartTangent p z (inFrame J p z X))
  rw [frame_intertwines J p (mem_extChartAt_target p)]
  exact h.2.2.2 _ _ (fun he => hx ((chartTangent_invertible p
    (mem_extChartAt_target p)).injective (he.trans (map_zero _).symm)))

theorem background_metric
    (h : ∀ p X Y, ωg p X (J p Y) = inner ℝ X Y)
    (p : M) {z : E} (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (X Y : E) :
    inFrameForm ωg p z X (inFrame J p z Y) = chartMetric p z X Y := by
  change ωg _ (chartTangent p z X) (chartTangent p z (inFrame J p z Y)) = _
  rw [frame_intertwines J p hz,h,chartMetric_apply]

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem frame_differentiable (h : IsComplexField J) (p : M) :
    DifferentiableAt ℝ (inFrame J p) (chartAt E p p) := by
  have ho : IsOpen (extChartAt 𝓘(ℝ, E) p).target := by
    simpa [mfld_simps] using (chartAt E p).open_target
  exact (ho.contDiffOn_iff.mp (h.1 p) (mem_extChartAt_target p)).differentiableAt (by simp)

end MAKH.AH
