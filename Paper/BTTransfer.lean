module
public import Paper.BTMixed
public import MAKH.BTOperator
public import Mathlib.Topology.UrysohnsLemma

/-! # Two-index passage in the Bedford–Taylor recursion

A fixed test times a smooth regularization is admissible for weak convergence.
The second limit against a fixed Radon measure uses dominated convergence.
The diagonal is chosen after both limits have been identified. -/
@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : E →L[ℝ] E} {n : ℕ} {z : E} {R : ℝ} {v : Fin n → E}
  {u a p q η g : E → ℝ} {w b : ℕ → E → ℝ}

theorem matrix_eq_zero_off_support (J : E →L[ℝ] E) (v : Fin n → E)
    {x : E} (hx : x ∉ tsupport g) : matrix J v g x = 0 := by
  have h : Chart.dc (fun _ => J) g =ᶠ[𝓝 x] 0 := by
    filter_upwards [(notMem_tsupport_iff_eventuallyEq.mp hx).fderiv (𝕜:=ℝ)] with y hy
    simp [Chart.dc,hy]
  have he := h.fderiv_eq (𝕜:=ℝ)
  ext i j
  simp [matrix,Chart.complexHessian,Chart.type11,Chart.ddc,he]; rfl

omit [InnerProductSpace ℝ E] in
theorem support_boundary (hs : tsupport g ⊆ ball z R) :
    ∀ᶠ x in 𝓝ˢ (sphere z R), g x = 0 := by
  rw [Filter.Eventually,mem_nhdsSet_iff_forall]
  intro x hx
  exact notMem_tsupport_iff_eventuallyEq.mp fun h =>
    Set.disjoint_left.mp sphere_disjoint_ball hx (hs h)

theorem mul_regularization (hw : SmoothPSH J u (closedBall z R))
    (hc : Continuous η) (hs : tsupport η ⊆ ball z R) :
    Continuous (fun x => η x * u x) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ tsupport η
  · exact hc.continuousAt.mul (hw x (ball_subset_closedBall (hs h))).1.continuousAt
  · apply (continuousAt_const (y:=(0:ℝ))).congr
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
    simp [hy]

/-- Diagonal convergence determines the iterated limit. Strict monotonicity
ensures that both chosen sequences preserve the order of regularization. -/
theorem iterated_diagonal {F : ℕ → ℕ → ℝ} {f : ℕ → ℝ} {L A : ℝ}
    (hrow : ∀ m, Tendsto (F m) atTop (𝓝 (f m))) (hf : Tendsto f atTop (𝓝 L))
    (hd : ∀ i j : ℕ → ℕ, StrictMono i → StrictMono j →
      Tendsto (fun k => F (i k) (j k)) atTop (𝓝 A)) : L = A := by
  by_contra h
  let ε := dist L A / 3
  have he : 0 < ε := div_pos (dist_pos.mpr h) (by norm_num)
  have ex (m : ℕ) : ∃ j, m ≤ j ∧ dist (F m j) (f m) < ε :=
    ((eventually_ge_atTop m).and ((hrow m).eventually (ball_mem_nhds _ he))).exists
  choose j hj hc using ex
  obtain ⟨i,hi,hi'⟩ := strictMono_subseq_of_id_le hj
  obtain ⟨k,hk,hk'⟩ := ((((hf.comp hi.tendsto_atTop).eventually (ball_mem_nhds _ he))).and
    ((hd i _ hi hi').eventually (ball_mem_nhds _ he))).exists
  have ha : dist (f (i k)) L < ε := hk
  have hb : dist (F (i k) (j (i k))) A < ε := hk'
  have hd₁ := dist_triangle_left L (F (i k) (j (i k))) (f (i k))
  have hd₂ := dist_triangle L (F (i k) (j (i k))) A
  rw [dist_comm (f (i k)) (F (i k) (j (i k)))] at hd₁
  unfold ε at ha hb hc
  linarith only [hd₁,hd₂,ha,hb,hc (i k)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem test_cutoff (hs : tsupport g ⊆ ball z R) :
    ∃ η : E → ℝ, Continuous η ∧ tsupport η ⊆ ball z R ∧ EqOn η 1 (tsupport g) := by
  obtain ⟨η,hη,he,_⟩ := exists_tsupport_one_of_isOpen_isClosed isOpen_ball
    ((isCompact_closedBall z R).of_isClosed_subset isClosed_closure
      (closure_minimal ball_subset_closedBall isClosed_closedBall)) (isClosed_tsupport _) hs
  exact ⟨η,η.continuous,hη,he⟩

theorem weighted_test_limit {μ : Measure (ball z R)} (hm : μ.Regular)
    (hw : DecreasesTo J z R u w) (bu : BallBound z R u)
    (hc : Continuous η) (hs : tsupport η ⊆ ball z R) :
    Tendsto (fun k => ∫ x : ball z R, η x * w k x ∂μ) atTop
      (𝓝 (∫ x : ball z R, η x * u x ∂μ)) := by
  obtain ⟨B,hB⟩ := hw.uniform_bound bu
  obtain ⟨φ,hφ⟩ := restrict_test hc hs
  have hi := (map_continuous φ).norm.integrable_of_hasCompactSupport
    (μ:=μ) φ.hasCompactSupport.norm
  refine tendsto_integral_of_dominated_convergence (fun x => ‖φ x‖ * B)
    (fun j => ((mul_regularization (hw.1 j) hc hs).comp
      continuous_subtype_val).aestronglyMeasurable) (hi.mul_const B)
      (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul,hφ,Real.norm_eq_abs (w j _)]
    exact mul_le_mul_of_nonneg_left (hB j x (ball_subset_closedBall x.2)) (norm_nonneg _)
  · exact (hw.2.2 x (ball_subset_closedBall x.2)).const_mul _
end MAKH.BT
