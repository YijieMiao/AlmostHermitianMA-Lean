module

public import MAKH.BTDiagonal

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

variable {a : ℕ → E → ℝ} {w : ℕ → ℕ → E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem density_add_const (J : E →L[ℝ] E) (v : Fin n → E) (u : E → ℝ) (c : ℝ) :
    density J v (fun y => u y + c) = density J v u := by
  have he : Chart.dc (fun _ => J) (fun y => u y + c) = Chart.dc (fun _ => J) u := by
    funext x
    rw [Chart.dc,Chart.dc,fderiv_add_const]
  funext x
  simp only [density,matrix,Chart.complexHessian,Chart.type11,Chart.ddc,he]

/-- Monotone convergence for general plurisubharmonic approximants,
not necessarily smooth. Each measure is the unique regular weak limit
whenever the corresponding potential is bounded. -/
theorem Represents.monotone_convergence {μ : Measure (ball z R)}
    {ν : ℕ → Measure (ball z R)} (h : Represents J v z R u μ)
    (hp : DecreasingPSH J z R u) (ha' : ∀ j, DecreasingPSH J z R (a j))
    (hn : ∀ j, Represents J v z R (a j) (ν j))
    (ha : ∀ x ∈ closedBall z R, Antitone (fun j => a j x))
    (ht : ∀ x ∈ closedBall z R, Tendsto (fun j => a j x) atTop (𝓝 (u x)))
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    Tendsto (fun j => ∫ x : ball z R, g x ∂ν j) atTop (𝓝 (∫ x : ball z R, g x ∂μ)) := by
  choose w hw using ha'
  let L := ∫ x : ball z R, g x ∂μ
  let A (j : ℕ) := ∫ x : ball z R, g x ∂ν j
  let B (j k : ℕ) := ∫ x in closedBall z R, g x * density J v (w j k) x
  have hrow (j : ℕ) : Tendsto (B j) atTop (𝓝 (A j)) := (hn j).2 _ (hw j) g hg hs
  change Tendsto A atTop (𝓝 L)
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hbad
  let P (j k : ℕ) := ε/2 ≤ dist (B j k) L
  have hP (N : ℕ) : ∃ j ≥ N, ∀ᶠ k in atTop, P j k := by
    obtain ⟨j,hj,hj'⟩ := hbad N
    refine ⟨j,hj,?_⟩
    filter_upwards [(hrow j).eventually (ball_mem_nhds _ (half_pos hε))] with k hk
    have hd : dist (B j k) (A j) < ε/2 := mem_ball.mp hk
    unfold P
    linarith only [hj',hd,dist_triangle_left (A j) L (B j k)]
  obtain ⟨τ,hτ,hd⟩ := diagonal_decreases hw ha ht hp hP
  have ht' : Tendsto (fun i => B (τ i).1 (τ i).2) atTop (𝓝 L) := by
    simpa only [B,density_add_const] using h.2 _ hd g hg hs
  obtain ⟨i,hi⟩ := (ht'.eventually (ball_mem_nhds L (half_pos hε))).exists
  exact (hτ i).not_gt (mem_ball.mp hi)

end MAKH.BT
