module
public import Paper.MeanLocal
public import Paper.BTDefinition
public import MAKH.BTApproxLimit

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff
namespace MAKH.BT.Radial.Kernel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {z : E} {r R : ℝ} {n : ℕ} {J : E →L[ℝ] E} {f : E → ℝ}

/-- On a smaller ball the radial regularizations of a classical potential
recover the recursive measure. Its action on every compactly supported
continuous test is integration against the classical determinant. -/
theorem radial_product (k : Kernel μ) (v : Fin n → E)
    (hJ : ∀ X, J (J X) = -X) (hN : ∀ X, ‖J X‖ = ‖X‖)
    (hr : 0 < r) (hrR : r < R) (hf : ∀ x ∈ closedBall z R, ContDiffAt ℝ 2 f x)
    (hp : ∀ x ∈ closedBall z R, ∀ X, 0 ≤ Jet.d2 f x X X + Jet.d2 f x (J X) (J X))
    {δ : ℕ → ℝ} (hs : ∀ i, δ i ∈ Ioo 0 (R-r)) (ha : Antitone δ)
    (ht : Tendsto δ atTop (𝓝[>] 0)) :
    ∃! σ : Measure (ball z r), RecursiveProduct J v z r f σ ∧
      ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z r →
        Tendsto (fun i => ∫ x in closedBall z r, g x * density J v (k.mollify f (δ i)) x)
          atTop (𝓝 (∫ x : ball z r, g x ∂σ)) ∧
        (∫ x : ball z r, g x ∂σ) = ∫ x in closedBall z r, g x * density J v f x := by
  have hd := k.decreases hJ hN (hr.trans hrR) hrR hf hp hs ha ht
  have hu : DecreasingPSH J z r f := ⟨_,hd⟩
  have sub := closedBall_subset_closedBall (x:=z) hrR.le
  have hc : ContinuousOn f (closedBall z r) := fun y hy =>
    (hf y (sub hy)).continuousAt.continuousWithinAt
  have hb : BallBound z r f := by
    simpa only [Real.norm_eq_abs, BallBound] using (isCompact_closedBall z r).exists_bound_of_continuousOn hc
  obtain ⟨σ,hσ,huniq⟩ := exists_unique_recursive hJ v hr hu hb
  have hrep := (represents_iff_recursive hJ v hr hu hb σ).mpr hσ
  refine ⟨σ,⟨hσ,?_⟩,fun τ hτ => huniq τ hτ.1⟩
  intro g hg hgs
  have hl := hrep.2 _ hd g hg hgs
  exact ⟨hl,tendsto_nhds_unique hl
    (weakEquation_c2 hJ v hr (fun y hy => hf y (sub hy)) (fun y hy => hp y (sub hy))
      _ hd g hg hgs)⟩
end MAKH.BT.Radial.Kernel
