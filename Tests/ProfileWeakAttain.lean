module
import MAKH
import Mathlib.Util.AssertNoSorry

noncomputable section
open Filter Topology MeasureTheory Set InnerProductSpace
open scoped RealInnerProductSpace
namespace MAKH.Profile

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {z : α → ℝ} {σ ρ B P κ C : ℝ} {U : E → ℝ} {G : E → E} {A : ℝ → ℝ}


example (hz : MemLp z 2 μ) (hσ : 0 < σ) (hs : (∫ x, z x ^ 2 ∂μ) = σ ^ 2)
    (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hU : Continuous U) (hG : Continuous G)
    (ht : ∀ a b, ‖a‖ ≤ ρ → ‖b‖ ≤ ρ →
      U b ≤ U a + ⟪G a,b-a⟫ + (C/2)*‖b-a‖^2)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * ρ ^ 2 → κ * (t-s) ≤ A t - A s)
    (hgap : C < 2 * κ * (1+B)) (hP : 0 < P)
    (hmax : ∀ u ∈ feasible (E:=E) μ ρ, (∫ x, U (u x) ∂μ) ≤ A (cost μ z B u))
    (u : ℕ → Lp E 2 μ) (hu : ∀ i, u i ∈ feasible μ ρ)
    (hp : Tendsto (fun i ↦ cost μ z B (u i)) atTop (𝓝 P))
    (hn : Tendsto (fun i ↦ ∫ x, U (u i x) ∂μ) atTop (𝓝 (A P))) :
    ∃ v ∈ feasible (E:=E) μ ρ, ∃ p : ℕ → ℕ, StrictMono p ∧
      Tendsto (u ∘ p) atTop (𝓝 v) ∧ cost μ z B v = P ∧ 0 < cost μ z B v ∧
      (∫ x, U (v x) ∂μ) = A (cost μ z B v) :=
  MAKH.Profile.attain_l2_weak hz hσ hs hρ hB hU hG ht ha hgap hP hmax u hu hp hn

assert_no_sorry MAKH.Profile.attain_l2_weak
#print axioms MAKH.Profile.attain_l2_weak

end MAKH.Profile
