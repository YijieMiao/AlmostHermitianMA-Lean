module

import MAKH

open Set Filter Topology MAKH.Profile

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T : H →L[ℝ] E} {B κ C D P : ℝ} {S : Set H} {A : ℝ → ℝ} {F : H → ℝ}

example (u : H) : energy T B u = (1 + B) * ‖u‖ ^ 2 - B * ‖T u‖ ^ 2 := rfl

example (u v : H) :
    4 * ((energy T B u + energy T B v) / 2 - energy T B (midpoint ℝ u v)) =
      (1 + B) * ‖u - v‖ ^ 2 - B * ‖T u - T v‖ ^ 2 :=
  energy_midpoint T B u v

example (hT : ∀ u, ‖T u‖ ≤ ‖u‖) (hB : 0 ≤ B)
    (hs : Convex ℝ S) (hb : ∀ u ∈ S, ‖u‖ ≤ D)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * D ^ 2 → κ * (t-s) ≤ A t - A s)
    (hf : ∀ u ∈ S, ∀ v ∈ S, (F u + F v) / 2 ≤ F (midpoint ℝ u v) + C * ‖u - v‖ ^ 2 / 8)
    (hmax : ∀ u ∈ S, F u ≤ A (energy T B u)) {u v : H} (hu : u ∈ S) (hv : v ∈ S) :
    (2 * κ * (1+B) - C) * ‖u - v‖ ^ 2 ≤
      8 * (A ((energy T B u + energy T B v) / 2) - (F u + F v) / 2) +
        2 * κ * B * ‖T u - T v‖ ^ 2 :=
  midpoint_defect hT hB hs hb ha hf hmax hu hv

example [CompleteSpace H] [FiniteDimensional ℝ E]
    (hT : ∀ u, ‖T u‖ ≤ ‖u‖) (hB : 0 ≤ B)
    (hs : Convex ℝ S) (hcl : IsClosed S) (hb : ∀ u ∈ S, ‖u‖ ≤ D)
    (ha : ∀ s t, 0 ≤ s → s ≤ t → t ≤ (1+B) * D ^ 2 → κ * (t-s) ≤ A t - A s)
    (hf : ∀ u ∈ S, ∀ v ∈ S, (F u + F v) / 2 ≤ F (midpoint ℝ u v) + C * ‖u - v‖ ^ 2 / 8)
    (hmax : ∀ u ∈ S, F u ≤ A (energy T B u))
    (hgap : C < 2 * κ * (1+B)) (hP : 0 < P) (hA : ContinuousAt A P)
    (hF : ContinuousOn F S)
    (u : ℕ → H) (hu : ∀ n, u n ∈ S) (hp : Tendsto (fun n => energy T B (u n)) atTop (𝓝 P))
    (hn : Tendsto (fun n => F (u n)) atTop (𝓝 (A P))) :
    ∃ x ∈ S, ∃ j : ℕ → ℕ, StrictMono j ∧ Tendsto (u ∘ j) atTop (𝓝 x) ∧
      energy T B x = P ∧ 0 < energy T B x ∧ F x = A (energy T B x) :=
  attain_positive_scale hT hB hs hcl hb ha hf hmax hgap hP hA hF u hu hp hn
