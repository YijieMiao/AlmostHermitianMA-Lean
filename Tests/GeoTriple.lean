module

import MAKH

open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
open MAKH.GeoPath MAKH.Riemannian

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I₀" => 𝓘(ℝ,E)

variable {f : ∀ x : M, TangentSpace I₀ x → TangentSpace I₀ x → TangentSpace I₀ x → ℝ}

example : SmoothTriple E f ↔
    ∀ (p : M) (v : E × E × E × E), v.1 ∈ (extChartAt I₀ p).target →
      ContDiffAt ℝ 1 (inTripleChart E f p) v := Iff.rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M]

example : SmoothTriple E f →
    ∃ C : ℝ, 0 < C ∧ ∀ x : M, TripleBound E f x C :=
  triple_estimate_uniform

variable [IsRiemannianManifold 𝓘(ℝ,E) M]

example : SmoothTriple E f →
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : M} {r : ℝ}, dist x y < r →
      (∀ p : M, IsNormalDomain I₀ M p (ball 0 r)) →
      ∀ {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)},
        Transport (x:=x) (I:=I₀) (segment I₀ r x y) P →
        ∀ V X Y : TangentSpace I₀ x, ‖V‖ ≤ 1 → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
        ‖f (segment I₀ r x y t) (P t V) (P t X) (P t Y) -
          f (segment I₀ r x y s) (P s V) (P s X) (P s Y)‖ ≤ C * dist x y * ‖t-s‖ :=
  parallel_triple_lipschitz

example : SmoothTriple E f →
    ∃ C : ℝ, 0 < C ∧ ∀ {x y : M} {r : ℝ}, dist x y < r →
      (∀ p : M, IsNormalDomain I₀ M p (ball 0 r)) →
      ∀ {P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)},
        Transport (x:=x) (I:=I₀) (segment I₀ r x y) P →
        ∀ V X Y : TangentSpace I₀ x, ‖V‖ ≤ 1 → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ∀ t ∈ Icc (0:ℝ) 1,
        ‖f (segment I₀ r x y t) (P t V) (P t X) (P t Y) -
          f (segment I₀ r x y 0) (P 0 V) (P 0 X) (P 0 Y)‖ ≤ C * dist x y :=
  parallel_triple_change
