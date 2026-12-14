module

import MAKH

open MAKH MAKH.AH MAKH.CTW MAKH.Intrinsic Set Metric MeasureTheory Module Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {n : ℕ}
  {hw : IsPositiveForm J ωg} {u f : M → ℝ}

example (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (he : Canonical n hw u f)
    (hu : ∀ p X, X ≠ 0 → 0 < potentialForm u (inFrame J) (atCenter ωg) p X
      (inFrame J p (chartAt E p p) X)) : ∀ p, -(n : ℝ) ≤ f p :=
  canonical_lower hd hJ he hu

example {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {v D G : X → ℝ} {a b L : ℝ} (hL : 0 ≤ L) (hl : ∀ᵐ y ∂ν, -L ≤ D y)
    (hg : ∀ᵐ y ∂ν, -a ≤ G y) (hi : Integrable G ν)
    (hb : (∫ y, |G y| ∂ν) ≤ b)
    (hd : Integrable D ν) (hp : Integrable (fun y ↦ D y * G y) ν)
    (hz : (∫ y, D y ∂ν) = 0)
    (hv : ∀ y, v y ≤ 0) (he : 0 = (∫ y, v y ∂ν) - ∫ y, D y * G y ∂ν) :
    (∫ y, |v y| ∂ν) ≤ L * (b + a) :=
  green_integral_bound hL hl hg hi hb hd hp hz hv he

variable [MeasurableSpace M] {ν : Measure M} {w : M → ℝ} {G : M → M → ℝ}

example : GreenRepresentation n hw ν w G ↔
    ∀ (v f : M → ℝ), ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 v → Canonical n hw v f →
      let D := fun y ↦ Real.exp (-w y) * f y
      Integrable D ν ∧ (∫ y, D y ∂ν) = 0 ∧
      ∀ x, Integrable (fun y ↦ D y * G x y) ν ∧
        v x = (∫ y, v y ∂ν) - ∫ y, D y * G x y ∂ν := Iff.rfl

example [IsProbabilityMeasure ν] [CompactSpace M] [Nonempty M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hc : Continuous w) (hg : GreenRepresentation n hw ν w G) {A B : ℝ}
    (hi : ∀ x, Integrable (G x) ν) (ha : ∀ x, ∀ᵐ y ∂ν, -A ≤ G x y)
    (hb : ∀ x, (∫ y, |G x y| ∂ν) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : M → ℝ, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) 2 v →
      sSup (range v) = 0 →
      (∀ p X, X ≠ 0 → 0 < potentialForm v (inFrame J) (atCenter ωg) p X
        (inFrame J p (chartAt E p p) X)) → (∫ x, |v x| ∂ν) ≤ C :=
  l1_of_green hd hJ hw hc hg hi ha hb
