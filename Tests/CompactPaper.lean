module
import MAKH
import Mathlib.Util.AssertNoSorry

open MAKH.AH Filter Topology Set Bundle
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

-- The modulus is chosen before both F and φ. No condition on derivatives of F.
example (hd : Module.finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hg : IsPositiveForm J ωg) (hr : IsPositiveForm J χ) (B : ℝ) :
    ∃ w : ℝ → ℝ, w 0 = 0 ∧ Monotone w ∧ (∀ s, 0 ≤ w s) ∧
      Tendsto w (𝓝[>] 0) (𝓝 0) ∧
      ∀ (F : M → ℝ), (∀ z, |F z| ≤ B) → ∀ (b : ℝ) (φ : M → ℝ),
        solution n hg hr φ F b → ∀ x y, |φ x - φ y| ≤ w (dist x y) := by
  obtain ⟨w,hw,hmono,h0,ht,h⟩ := MAKH.Abp.lemma_2_1 hd hj hg hr B
  exact ⟨w,h0,hmono,hw,ht,fun F hf b φ he => h φ F b he hf⟩

assert_no_sorry MAKH.Abp.lemma_2_1
#print axioms MAKH.Abp.lemma_2_1
