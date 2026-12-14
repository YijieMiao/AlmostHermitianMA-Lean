module

public import MAKH.ViscTests

@[expose] public section

/-!
# Literal upper and lower contacts in the viscosity definition

Adding a constant to a test changes neither the real two-form nor its
exterior density. This permits normalizing the value at the contact point
before imposing the cone and determinant tests of MA §4.4.
-/

open Bundle Filter Topology Set
open scoped Manifold

namespace MAKH.AH
open MAKH.Intrinsic MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The complex Hessian and the full form are insensitive to the
constant used to normalize a touching test. -/
theorem localForm_translate (I : E → E →L[ℝ] E) (ω : E → Tensor E)
    (z : E) (q : E → ℝ) (a : ℝ) :
    localForm I ω (fun y ↦ q y + a) z = localForm I ω q z := by
  have he : Chart.dc I (fun y ↦ q y + a) = Chart.dc I q := by
    funext y
    rw [Chart.dc, Chart.dc, fderiv_add_const]
  ext X Y
  simp only [localForm_apply, Chart.complexHessian, Chart.type11, Chart.ddc, he]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}

theorem testCone_translate (J : EndField E M) (ωg : TwoField E M) (p : M)
    (z : E) (q : E → ℝ) (a : ℝ) :
    testCone J ωg p z (fun y ↦ q y + a) ↔ testCone J ωg p z q := by
  simp only [testCone, localForm_translate]

variable [FiniteDimensional ℝ E] {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {v F : M → ℝ} {c : ℝ}

theorem testDensity_translate (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (p : M) (z : E) (q : E → ℝ) (a r : ℝ) :
    testDensity n hw hχ p z (fun y ↦ q y + a) r ↔ testDensity n hw hχ p z q r := by
  have h (A B : Tensor E) (hA : ∀ X Y, A X Y = -A Y X) (hB : ∀ X Y, B X Y = -B Y X)
      (he : A = B) : realWedge A hA = realWedge B hB := by subst B; rfl
  unfold testDensity
  rw [h _ _ (localForm_skew (form_skew hw p z)) (localForm_skew (form_skew hw p z))
    (localForm_translate (inFrame J p) (inFrameForm ωg p) z q a)]

/-- The normalized viscosity definition with equality at the contact
point, for tests from both sides. A lower test outside the cone gives
no condition. -/
theorem viscosity_iff_touch :
    viscosity n hw hχ v F c ↔
      Continuous v ∧ sSup (range v) = 0 ∧
      ∀ (p : M) (z : E), z ∈ (extChartAt 𝓘(ℝ,E) p).target →
        ∀ q : E → ℝ, ContDiffAt ℝ 2 q z → q z = localPotential E v p z →
          ((∀ᶠ y in 𝓝 z, localPotential E v p y ≤ q y) →
            testCone J ωg p z q ∧ ∃ r, testDensity n hw hχ p z q r ∧
              Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + c) ≤ r) ∧
          ((∀ᶠ y in 𝓝 z, q y ≤ localPotential E v p y) →
            testCone J ωg p z q → ∃ r, testDensity n hw hχ p z q r ∧
              r ≤ Real.exp (F ((extChartAt 𝓘(ℝ,E) p).symm z) + c)) := by
  constructor
  · rintro ⟨hc,hn,h⟩
    refine ⟨hc, hn, ?_⟩
    intro p z hz q hq he
    constructor
    · intro hle
      apply (h p z hz q hq).1
      filter_upwards [hle] with y hy
      change localPotential E v p y - q y ≤ localPotential E v p z - q z
      rwa [he, sub_self, sub_nonpos]
    · intro hle
      apply (h p z hz q hq).2
      filter_upwards [hle] with y hy
      change localPotential E v p z - q z ≤ localPotential E v p y - q y
      rwa [he, sub_self, sub_nonneg]
  · rintro ⟨hc,hn,h⟩
    refine ⟨hc, hn, ?_⟩
    intro p z hz q hq
    let a := localPotential E v p z - q z
    have he : q z + a = localPotential E v p z := add_sub_cancel _ _
    have ht := h p z hz (fun y ↦ q y + a) (hq.add contDiffAt_const) he
    simp only [testDensity_translate, testCone_translate] at ht
    constructor
    · intro hmax
      apply ht.1
      filter_upwards [hmax] with y hy
      rw [add_comm]
      exact sub_le_iff_le_add.mp hy
    · intro hmin
      apply ht.2
      filter_upwards [hmin] with y hy
      rw [add_comm]
      exact le_sub_iff_add_le.mp hy

end MAKH.AH
