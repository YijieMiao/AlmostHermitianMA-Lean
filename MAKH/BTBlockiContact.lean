module

public import MAKH.BTLineMeasure
public import MAKH.KahlerMeanWeak
public import MAKH.BTApproxLimit

@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {x z : E} {u : E → ℝ} {R r : ℝ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {v : Fin n → E} {φ f q : E → ℝ} {μ : Measure (ball z R)}

/-- Translating a potential does not alter its representing measure. -/
theorem Represents.translate (h : Represents J v z R φ μ) (c : ℝ) :
    Represents J v z R (fun x => φ x - c) μ := by
  refine ⟨h.1,fun w hw g hg hs => ?_⟩
  have hw' := hw.translate (-c)
  simp only [sub_neg_eq_add,sub_add_cancel] at hw'
  have he (k : ℕ) :
      density J v (fun x => w k x + c) = density J v (w k) := by
    simpa only [sub_neg_eq_add] using density_translate v J (w k) (-c)
  simpa only [he] using h.2 _ hw' g hg hs

/-- Equality of the measures transfers a density identity from one
potential to another. The two approximating sequences are independent. -/
theorem Represents.transfer (hu : Represents J v z R u μ)
    (hφ : Represents J v z R φ μ) (hp : DecreasingPSH J z R u)
    (hb : ∃ B : ℝ, ∀ y ∈ closedBall z R, |u y| ≤ B)
    (h : Approx J v z R φ f) : Approx J v z R u f := by
  obtain ⟨w,hw⟩ := hp
  obtain ⟨C,hC⟩ := hw.uniform_bound hb
  obtain ⟨a,_,ha,hd,_,ht,hi⟩ := h
  refine ⟨w,C,hw.1,hw.2.1,hC,hw.2.2,fun g hg hs => ?_⟩
  have he := tendsto_nhds_unique (hi g hg hs) (hφ.2 a ⟨ha,hd,ht⟩ g hg hs)
  rw [he]
  exact hu.2 w hw g hg hs

/-- An upper test of u dominates the pointwise density of a C² psh
potential representing the same measure. This only needs the given
measure identity and imposes no modulus of continuity on the density. -/
theorem contact_common_measure (hJ : ∀ X, J (J X) = -X) (hR : 0 < R)
    (hu : Represents J v z R u μ) (hφ : Represents J v z R φ μ)
    (hp : DecreasingPSH J z R u) (hb : ∃ B : ℝ, ∀ y ∈ closedBall z R, |u y| ≤ B)
    (h₂ : ∀ y ∈ closedBall z R, ContDiffAt ℝ 2 φ y)
    (hh : ∀ y ∈ closedBall z R, ∀ X, 0 ≤ Jet.d2 φ y X X + Jet.d2 φ y (J X) (J X))
    (hq : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ ∞ q y)
    (hs : ∀ᶠ y in 𝓝 z, ∀ X : E, 0 ≤ Jet.d2 q y X X + Jet.d2 q y (J X) (J X))
    (hm : IsLocalMax (u-q) z) :
    density J v φ z ≤ density J v q z := by
  have hc : ContinuousOn (density J v φ) (closedBall z R) :=
    (Complex.continuous_re.comp continuous_id.matrix_det).comp_continuousOn
      (matrix_continuousOn J v h₂)
  exact upper_contact hJ (hu.transfer hφ hp hb (approx_c2 v hR h₂ hh)) hc hR hq hs hm

end MAKH.BT
