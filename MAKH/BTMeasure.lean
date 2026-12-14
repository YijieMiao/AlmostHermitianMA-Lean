module

public import MAKH.BTRadon
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- The local Bedford–Taylor measure, normalized by the chosen complex
frame. Tests have support strictly inside the ball, so the measure is
defined on the open ball itself. Existence of approximations is separate. -/
def Represents (J : E →L[ℝ] E) (v : Fin n → E) (z : E) (R : ℝ) (u : E → ℝ)
    (μ : Measure (ball z R)) : Prop :=
  μ.Regular ∧ ∀ w, DecreasesTo J z R u w →
    ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      Tendsto (fun j => ∫ x in closedBall z R, g x * density J v (w j) x) atTop
        (𝓝 (∫ x : ball z R, g x ∂μ))

/-- Existence and uniqueness of the local weak Monge–Ampère measure of
a bounded decreasing limit. Both assertions use the actual determinant
densities of the smooth approximants. -/
theorem exists_unique_measure (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) (hp : DecreasingPSH J z R u)
    (hu : ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B) :
    ∃! μ : Measure (ball z R), Represents J v z R u μ := by
  obtain ⟨w,hw⟩ := hp
  have ht (g : E → ℝ) (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
      ∃ a : ℝ, Tendsto (fun j => ∫ x in closedBall z R, g x*density J v (w j) x)
        atTop (𝓝 a) := by
    obtain ⟨a,ha⟩ := weak_limit hJ v hR ⟨w,hw⟩ hu hg hs
    exact ⟨a,ha w hw⟩
  obtain ⟨μ,hm,hm'⟩ := represent_test_limits (fun j => (hw.1 j).continuousOn v)
    (fun j => (hw.1 j).nonneg hJ v) ht
  refine ⟨μ,⟨hm,?_⟩,?_⟩
  · intro b hb g hg hs
    have hh := (weak_independent hJ v hR hb hw hu hg hs).add (hm' g hg hs)
    simpa only [zero_add,sub_add_cancel] using hh
  · intro ν hn
    exact equal_on_tests hn.1 hm fun g hg hs =>
      tendsto_nhds_unique (hn.2 w hw g hg hs) (hm' g hg hs)

/-- The right-hand side as an actual Borel measure on the chart ball. -/
def weightedVolume (z : E) (R : ℝ) (f : E → ℝ) : Measure (ball z R) :=
  ((volume : Measure E).comap (Subtype.val : ball z R → E)).withDensity
    (fun x => ENNReal.ofReal (f x))

theorem weightedVolume_regular (hf : ContinuousOn f (ball z R)) :
    (weightedVolume z R f).Regular := by
  let s := ball z R
  let : LocallyCompactSpace s := isOpen_ball.locallyCompactSpace
  let m := (volume : Measure E).comap (Subtype.val : s → E)
  have : IsFiniteMeasureOnCompacts m :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_ball)
  have : IsLocallyFiniteMeasure (weightedVolume z R f) :=
    IsLocallyFiniteMeasure.withDensity_ofReal
      (continuousOn_iff_continuous_domRestrict.mp hf)
  infer_instance

theorem integral_weightedVolume (hf : ContinuousOn f (ball z R))
    (hp : ∀ x ∈ ball z R, 0 ≤ f x) {g : E → ℝ} (hs : tsupport g ⊆ ball z R) :
    (∫ x : ball z R, g x ∂weightedVolume z R f) =
      ∫ x in closedBall z R, g x * f x := by
  have hc : Continuous (fun x : ball z R => f x) :=
    continuousOn_iff_continuous_domRestrict.mp hf
  have hz (x : E) (hx : x ∉ ball z R) : g x * f x = 0 :=
    mul_eq_zero_of_left (Classical.byContradiction fun h => hx (hs (subset_tsupport g h))) _
  calc
    _ = ∫ x : ball z R, g x * f x ∂(volume : Measure E).comap Subtype.val := by
      unfold weightedVolume
      rw [integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (Eventually.of_forall fun x => by
        simp only [smul_eq_mul,ENNReal.toReal_ofReal (hp x x.2),mul_comm])
    _ = ∫ x in ball z R, g x * f x :=
      integral_subtype_comap measurableSet_ball (fun x => g x * f x)
    _ = ∫ x, g x * f x := setIntegral_eq_integral_of_forall_compl_eq_zero hz
    _ = _ := (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hz x (fun h => hx (ball_subset_closedBall h)))).symm

/-- Equivalence with the equality of regular Borel measures for every
continuous nonnegative density on the open ball. -/
theorem approx_iff_measure (hJ : ∀ X, J (J X) = -X) (hR : 0 < R)
    (hf : ContinuousOn f (ball z R)) (hp : ∀ x ∈ ball z R, 0 ≤ f x) :
    Approx J v z R u f ↔ (∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B) ∧
      DecreasingPSH J z R u ∧ Represents J v z R u (weightedVolume z R f) := by
  rw [approx_iff hJ hR]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h
    refine ⟨weightedVolume_regular hf,fun w hw g hg hs => ?_⟩
    rw [integral_weightedVolume hf hp hs]
    exact h w hw g hg hs
  · intro h w hw g hg hs
    rw [← integral_weightedVolume hf hp hs]
    exact h.2 w hw g hg hs

end MAKH.BT
