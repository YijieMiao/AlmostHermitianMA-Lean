module
public import Paper.BTPolar

/-! # The mixed Monge–Ampère measure

For n free vectors v, the density of n copies of the fully polarized
mixed product with n−1 factors u and one factor q is the directional
derivative of the determinant. The limiting measure is independent of
both regularizing sequences, which can approach their limits at different
rates. No continuity of either limit potential is assumed. -/
@[expose] public section
noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff MatrixOrder ComplexOrder
namespace MAKH.BT
set_option maxHeartbeats 1600000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : E →L[ℝ] E} {n : ℕ} {z : E} {R : ℝ} {u q g : E → ℝ} {w b : ℕ → E → ℝ}

def BallBound (z : E) (R : ℝ) (u : E → ℝ) := ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B

omit [InnerProductSpace ℝ E] in
theorem BallBound.ray (hu : BallBound z R u) (hq : BallBound z R q) (t : ℝ) :
    BallBound z R (u + t • q) := by
  obtain ⟨A,hA⟩ := hu
  obtain ⟨B,hB⟩ := hq
  refine ⟨A+|t| *B,fun x hx => ?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact (abs_add_le _ _).trans (add_le_add (hA x hx) (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hB x hx) (abs_nonneg _)))

theorem DecreasesTo.ray (hu : DecreasesTo J z R u w) (hq : DecreasesTo J z R q b)
    {t : ℝ} (ht : 0 ≤ t) :
    DecreasesTo J z R (u + t • q) (fun j => w j + t • b j) := by
  exact ⟨fun j => (hu.1 j).ray (hq.1 j) ht,
    fun x hx _ _ hij => add_le_add (hu.2.1 x hx hij) (mul_le_mul_of_nonneg_left
        (hq.2.1 x hx hij) ht),
    fun x hx => (hu.2.2 x hx).add ((hq.2.2 x hx).const_mul t)⟩

theorem SmoothPSH.constant_approx (hu : SmoothPSH J u (closedBall z R)) :
    DecreasesTo J z R u (fun _ => u) :=
  ⟨fun _ => hu,fun _ _ _ _ _ => le_rfl,fun _ _ => tendsto_const_nhds⟩

def mixedDensity (J : E →L[ℝ] E) (v : Fin n → E) (u q : E → ℝ) (x : E) : ℝ :=
  (lin (matrix J v u x) (matrix J v q x)).re

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {v : Fin n → E}

theorem polar_integral (hJ : ∀ X, J (J X) = -X) (hn : 0 < n)
    (v : Fin n → E) (hu : SmoothPSH J u (closedBall z R))
    (hq : SmoothPSH J q (closedBall z R)) (hg : Continuous g) :
    (∫ x in closedBall z R, g x * mixedDensity J v u q x) =
      ∑ k ∈ Finset.range (n+1), polarRate n k *
        ∫ x in closedBall z R, g x * density J v (u + (k:ℝ) • q) x := by
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [mixedDensity,linear_polar hn (hu.posSemidef hJ v x hx) (hq.posSemidef hJ v x hx),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [density,matrix_ray J v ((hu x hx).1.of_le (by simp)) ((hq x hx).1.of_le (by simp))]
    ring
  · intro i _
    have hh := hg.continuousOn.mul ((hu.ray hq (Nat.cast_nonneg (α:=ℝ) i)).continuousOn v)
    exact (hh.integrableOn_compact (μ:=volume) (isCompact_closedBall z R)).const_mul _

/-- Joint convergence along unrelated decreasing regularizations of both
potentials. The interpolation weights are independent of the approximants. -/
theorem mixed_limit (hJ : ∀ X, J (J X) = -X) (hn : 0 < n) (v : Fin n → E)
    (hr : 0 < R) (hu : DecreasingPSH J z R u) (hq : DecreasingPSH J z R q)
    (bu : BallBound z R u) (bq : BallBound z R q)
    (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    ∃ L : ℝ, ∀ w b, DecreasesTo J z R u w → DecreasesTo J z R q b →
      Tendsto (fun j => ∫ x in closedBall z R, g x * mixedDensity J v (w j) (b j) x)
        atTop (𝓝 L) := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨c,hc⟩ := hq
  choose L hL using fun k : ℕ => weak_limit hJ v hr
    ⟨_,ha.ray hc (Nat.cast_nonneg (α:=ℝ) k)⟩ (bu.ray bq _) hg hs
  refine ⟨∑ k ∈ Finset.range (n+1), polarRate n k * L k,fun w b hw hb => ?_⟩
  simp_rw [fun j => polar_integral hJ hn v (hw.1 j) (hb.1 j) hg]
  exact tendsto_finsetSum _ fun k _ =>
    (hL k _ (hw.ray hb (Nat.cast_nonneg (α:=ℝ) k))).const_mul _

/-- The normalization is the full derivative, without division by n. -/
def MixedRep (J : E →L[ℝ] E) (v : Fin n → E) (z : E) (R : ℝ) (u q : E → ℝ)
    (μ : Measure (ball z R)) : Prop :=
  μ.Regular ∧ ∀ w b, DecreasesTo J z R u w → DecreasesTo J z R q b →
    ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      Tendsto (fun j => ∫ x in closedBall z R, g x * mixedDensity J v (w j) (b j) x)
        atTop (𝓝 (∫ x : ball z R, g x ∂μ))

theorem exists_unique_mixed (hJ : ∀ X, J (J X) = -X) (hn : 0 < n) (v : Fin n → E)
    (hr : 0 < R) (hu : DecreasingPSH J z R u) (hq : DecreasingPSH J z R q)
    (bu : BallBound z R u) (bq : BallBound z R q) :
    ∃! μ, MixedRep J v z R u q μ := by
  obtain ⟨w,hw⟩ := hu
  obtain ⟨b,hb⟩ := hq
  have hL := fun g hg hs => mixed_limit hJ hn v hr ⟨w,hw⟩ ⟨b,hb⟩ bu bq (g:=g) hg hs
  obtain ⟨μ,hμ,hm⟩ := represent_test_limits
    (d:=fun j => mixedDensity J v (w j) (b j))
    (fun j => lin_cont hJ v (fun x hx => (hw.1 j x hx).1) (fun x hx => (hb.1 j x hx).1))
    (fun j x hx => lin_nonneg ((hw.1 j).posSemidef hJ v x hx) ((hb.1 j).posSemidef hJ v x hx))
    (fun g hg hs => by obtain ⟨L,h⟩ := hL g hg hs; exact ⟨L,h w b hw hb⟩)
  refine ⟨μ,⟨hμ,fun a c ha hc g hg hs => ?_⟩,fun ν hν => ?_⟩
  · obtain ⟨L,h⟩ := hL g hg hs
    rw [← tendsto_nhds_unique (h w b hw hb) (hm g hg hs)]
    exact h a c ha hc
  · exact equal_on_tests hν.1 hμ fun g hg hs =>
      tendsto_nhds_unique (hν.2 _ _ hw hb g hg hs) (hm g hg hs)
end MAKH.BT
