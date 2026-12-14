module

public import MAKH.BTWeak
public import MAKH.BTFrameChange


@[expose] public section
noncomputable section
open Filter Topology Set Metric
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory
variable {n : ℕ} {J : E →L[ℝ] E} {z : E} {R : ℝ}
    {u f : E → ℝ} {w : ℕ → E → ℝ} {v : Fin n → E}

/-- A smooth decreasing approximation, without a bound and without any
condition on the Monge–Ampère measures. -/
def DecreasesTo (J : E →L[ℝ] E) (z : E) (R : ℝ) (u : E → ℝ) (w : ℕ → E → ℝ) : Prop :=
  (∀ k, SmoothPSH J (w k) (closedBall z R)) ∧
  (∀ x ∈ closedBall z R, Antitone (fun k => w k x)) ∧
  ∀ x ∈ closedBall z R, Tendsto (fun k => w k x) atTop (𝓝 (u x))

/-- Local psh condition expressed by monotone approximation on a ball. -/
def DecreasingPSH (J : E →L[ℝ] E) (z : E) (R : ℝ) (u : E → ℝ) : Prop :=
  ∃ w, DecreasesTo J z R u w

variable [FiniteDimensional ℝ E]

/-- The top approximant is bounded by compactness. The limit bounds
every approximant from below, so the sequence needs no extra bound. -/
theorem DecreasesTo.uniform_bound (h : DecreasesTo J z R u w)
    (hb : ∃ B : ℝ, ∀ y ∈ closedBall z R, |u y| ≤ B) :
    ∃ C : ℝ, ∀ k, ∀ y ∈ closedBall z R, |w k y| ≤ C := by
  obtain ⟨B,hB⟩ := hb
  have hc : ContinuousOn (w 0) (closedBall z R) :=
    fun x hx => (h.1 0 x hx).1.continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := (isCompact_closedBall z R).exists_bound_of_continuousOn hc
  refine ⟨max B D,fun k y hy => abs_le.mpr ⟨?_,?_⟩⟩
  · have hu : u y ≤ w k y :=
      le_of_tendsto (h.2.2 y hy) ((eventually_ge_atTop k).mono fun _ hi => h.2.1 y hy hi)
    exact (neg_le_neg (le_max_left B D)).trans ((abs_le.mp (hB y hy)).1.trans hu)
  · exact (h.2.1 y hy (Nat.zero_le k)).trans
      ((le_abs_self _).trans ((show |w 0 y| ≤ D by simpa using hD y hy).trans (le_max_right B D)))

variable [MeasurableSpace E] [BorelSpace E]

/-- The weak equation is tested on *every* decreasing approximation.
The existence of such an approximation is separated into DecreasingPSH. -/
def WeakEquation (J : E →L[ℝ] E) (v : Fin n → E) (z : E) (R : ℝ) (u f : E → ℝ) : Prop :=
  ∀ w, DecreasesTo J z R u w →
    ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      Tendsto (fun k => ∫ x in closedBall z R, g x * density J v (w k) x) atTop
        (𝓝 (∫ x in closedBall z R, g x * f x))

theorem WeakEquation.approx (h : WeakEquation J v z R u f)
    (hp : DecreasingPSH J z R u)
    (hb : ∃ B : ℝ, ∀ y ∈ closedBall z R, |u y| ≤ B) :
    Approx J v z R u f := by
  obtain ⟨w,hw⟩ := hp
  obtain ⟨C,hC⟩ := hw.uniform_bound hb
  exact ⟨w,C,hw.1,hw.2.1,hC,hw.2.2,h w hw⟩

/-- Change the frame in both the equation and the prescribed background
density. The change is allowed to be singular. -/
theorem WeakEquation.change_frame {ψ a : E → ℝ}
    (h : WeakEquation J v z R u (fun y => a y * density J v ψ y))
    (hJ : ∀ X, J (J X) = -X) (hv : SpansComplex J v) (b : Fin n → E) :
    WeakEquation J b z R u (fun y => a y * density J b ψ y) := by
  obtain ⟨c,_,hc⟩ := hv.density_factor hJ b
  intro w hw g hg hs
  have he (s : E → ℝ) (φ : E → ℝ) :
      (∫ x in closedBall z R, s x * density J b φ x) =
        c * (∫ x in closedBall z R, s x * density J v φ x) := by
    rw [← integral_const_mul]
    simp_rw [hc,mul_left_comm c]
  simp_rw [he,← mul_assoc (g _) (a _),he]
  simpa only [mul_assoc] using (h w hw g hg hs).const_mul c

end MAKH.BT
