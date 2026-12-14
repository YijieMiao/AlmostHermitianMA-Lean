module

public import MAKH.BTPathIntegral
public import MAKH.BTSigns

@[expose] public section
open scoped ContDiff
namespace MAKH.BT
noncomputable section
open Metric Filter Topology Set MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {z : E} {R : ℝ} {u q : E → ℝ}

theorem mass_energy (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) (hu : SmoothPSH J u (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (hle : ∀ x ∈ closedBall z R, q x ≤ u x)
    (he : ∀ᶠ x in 𝓝ˢ (sphere z R), u x = q x) :
    (∫ x in closedBall z R, density J v u x) = (∫ x in closedBall z R, density J v q x) ∧
    (∫ x in closedBall z R, (u x - q x) * density J v q x) ≤
      (∫ x in closedBall z R, u x * density J v u x) -
      (∫ x in closedBall z R, q x * density J v q x) := by
  exact mass_energy_of_lin J v (isCompact_closedBall z R)
    (fun x hx => (hu x hx).1.of_le (by simp)) (fun x hx => (hq x hx).1.of_le (by simp))
    (lin_mass_energy hJ v hR hu hq hle he)

theorem smooth_comparison (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) (hu : SmoothPSH J u (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (hlt : ∀ x ∈ sphere z R, u x < q x) :
    (∫ x in closedBall z R, (max (u x - q x) 0)^2 * density J v u x) ≤
      (∫ x in closedBall z R, (max (u x - q x) 0)^2 * density J v q x) := by
  have huc : ContinuousOn u (closedBall z R) :=
    fun x hx => (hu x hx).1.continuousAt.continuousWithinAt
  have hqc : ContinuousOn q (closedBall z R) :=
    fun x hx => (hq x hx).1.continuousAt.continuousWithinAt
  have hρ : ContinuousOn (fun x => (max (u x - q x) 0)^2) (closedBall z R) :=
    ((huc.sub hqc).sup (continuousOn_const (c:=(0:ℝ)))).pow 2
  exact weighted_anti J v (isCompact_closedBall z R)
    (fun x hx => (hu x hx).1.of_le (by simp)) (fun x hx => (hq x hx).1.of_le (by simp))
    hρ (lin_comparison hJ v hR hu hq hlt)

/-- Monotonicity against an independent smooth plurisubharmonic test
function. This form can compare the masses of distinct approximations. -/
theorem mass_mono (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) {a b : E → ℝ}
    (ha : SmoothPSH J a (closedBall z R)) (hb : SmoothPSH J b (closedBall z R))
    (hq : SmoothPSH J q (closedBall z R))
    (hle : ∀ x ∈ closedBall z R, b x ≤ a x)
    (he : ∀ᶠ x in 𝓝ˢ (sphere z R), a x = b x) :
    (∫ x in closedBall z R, q x * density J v b x) ≤
      (∫ x in closedBall z R, q x * density J v a x) := by
  have hqc : ContinuousOn q (closedBall z R) :=
    fun x hx => (hq x hx).1.continuousAt.continuousWithinAt
  exact weighted_mono J v (isCompact_closedBall z R)
    (fun x hx => (ha x hx).1.of_le (by simp)) (fun x hx => (hb x hx).1.of_le (by simp))
    hqc (lin_mono hJ v hR ha hb hq hle he)

end
end MAKH.BT
