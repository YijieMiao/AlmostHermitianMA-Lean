module

public import MAKH.BTRadonTests

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

open scoped CompactlySupported

/-- The positive functional determined by interior weak limits is
represented by a regular Borel measure on the *open* ball. No finite
mass assumption near the outer boundary is needed. -/
theorem represent_test_limits {d : ℕ → E → ℝ}
    (hd : ∀ j, ContinuousOn (d j) (closedBall z R))
    (hp : ∀ j, ∀ x ∈ closedBall z R, 0 ≤ d j x)
    (ht : ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      ∃ a : ℝ, Tendsto (fun j => ∫ x in closedBall z R, g x*d j x) atTop (𝓝 a)) :
    ∃ μ : Measure (ball z R), μ.Regular ∧ ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      Tendsto (fun j => ∫ x in closedBall z R, g x*d j x) atTop
        (𝓝 (∫ x : ball z R, g x ∂μ)) := by
  let s := ball z R
  have hs : IsOpen s := isOpen_ball
  let : LocallyCompactSpace s := hs.locallyCompactSpace
  choose T hc hsub he using fun φ : C_c(↥s, ℝ) => extend_test hs φ
  have hz (φ : C_c(↥s, ℝ)) (x : E) (hx : x ∉ s) : T φ x = 0 :=
    Classical.byContradiction fun h => hx (hsub φ (subset_tsupport (T φ) h))
  choose L hL using fun φ => ht (T φ) (hc φ) (hsub φ)
  let K := closedBall z R
  have hi (φ : C_c(↥s, ℝ)) (j : ℕ) : IntegrableOn (fun x => T φ x * d j x) K volume :=
    ((hc φ).continuousOn.mul (hd j)).integrableOn_compact (isCompact_closedBall z R)
  have hLadd (φ ψ : C_c(↥s, ℝ)) : L (φ+ψ) = L φ + L ψ := by
    apply tendsto_nhds_unique (hL _)
    have heq (x : E) : T (φ+ψ) x = T φ x + T ψ x := by
      by_cases hx : x ∈ s
      · let y : s := ⟨x,hx⟩
        exact (he _ y).trans (congrArg₂ (·+·) (he φ y).symm (he ψ y).symm)
      · rw [hz _ x hx,hz _ x hx,hz _ x hx,add_zero]
    refine ((hL φ).add (hL ψ)).congr' (Eventually.of_forall fun j => ?_)
    simp only [heq,add_mul]
    exact (integral_add (hi φ j) (hi ψ j)).symm
  have hLsmul (c : ℝ) (φ : C_c(↥s, ℝ)) : L (c • φ) = c * L φ := by
    apply tendsto_nhds_unique (hL _)
    have heq (x : E) : T (c • φ) x = c * T φ x := by
      by_cases hx : x ∈ s
      · let y : s := ⟨x,hx⟩
        exact (he _ y).trans (congrArg (c * ·) (he φ y).symm)
      · rw [hz _ x hx,hz _ x hx,mul_zero]
    refine ((hL φ).const_mul c).congr' (Eventually.of_forall fun j => ?_)
    simp only [heq,mul_assoc,integral_const_mul]
  let A : C_c(↥s, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L, map_add' := hLadd, map_smul' := fun c φ => hLsmul c φ }
  have hpos (φ) (h : 0 ≤ φ) : 0 ≤ A φ := by
    apply ge_of_tendsto (hL φ)
    refine Eventually.of_forall fun j => setIntegral_nonneg measurableSet_closedBall fun x hx =>
      mul_nonneg ?_ (hp j x hx)
    by_cases hx' : x ∈ s
    · exact (he φ ⟨x,hx'⟩).symm ▸ (show 0 ≤ φ ⟨x,hx'⟩ from h _)
    · exact (hz φ x hx').ge
  let Λ := PositiveLinearMap.mk₀ A hpos
  refine ⟨RealRMK.rieszMeasure Λ, inferInstance, fun g hg hgs => ?_⟩
  obtain ⟨φ,hφ⟩ := restrict_test hg hgs
  have hT : T φ = g := by
    funext x
    by_cases hx : x ∈ s
    · exact (he φ ⟨x,hx⟩).trans (hφ ⟨x,hx⟩)
    · exact (hz φ x hx).trans (Classical.byContradiction fun h =>
        hx (hgs (subset_tsupport g (Ne.symm h))))
  have hev : (∫ x : ball z R, g x ∂RealRMK.rieszMeasure Λ) = L φ := by
    calc
      _ = ∫ x : s, φ x ∂RealRMK.rieszMeasure Λ :=
        integral_congr_ae (Eventually.of_forall fun x => (hφ x).symm)
      _ = _ := RealRMK.integral_rieszMeasure Λ φ
  rw [hev]
  simpa only [hT] using hL φ

/-- Uniqueness on the ambient family of interior test functions. -/
theorem equal_on_tests {μ ν : Measure (ball z R)} (hm : μ.Regular) (hn : ν.Regular)
    (h : ∀ g : E → ℝ, Continuous g → tsupport g ⊆ ball z R →
      (∫ x : ball z R, g x ∂μ) = ∫ x : ball z R, g x ∂ν) : μ = ν := by
  let : LocallyCompactSpace (ball z R) := isOpen_ball.locallyCompactSpace
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  obtain ⟨g,hg,hs,he⟩ := extend_test isOpen_ball φ
  exact (integral_congr_ae (Eventually.of_forall fun x => (he x).symm)).trans
    ((h g hg hs).trans (integral_congr_ae (Eventually.of_forall he)))

end MAKH.BT
