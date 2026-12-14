module

public import MAKH.BTParts
public import MAKH.BTPositive
public import MAKH.BTDensityPSH

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Matrix
open scoped ComplexOrder MatrixOrder ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E}
    {z : E} {R : ℝ} {w u ρ : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem lin_cont (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hw : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ w y)
    (hu : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ u y) :
    ContinuousOn (fun x => (lin (matrix J v w x) (matrix J v u x)).re) (closedBall z R) := by
  intro x hx
  refine (Complex.continuous_re.continuousAt.comp
    (show ContinuousAt (fun y => lin (matrix J v w y) (matrix J v u y)) x from ?_)).continuousWithinAt
  apply ContDiffAt.continuousAt (𝕜:=ℝ) (n:=1)
  unfold lin
  apply ContDiffAt.sum
  intro i _
  apply contDiffAt_det (u:=fun y => (matrix J v w y).updateRow i (matrix J v u y i))
  intro k j
  by_cases h : k = i
  · subst k
    simp only [updateRow_self]
    exact matrix_entry_C1 hJ v (hu x hx) i j
  simp only [updateRow_ne h]
  exact matrix_entry_C1 hJ v (hw x hx) k j

theorem green_mass (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hw : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ w y)
    (hu : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ u y)
    (hb : ∀ᶠ y in 𝓝ˢ (sphere z R), u y = 0) :
    (∫ x in closedBall z R, (lin (matrix J v w x) (matrix J v u x)).re) = 0 := by
  have h := (parts hJ v hw (ρ:=fun _ => 1) (fun _ _ => contDiffAt_const) hu (Or.inr hb)).2
  have he (x : E) : mixed J v (fun _ => 1) u x = 0 := by
    ext
    simp [mixed,dg]
  have he' (A : Matrix (Fin n) (Fin n) ℂ) : lin A 0 = 0 := by
    simpa using lin_smul A 0 0
  simpa only [he,he',Complex.zero_re,add_zero,one_mul] using h

theorem green (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hw : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ w y)
    (hA : ∀ x ∈ closedBall z R, (matrix J v w x).IsHermitian)
    (hρ : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ ρ y)
    (hu : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ u y)
    (hb : ∀ᶠ y in 𝓝ˢ (sphere z R), u y = 0) :
    (∫ x in closedBall z R, ρ x * (lin (matrix J v w x) (matrix J v u x)).re) =
    (∫ x in closedBall z R, u x * (lin (matrix J v w x) (matrix J v ρ x)).re) := by
  obtain ⟨hi,he⟩ := parts hJ v hw (fun y h => (hρ y h).of_le (by simp)) hu (Or.inr hb)
  obtain ⟨hi',he'⟩ := parts hJ v hw (fun y h => (hu y h).of_le (by simp)) hρ (Or.inl hb)
  have h₁ := ((show ContinuousOn ρ (closedBall z R) from fun x h =>
    (hρ x h).continuousAt.continuousWithinAt).mul
      (lin_cont hJ v hw hu)).integrableOn_compact (μ:=volume) (isCompact_closedBall _ _)
  have h₂ := ((show ContinuousOn u (closedBall z R) from fun x h =>
    (hu x h).continuousAt.continuousWithinAt).mul
      (lin_cont hJ v hw hρ)).integrableOn_compact (μ:=volume) (isCompact_closedBall _ _)
  apply sub_eq_zero.mp
  refine (integral_sub h₁ h₂).symm.trans (Eq.trans ?_ ((integral_sub hi hi').trans ?_))
  swap
  · rw [he,he',sub_zero]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  simp only [Pi.mul_apply]
  rw [mixed_symm (hA x hx) J v u ρ,add_sub_add_right_eq_sub]

theorem green_comparison (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hw : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ w y)
    (hA : ∀ x ∈ closedBall z R, (matrix J v w x).PosSemidef)
    (hu : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ u y)
    (hb : ∀ᶠ y in 𝓝ˢ (sphere z R), posSq (u y) = 0) :
    (∫ x in closedBall z R, posSq (u x) * (lin (matrix J v w x) (matrix J v u x)).re) ≤ 0 := by
  have hc (x) (hx : x ∈ closedBall z R) : ContDiffAt ℝ 1 (posSq ∘ u) x :=
    posSq_C1.contDiffAt.comp x ((hu x hx).of_le (by simp))
  obtain ⟨hi,he⟩ := parts hJ v hw hc hu (Or.inl hb)
  have h₁ := ((show ContinuousOn (posSq ∘ u) (closedBall z R) from fun x h =>
    (hc x h).continuousAt.continuousWithinAt).mul
      (lin_cont hJ v hw hu)).integrableOn_compact (μ:=volume) (isCompact_closedBall _ _)
  apply le_trans _ he.le
  refine integral_mono_ae h₁ hi ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  apply le_add_of_nonneg_right
  apply lin_nonneg (hA x hx)
  rw [mixed_posSq J v ((hu x hx).differentiableAt (by simp))]
  exact (mixed_nonneg J v u x).smul (by positivity : 0 ≤ 2*max (u x) 0)
end MAKH.BT
