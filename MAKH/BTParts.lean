module
public import MAKH.BTFlux

@[expose] public section
noncomputable section
open Set Metric MeasureTheory Filter Topology Matrix
open scoped ComplexConjugate ComplexOrder MatrixOrder ContDiff
namespace MAKH.BT
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {J : E →L[ℝ] E} {n : ℕ} {z : E} {R : ℝ} {w u ρ : E → ℝ}

theorem mixed_star (J : E →L[ℝ] E) (v : Fin n → E) (u ρ : E → ℝ) (x : E) :
    (mixed J v u ρ x)ᴴ = mixed J v ρ u x := by
  ext i j
  simp only [mixed,Matrix.conjTranspose_apply,of_apply,dg,bar]
  simp
  ring

theorem mixed_nonneg (J : E →L[ℝ] E) (v : Fin n → E) (u : E → ℝ) (x : E) :
    (mixed J v u u x).PosSemidef := by
  let a := fun i => dg J (v i) u x
  have he : mixed J v u u x = (1/2 : ℝ) • vecMulVec a (star a) := by
    ext i j
    simp [mixed,a,vecMulVec,dg,bar,Complex.real_smul]
    ring
  rw [he]
  exact (posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2)

theorem mixed_symm {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian)
    (J : E →L[ℝ] E) (v : Fin n → E) (u ρ : E → ℝ) (x : E) :
    (lin A (mixed J v u ρ x)).re = (lin A (mixed J v ρ u x)).re := by
  rw [← mixed_star J v u ρ,← lin_conj _ hA,Complex.conj_re]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

set_option maxHeartbeats 1100000 in
/-- Green's identity for the linearized complex Monge–Ampère density.
It suffices for the product flux to vanish on a collar of the sphere. -/
theorem parts (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hw : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ w y)
    (hρ : ∀ y ∈ closedBall z R, ContDiffAt ℝ 1 ρ y)
    (hu : ∀ y ∈ closedBall z R, ContDiffAt ℝ ∞ u y)
    (hb : (∀ᶠ y in 𝓝ˢ (sphere z R), ρ y = 0) ∨ (∀ᶠ y in 𝓝ˢ (sphere z R), u y = 0)) :
    let g := fun x => ρ x * (lin (matrix J v w x) (matrix J v u x)).re +
      (lin (matrix J v w x) (mixed J v ρ u x)).re
    IntegrableOn g (closedBall z R) ∧ (∫ x in closedBall z R, g x) = 0 := by
  intro g
  let F := field J v w ρ u
  have hz (i : Fin n) : ∀ᶠ y in 𝓝ˢ (sphere z R), F i y = 0 := by
    rcases hb with h|h
    · filter_upwards [h] with y hy
      exact Matrix.det_eq_zero_of_row_eq_zero i (by intro j; simp [hy])
    · apply mem_nhdsSet_iff_forall.mpr
      intro x hx
      have h' : ∀ᶠ y in 𝓝 x, u y = 0 := mem_nhdsSet_iff_forall.mp h x hx
      filter_upwards [h'.eventually_nhds] with y hy
      have hd : fderiv ℝ u y = 0 :=
        (show u =ᶠ[𝓝 y] fun _ => 0 from hy).fderiv_eq.trans (fderiv_const_apply _)
      exact Matrix.det_eq_zero_of_row_eq_zero i (by intro j; simp [bar,hd])
  let H := fun x => (∑ i, dir J (v i) (F i) x).re
  have he : H =ᵐ[volume.restrict (closedBall z R)] g :=
    (ae_restrict_mem measurableSet_closedBall).mono fun x hx =>
      field_div hJ v (hw x hx) (hρ x hx) (hu x hx)
  obtain ⟨hI,h0⟩ := zero_div J v F
    (fun i y hy => field_C1 hJ v (hw y hy) (hρ y hy) (hu y hy) i) hz
  exact ⟨hI.congr he,(integral_congr_ae he.symm).trans h0⟩
end MAKH.BT
