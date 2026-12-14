module

public import MAKH.BTGreen

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Metric Matrix
open scoped ComplexOrder MatrixOrder ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E}
    {z : E} {R : ℝ} {u q : E → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem affine_pos (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hu : SmoothPSH J u (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let w := fun x => q x + t * (u x - q x)
    (∀ x ∈ closedBall z R, ContDiffAt ℝ ∞ w x) ∧
    (∀ x ∈ closedBall z R, (matrix J v w x).PosSemidef) := by
  constructor
  · intro x hx
    exact (hq x hx).1.add (((hu x hx).1.sub (hq x hx).1).const_smul t)
  intro x hx
  have he := matrix_path J v ((hu x hx).1.of_le (by simp)) ((hq x hx).1.of_le (by simp)) t
  rw [he,smul_sub,show matrix J v q x + (t • matrix J v u x - t • matrix J v q x) =
    (1-t) • matrix J v q x + t • matrix J v u x by rw [sub_smul,one_smul]; abel]
  exact ((hq.posSemidef hJ v x hx).smul (sub_nonneg.mpr ht.2)).add
    ((hu.posSemidef hJ v x hx).smul ht.1)

theorem lin_mono (hJ : ∀ X, J (J X) = -X) (v : Fin n → E) (_hR : 0 < R)
    {a b : E → ℝ} (ha : SmoothPSH J a (closedBall z R)) (hb : SmoothPSH J b (closedBall z R))
    (hq : SmoothPSH J q (closedBall z R)) (hle : ∀ x ∈ closedBall z R, b x ≤ a x)
    (he : ∀ᶠ x in 𝓝ˢ (sphere z R), a x = b x) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let w := fun x => b x + t * (a x - b x)
    let f := fun x => (lin (matrix J v w x) (matrix J v a x - matrix J v b x)).re
    0 ≤ ∫ x in closedBall z R, q x * f x := by
  intro w f
  obtain ⟨hw,hA⟩ := affine_pos hJ v ha hb t ht
  let d := fun x => a x - b x
  have hd (y) (hy : y ∈ closedBall z R) : ContDiffAt ℝ ∞ d y :=
    ((ha y hy).1.sub (hb y hy).1)
  have hg := green hJ v hw (fun x hx => (hA x hx).isHermitian) (fun x hx => (hq x hx).1)
    hd (he.mono fun _ h => sub_eq_zero.mpr h)
  have hnn : 0 ≤ ∫ x in closedBall z R,
      d x * (lin (matrix J v w x) (matrix J v q x)).re :=
    setIntegral_nonneg measurableSet_closedBall fun x hx =>
      mul_nonneg (sub_nonneg.mpr (hle x hx)) (lin_nonneg (hA x hx) (hq.posSemidef hJ v x hx))
  refine hnn.trans_eq (hg.symm.trans ?_)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  unfold d f
  rw [matrix_sub J v ((ha x hx).1.of_le (by simp)) ((hb x hx).1.of_le (by simp))]

theorem lin_mass_energy (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) (hu : SmoothPSH J u (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (hle : ∀ x ∈ closedBall z R, q x ≤ u x)
    (he : ∀ᶠ x in 𝓝ˢ (sphere z R), u x = q x)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let w := fun x => q x + t * (u x - q x)
    let f := fun x => (lin (matrix J v w x) (matrix J v u x - matrix J v q x)).re
    (∫ x in closedBall z R, f x) = 0 ∧ 0 ≤ ∫ x in closedBall z R, u x * f x := by
  intro w f
  refine ⟨?_,lin_mono hJ v hR hu hq hu hle he t ht⟩
  have hd (y) (hy : y ∈ closedBall z R) : ContDiffAt ℝ ∞ (fun x => u x - q x) y :=
    ((hu y hy).1.sub (hq y hy).1)
  refine Eq.trans ?_ (green_mass hJ v (affine_pos hJ v hu hq t ht).1 hd
    (he.mono fun _ h => sub_eq_zero.mpr h))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  unfold f
  rw [matrix_sub J v ((hu x hx).1.of_le (by simp)) ((hq x hx).1.of_le (by simp))]

theorem lin_comparison (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (_hR : 0 < R) (hu : SmoothPSH J u (closedBall z R)) (hq : SmoothPSH J q (closedBall z R))
    (hlt : ∀ x ∈ sphere z R, u x < q x) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    let w := fun x => q x + t * (u x - q x)
    let f := fun x => (lin (matrix J v w x) (matrix J v u x - matrix J v q x)).re
    (∫ x in closedBall z R, (max (u x - q x) 0)^2 * f x) ≤ 0 := by
  intro w f
  obtain ⟨hw,hA⟩ := affine_pos hJ v hu hq t ht
  let d := fun x => u x - q x
  have hd (y) (hy : y ∈ closedBall z R) : ContDiffAt ℝ ∞ d y :=
    ((hu y hy).1.sub (hq y hy).1)
  have hb : ∀ᶠ y in 𝓝ˢ (sphere z R), posSq (d y) = 0 := by
    apply mem_nhdsSet_iff_forall.mpr
    intro x hx
    have hn : d x < 0 := sub_neg.mpr (hlt x hx)
    filter_upwards [(hd x (sphere_subset_closedBall hx)).continuousAt.eventually
      (gt_mem_nhds hn)] with y hy
    simp [posSq,max_eq_right hy.le]
  refine le_trans (le_of_eq ?_) (green_comparison hJ v hw hA hd hb)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
  unfold d f posSq
  rw [matrix_sub J v ((hu x hx).1.of_le (by simp)) ((hq x hx).1.of_le (by simp))]

end MAKH.BT
