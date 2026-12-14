module

public import MAKH.BTMeasure
public import Mathlib.MeasureTheory.Function.Jacobian

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

/-- The image test is pushed through a diffeomorphism and divided by
the absolute *real* determinant of its derivative. Its support stays
strictly inside the original chart ball. -/
theorem push_test {p : E} (T : OpenPartialHomeomorph E E)
    (hK : closedBall p r ⊆ T.source)
    (hM : MapsTo T (closedBall p r) (ball z R))
    (hT : ∀ x ∈ closedBall p r, ContDiffAt ℝ ∞ T x)
    (hi : ∀ x ∈ closedBall p r, Function.Injective (fderiv ℝ T x))
    {c : E → ℝ} (hc : ContinuousOn c (closedBall p r))
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball p r) :
    ∃ G : E → ℝ, Continuous G ∧ tsupport G ⊆ ball z R ∧ tsupport G ⊆ T '' closedBall p r ∧
      (∀ x ∈ closedBall p r, G (T x) = g x * c x / |(fderiv ℝ T x).det|) ∧
      ∀ d : E → ℝ, (∫ y in closedBall z R, G y * d y) =
        ∫ x in closedBall p r, g x * (c x * d (T x)) := by
  classical
  let K := closedBall p r
  let U := T '' ball p r
  let D (x : E) := |(fderiv ℝ T x).det|
  have hD (x : E) (hx : x ∈ K) : D x ≠ 0 := by
    apply abs_ne_zero.mpr
    exact (LinearMap.isUnit_det (fderiv ℝ T x).toLinearMap
      ((LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot.mpr (hi x hx)))).ne_zero
  have hDc : ContinuousOn D K := fun x hx =>
    (ContinuousLinearMap.continuous_det.continuousAt.comp
      ((hT x hx).continuousAt_fderiv (by simp))).abs.continuousWithinAt
  let a (x : E) := g x * c x / D x
  have ha : ContinuousOn a K := (hg.continuousOn.mul hc).div hDc hD
  let G : E → ℝ := fun y => if y ∈ U then a (T.symm y) else 0
  have hu : IsOpen U := T.isOpen_image_of_subset_source isOpen_ball
    (ball_subset_closedBall.trans hK)
  have hgc : ContinuousOn G U := by
    have ht : U ⊆ T.target := by
      rintro _ ⟨x,hx,rfl⟩
      exact T.map_source (hK (ball_subset_closedBall hx))
    have hm : MapsTo T.symm U K := by
      rintro _ ⟨x,hx,rfl⟩
      rw [T.left_inv (hK (ball_subset_closedBall hx))]
      exact ball_subset_closedBall hx
    exact (ha.comp (T.continuousOn_symm.mono ht) hm).congr
      fun y hy => by simp only [G,ite_eq_left hy,Function.comp_apply]
  have hge (x : E) (hx : x ∈ K) : G (T x) = a x := by
    by_cases h : T x ∈ U
    · simp only [G,ite_eq_left h,T.left_inv (hK hx)]
    · have hz : g x = 0 :=
        Classical.byContradiction fun hn => h ⟨x,hs (subset_tsupport g hn),rfl⟩
      simp [G,h,a,hz]
  let L := T '' tsupport g
  have hL : IsCompact L := ((isCompact_closedBall p r).of_isClosed_subset
    (isClosed_tsupport g) (hs.trans ball_subset_closedBall)).image_of_continuousOn
      (T.continuousOn.mono ((hs.trans ball_subset_closedBall).trans hK))
  have hlu : L ⊆ U := image_mono hs
  have hgl : tsupport G ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro y hy
    change G y ≠ 0 at hy
    by_cases h : y ∈ U
    · obtain ⟨x,hx,rfl⟩ := h
      rw [hge x (ball_subset_closedBall hx)] at hy
      exact ⟨x,subset_tsupport g (fun hz => hy (by simp [a,hz])),rfl⟩
    · simp [G,h] at hy
  have hgi : tsupport G ⊆ T '' K := hgl.trans (image_mono (hs.trans ball_subset_closedBall))
  have hgz : tsupport G ⊆ ball z R := hgi.trans (image_subset_iff.mpr hM)
  refine ⟨G,continuous_iff_continuousAt.mpr fun x => ?_,hgz,hgi,hge,fun d => ?_⟩
  · by_cases h : x ∈ U
    · exact hgc.continuousAt (hu.mem_nhds h)
    · apply (continuousAt_const (y := (0 : ℝ))).congr
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds (show x ∈ Lᶜ from fun hx => h (hlu hx))]
        with y hy
      exact Classical.byContradiction fun hn => hy (hgl (subset_tsupport G (Ne.symm hn)))
  · have he (s : Set E) (h : tsupport G ⊆ s) :
        (∫ y in s, G y * d y) = ∫ y, G y * d y :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy =>
        mul_eq_zero_of_left (Classical.byContradiction fun hn => hy (h (subset_tsupport G hn))) _
    rw [he _ (hgz.trans ball_subset_closedBall),← he _ hgi,
      integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_closedBall
        (fun x hx => ((hT x hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
        (T.injOn.mono hK)]
    apply setIntegral_congr_fun measurableSet_closedBall
    intro x hx
    change D x * (G (T x)*d (T x)) = g x*(c x*d (T x))
    rw [hge x hx]
    unfold a
    field_simp [hD x hx]

end MAKH.BT
