module

public import MAKH.PairedChoice

@[expose] public section

/-!
# Paired cancellation with the transport correction

MA §3.2. The constant in the error is independent of the first derivative
of the weight. Its dependence on ξ occurs only through d_X, linearly.
-/

noncomputable section

open Set MeasureTheory
open scoped RealInnerProductSpace

namespace MAKH.Paired

open Profile

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  {h H Z : ℝ → V} {B r p q c b k x D : ℝ}
  {J : V →L[ℝ] V} {d : V →L[ℝ] V →L[ℝ] V}

/-- Perturbation of the cost by an independent correction Z. -/
theorem correction_le (hh : ContinuousOn h segment)
    (hH : ContinuousOn H segment) (hZ : ContinuousOn Z segment)
    (hB : 0 ≤ B) (hr : 0 < r) (hs : cost intervalLaw id B h = r^2)
    (hp : |p| ≤ 2) (hc : |q+p^2-2*p| ≤ c) (hx : |x| ≤ b)
    (hP : cost intervalLaw id B H ≤ (b*r)^2)
    (hk : 0 ≤ k) (hR : cost intervalLaw id B Z ≤ (k*r)^2) :
    |weightForm B r p q x h (shift H Z 1) - weightForm B r p q x h H| ≤
      2*(4+c)*b*k + (2+c)*k^2 := by
  have hb := (abs_nonneg _).trans hx
  have hc' := (abs_nonneg _).trans hc
  have ha := speed_bound hh hH hB hr hs hb hP
  have he := speed_bound hh hZ hB hr hs hk hR
  have hv : |pair B H Z| / r^2 ≤ b*k := by
    rw [div_le_iff₀ (by positivity)]
    exact (pair_bound hH hZ hB (by positivity) (by positivity) hP hR).trans
      (le_of_eq (by ring))
  have hm : |mixedForm B r p q x h H Z| ≤ (4+c)*b*k := by
    unfold mixedForm
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
    simp only [abs_mul,abs_div,abs_of_pos (by positivity : 0 < r^2)]
    rw [mul_div_assoc]
    calc
      _ ≤ 2*b*k + 2*(b*k) + c*b*k := by gcongr
      _ = _ := by ring
  have hu : |cost intervalLaw id B Z|/r^2 ≤ k^2 := by
    rw [abs_of_nonneg (cost_upper hZ hB).1,div_le_iff₀ (by positivity),← mul_pow]
    exact hR
  have ht : |p*cost intervalLaw id B Z/r^2 + (q+p^2-2*p)*speed B r h Z^2| ≤ (2+c)*k^2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_mul,abs_of_pos (by positivity : 0 < r^2),mul_div_assoc,abs_mul,abs_pow,
      add_mul]
    gcongr
  rw [weight_shift hh hH hZ,mul_one,one_pow,one_mul]
  rw [show ∀ a b c : ℝ, a+b+c-a = b+c from fun _ _ _ => by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ht)
  rw [abs_mul,abs_of_pos zero_lt_two,mul_assoc 2 (4+c),mul_assoc 2]
  exact mul_le_mul_of_nonneg_left hm zero_le_two

/-- The error constant associated with the tensor d = ∇J and |h| ≤ Dr. -/
def correctionSize (B D : ℝ) (d : V →L[ℝ] V →L[ℝ] V) :=
  √(1+B)*(‖d‖/2*D)

theorem chosen_correction (hh : ContinuousOn h segment) (hB : 0 ≤ B)
    (hr : 0 < r) (hs : cost intervalLaw id B h = r^2)
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hc : |q+p^2-2*p| ≤ c)
    (hD : 0 ≤ D) (hb : ∀ z ∈ segment, ‖h z‖ ≤ D*r)
    (ho : ∀ X, ‖J X‖ = ‖X‖) (hsk : ∀ X, ⟪X,J X⟫ = 0)
    (ξ : V →L[ℝ] ℝ) (X : V) (hX : ‖X‖ = 1) :
    let k := correctionSize B D d
    |weightForm B r p q (ξ X) h (chosen J d ξ p h X) -
      weightForm B r p q (ξ X) h (fun z => Transport.V J ξ p (h z) X)| ≤
      2*(4+c)*(|ξ X|+|ξ (J X)|)*k + (2+c)*k^2 := by
  let H := fun z => Transport.V J ξ p (h z) X
  let R := fun z => Transport.R J d (h z) X
  have hH : ContinuousOn H segment :=
    ((Transport.V J ξ p).flip X).continuous.comp_continuousOn hh
  have hR : ContinuousOn R segment := ((Transport.R J d).flip X).continuous.comp_continuousOn hh
  have he : chosen J d ξ p h X = shift H R 1 := by
    ext z
    simp only [chosen,shift,H,R,one_smul,Transport.H,add_apply]
  rw [he]
  have hp₀ := zero_lt_one.trans_le hp
  refine correction_le hh hH hR hB hr hs (by rwa [abs_of_pos hp₀]) hc
    (le_add_of_nonneg_right (abs_nonneg _)) ?_ (by unfold correctionSize;positivity) ?_
  · unfold H
    rw [(scale_variation hh ho hsk ξ p B X).2,hs,mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    refine (div_le_self (by positivity : 0 ≤ ξ X^2 + ξ (J X)^2)
      (one_le_pow₀ hp)).trans ?_
    rw [add_sq,sq_abs,sq_abs]
    exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _
  · unfold correctionSize
    rw [mul_assoc]
    refine cost_of_sup hR hB ?_
    intro z hz
    unfold R
    rw [Transport.R_apply]
    refine ((Transport.generator J (d (h z))).le_opNorm X).trans ?_
    rw [hX,mul_one]
    refine (Transport.generator_norm ho).trans ?_
    refine (div_le_div_of_nonneg_right ((d.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg d))) zero_le_two).trans ?_
    exact le_of_eq (by ring)


/-- MA §3.2, weight contribution with both corrections retained.
The term with coefficient q/p² is nonpositive and the remaining
error grows at most linearly with |ξ X|+|ξ(J X)|. -/
theorem chosen_cancel (hh : ContinuousOn h segment) (hB : 0 ≤ B)
    (hr : 0 < r) (hs : cost intervalLaw id B h = r^2)
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hq : q ≤ 0) (hc : |q+p^2-2*p| ≤ c)
    (hD : 0 ≤ D) (hb : ∀ z ∈ segment, ‖h z‖ ≤ D*r)
    (ho : ∀ X, ‖J X‖ = ‖X‖) (hsk : ∀ X, ⟪X,J X⟫ = 0) (hj : ∀ X, J (J X) = -X)
    (ξ : V →L[ℝ] ℝ) (X : V) (hX : ‖X‖ = 1) :
    let k := correctionSize B D d
    weightForm B r p q (ξ X) h (chosen J d ξ p h X) +
      weightForm B r p q (ξ (J X)) h (chosen J d ξ p h (J X)) ≤
      4*(4+c)*(|ξ X|+|ξ (J X)|)*k + 2*(2+c)*k^2 := by
  have h1 := (abs_le.mp (chosen_correction (d := d) hh hB hr hs hp hp' hc hD hb
    ho hsk ξ X hX)).2
  have h2 := (abs_le.mp (chosen_correction (d := d) hh hB hr hs hp hp' hc hD hb
    ho hsk ξ (J X) (by rwa [ho]))).2
  rw [hj,map_neg,abs_neg] at h2
  have hm := (scale_cancel hh hr hs (zero_lt_one.trans_le hp) ho hsk hj ξ X q).trans_le
    (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hq (sq_nonneg _))
      (by positivity))
  dsimp only
  linarith only [h1,h2,hm]

end MAKH.Paired
