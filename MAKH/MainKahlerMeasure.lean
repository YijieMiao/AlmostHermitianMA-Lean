module

public import MAKH.MainKahler
public import MAKH.BTMeasure
public import MAKH.BTApproxLimit

@[expose] public section
noncomputable section

open MeasureTheory MAKH.AH MAKH.Riemannian MAKH.Intrinsic MAKH.Strong Bundle Metric Filter Topology Set
open scoped Manifold ContDiff
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1700000

/-- Local potential description of the background alone, independent
of both the prescribed density and the unknown function. -/
def PotentialAtlas (J : EndField E M) (ωg : TwoField E M) : Prop :=
  ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ (extChartAt I₀ p).target ∧
    ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z r, inFrame J p y = j) ∧
    ∃ ψ : E → ℝ, ∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
      ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y

omit [FiniteDimensional ℝ E] in
theorem adapted_spans (T : E ≃L[ℝ] E) (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (j : E →L[ℝ] E) (he : ∀ i, e (.inr i) = frameJ T j (e (.inl i))) :
    BT.SpansComplex j (fun i => T (e (.inl i))) := by
  intro X
  refine ⟨fun i ↦ ⟨inner ℝ (e (.inl i)) (T.symm X),inner ℝ (e (.inr i)) (T.symm X)⟩,?_⟩
  have h := congrArg T (e.sum_repr' (T.symm X))
  rw [Fintype.sum_sum_type, map_add, T.apply_symm_apply] at h
  simp only [map_sum, map_smul, he, frameJ_apply] at h
  simp only [BT.realize,he]
  exact h

variable [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}

/-- A bounded solution formulated directly as an equality of regular
Borel measures on open balls in the holomorphic atlas. -/
def BoundedBT (n : ℕ) (J : EndField E M) (ωg : TwoField E M) (u F : M → ℝ) : Prop :=
  UpperSemicontinuous u ∧
  ∀ (p : M) (z : E), z ∈ (extChartAt I₀ p).target →
    ∃ r : ℝ, 0 < r ∧ closedBall z r ⊆ (extChartAt I₀ p).target ∧
    ∃ j : E →L[ℝ] E, (∀ y ∈ closedBall z r, inFrame J p y = j) ∧
    ∃ ψ : E → ℝ, (∀ y ∈ closedBall z r, ContDiffAt ℝ ∞ ψ y ∧
      ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) ∧
    BT.DecreasingPSH j z r (localPotential E u p + ψ) ∧
    (∃ B : ℝ, ∀ y ∈ closedBall z r, |(localPotential E u p + ψ) y| ≤ B) ∧
    ∃ v : Fin n → E, BT.SpansComplex j v ∧
    BT.Represents j v z r (localPotential E u p + ψ)
      (BT.weightedVolume z r (fun y =>
        Real.exp (F ((extChartAt I₀ p).symm y)) * BT.density j v ψ y))

/-- Local measure equality and the decreasing test-integral definition
are equivalent. In particular no specific regularization is fixed. -/
theorem boundedBT_iff (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) : BoundedBT n J ωg u F ↔ BoundedWeak n J ωg u F := by
  unfold BoundedBT BoundedWeak
  refine and_congr_right fun _ ↦ forall_congr' fun p ↦ forall_congr' fun z ↦
    forall_congr' fun hz ↦ exists_congr fun r ↦ and_congr_right fun hr ↦
    and_congr_right fun hs ↦ exists_congr fun j ↦ and_congr_right fun he ↦
    exists_congr fun ψ ↦ and_congr_right fun hψ ↦ and_congr_right fun hp ↦
    and_congr_right fun hb ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  have hj : ∀ X, j (j X) = -X := by
    rw [← he z (mem_closedBall_self hr.le)]
    exact frame_square hJ p hz
  have hpsh : BT.SmoothPSH j ψ (closedBall z r) := by
    refine fun y hy ↦ ⟨(hψ y hy).1,fun X ↦ ?_⟩
    rw [← BT.levi_constant ((hψ y hy).1.of_le (by simp)) hj,(hψ y hy).2]
    by_cases hx : X = 0
    · simp [hx]
    have h := inFrameForm_positive hw p (hs hy) X hx
    rw [he y hy] at h
    exact mul_nonneg (by norm_num) h.le
  have hc := (bt_chart_density_continuous hF p hs (fun y hy ↦ (hψ y hy).1) j v).mono
    ball_subset_closedBall
  have h := BT.approx_iff_measure (u:=localPotential E u p + ψ) (v:=v) hj hr hc
    (fun y hy ↦ mul_nonneg (Real.exp_pos _).le (hpsh.nonneg hj v y (ball_subset_closedBall hy)))
  rw [BT.approx_iff hj hr] at h
  simpa only [hp,hb,true_and] using h.symm

/-- A classical solution is also a weak solution. Only a local potential
for the background is used, and the classical potential is merely C². -/
theorem boundedWeak_of_solution (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (ha : PotentialAtlas J ωg)
    (hu : solution n hw hw u F 0) : BoundedWeak n J ωg u F := by
  refine ⟨hu.1.continuous.upperSemicontinuous,fun p z hz ↦ ?_⟩
  obtain ⟨R,hR,hs,j,he,ψ,hψ⟩ := ha p z hz
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hsub : closedBall z r ⊆ ball z R := closedBall_subset_ball (half_lt_self hR)
  have hsub' : closedBall z r ⊆ closedBall z R := hsub.trans ball_subset_closedBall
  have hj : ∀ X, j (j X) = -X := by
    rw [← he z (mem_closedBall_self hR.le)]
    exact frame_square hJ p hz
  let q := localPotential E u p
  have hdq (y) (hy : y ∈ closedBall z r) : ContDiffAt ℝ 2 q y :=
    (potential_smoothOn hu.1 p (by simp [mfld_simps] :
      (extChartAt I₀ p).target ⊆ (chartAt E p).target)).contDiffAt
        (extChartAt_target_mem_nhds' (hs (hsub' hy)))
  have hcomp (y) (hy : y ∈ closedBall z r) :=
    bt_compensate p (show inFrame J p =ᶠ[𝓝 y] fun _ => j from
      Filter.eventually_of_mem (closedBall_mem_nhds_of_mem (hsub hy)) he)
      ((hψ y (hsub' hy)).1.of_le (by simp)) (hψ y (hsub' hy)).2 (hdq y hy)
  have hd' (y) (hy : y ∈ closedBall z r) : ContDiffAt ℝ 2 (q+ψ) y :=
    (hdq y hy).add ((hψ y (hsub' hy)).1.of_le (by simp))
  have hp (y) (hy : y ∈ closedBall z r) (X : E) :
      0 ≤ Jet.d2 (q+ψ) y X X + Jet.d2 (q+ψ) y (j X) (j X) := by
    rw [← BT.levi_constant (hd' y hy) hj,hcomp y hy,← he y (hsub' hy)]
    by_cases hx : X = 0
    · simp [hx]
    exact mul_nonneg (by norm_num) (local_positive hJ hu p (hs (hsub' hy)) X hx).le
  have hsq := frame_square hJ p hz
  obtain ⟨T,hT⟩ := exists_metric_frame _ hsq _ (form_skew hw p z)
    (form_type hw p hz) (inFrameForm_positive hw p hz)
  have ho := frameJ_orthogonal _ hsq _ (form_skew hw p z) T hT
  obtain ⟨e,he'⟩ := exists_adapted _ (frameJ_sq _ hsq T) ho hd
  rw [he z (mem_closedBall_self hR.le)] at he'
  let v := fun i ↦ T (e (.inl i))
  obtain ⟨hb,hdec,hweak⟩ := (BT.approx_iff hj hr).mp (BT.approx_c2 v hr hd' hp)
  refine ⟨r,hr,hsub'.trans hs,j,fun y hy ↦ he y (hsub' hy),ψ,
    fun y hy ↦ hψ y (hsub' hy),hdec,hb,v,adapted_spans T e j he',?_⟩
  intro w hW g hg hsup
  convert hweak w hW g hg hsup using 2
  · symm
    apply setIntegral_congr_fun measurableSet_closedBall
    intro y hy
    have hy' := hs (hsub' hy)
    have hey : ∀ i, e (.inr i) = frameJ T (inFrame J p y) (e (.inl i)) := by
      rw [he y (hsub' hy)]
      exact he'
    have ha' := (testDensity_det_iff hJ hw hw p hy' q T e hey _).mp (local_equation hJ hu p hy')
    rw [add_zero,referenceMatrix,testMatrix,he y (hsub' hy),bt_frame _ T e (hψ y (hsub' hy)).2,
      bt_frame _ T e (hcomp y hy)] at ha'
    exact congrArg (g y * ·) (by simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, BT.density, v] using congrArg Complex.re ha')

end MAKH.PaperOne
