module

public import MAKH.FrozenChainField
import TauCeti.Topology.Order.OrderClosed
public import TauCeti.Analysis.PDE.Regularity.KrylovSafonov.WeakHarnack

@[expose] public section

open Matrix Set Metric Filter Topology TauCeti.PDE MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace ENNReal
namespace MAKH.Frozen

variable {d : Type*} [Fintype d] [DecidableEq d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- Classical weak Harnack for the deficit of a centred second difference.
The exponent and constant are independent of the operator and the shift. -/
theorem second_weak_harnack {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
    ∀ {u : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
    ∀ (h : E) {b : ℝ}, 0 < b → ∀ (M : ℝ) {x : E} {R : ℝ},
    (∀ y ∈ closedBall x R, y ∈ ball (0:E) 1 ∧ y+h ∈ ball (0:E) 1 ∧ y-h ∈ ball (0:E) 1) →
    (∀ y ∈ closedBall x R, b*(u (y+h)+u (y-h)-2*u y) ≤ M) →
    let w := fun y => M - b*(u (y+h)+u (y-h)-2*u y)
    ∀ y ∈ ball x (R / 4),
      eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
        ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p)) * ENNReal.ofReal (w y) := by
  have hκ : 0 < L / l := div_pos (hl.trans_le hL) hl
  obtain ⟨p,C,hp,hC,hw⟩ :=
    exists_eLpNorm_le_mul_rpow_mul_add_eLpNorm_posPart (ι := d) hκ
  refine ⟨p,C,hp,hC,?_⟩
  intro G hG u hu h b hb M x R hi hm w y hy
  obtain ⟨hc,hd,hn,a,ha,he⟩ := classical_second_field hl hL hG hu h hb M hi hm
  have ht := hw (u := w) (f := fun _ => 0) ha
    (show L ≤ L / l * l by rw [div_mul_cancel₀ _ hl.ne']) hc hd hn he y hy
  simpa [show (fun _ : E => (0:ℝ)) = 0 from rfl] using ht

omit [DecidableEq d] in
/-- Uniform second difference approximation on one fixed interior ball. The
step may depend on u. This dependence disappears from the Harnack estimate. -/
theorem uniform_directional_difference {u : E → ℝ}
    (hu : ∀ y ∈ ball (0:E) 1, ContDiffAt ℝ 2 u y)
    {x v : E} {R S : ℝ} (hrs : R < S) (hi : closedBall x S ⊆ ball (0:E) 1)
    (hv : ‖v‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ y ∈ closedBall x R,
    (y ∈ ball (0:E) 1 ∧ y+t • v ∈ ball (0:E) 1 ∧ y-t • v ∈ ball (0:E) 1) ∧
    |(t^2)⁻¹*(u (y+t • v)+u (y-t • v)-2*u y) - Jet.d2 u y v v| ≤ ε := by
  have hc : ContinuousOn (Jet.d2 u) (closedBall x S) := fun y hy =>
    (((hu y (hi hy)).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
      (by simp)).continuousAt.continuousWithinAt
  obtain ⟨δ,hδ,hd⟩ := (Metric.uniformContinuousOn_iff (f := Jet.d2 u)).mp
    ((isCompact_closedBall x S).uniformContinuousOn_of_continuous hc) (ε/8) (by positivity)
  let t := min δ (S-R)/2
  have ht : 0 < t := half_pos (lt_min hδ (sub_pos.mpr hrs))
  have h1 : 2*t ≤ δ := by unfold t; linarith only [min_le_left δ (S-R)]
  have h2 : 2*t ≤ S-R := by unfold t; linarith only [min_le_right δ (S-R)]
  refine ⟨t,ht,?_⟩
  intro y hy
  have hs : ball y (2*t) ⊆ closedBall x S := by
    intro z hz
    exact mem_closedBall.mpr ((dist_triangle z y x).trans
      (by linarith only [h2,mem_ball.mp hz,mem_closedBall.mp hy]))
  have hy' := closedBall_subset_closedBall hrs.le hy
  have hp : y+t • v ∈ ball y (2*t) := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos ht,hv]
    linarith only [ht]
  have hn : y-t • v ∈ ball y (2*t) := by
    rw [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht,hv]
    linarith only [ht]
  refine ⟨⟨hi hy',hi (hs hp),hi (hs hn)⟩,?_⟩
  have hosc (z) (hz : z ∈ ball y (2*t)) : ‖Jet.d2 u z - Jet.d2 u y‖ ≤ ε/8 := by
    rw [← dist_eq_norm (Jet.d2 u z) (Jet.d2 u y)]
    exact (hd z (hs hz) y hy' ((mem_ball.mp hz).trans_le h1)).le
  have hT := Jet.taylor_error (by positivity : 0 < 2*t) (by positivity : 0 ≤ ε/8)
    (fun z hz => hu z (hi (hs hz))) hosc
  have he := Jet.poly_centered y (u y) (fderiv ℝ u y) (Jet.d2 u y) y v t
  rw [show Jet.poly y (u y) (fderiv ℝ u y) (Jet.d2 u y) y = u y by simp [Jet.poly]] at he
  obtain ⟨h₁,h₂⟩ := abs_le.mp (hT _ hp)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (hT _ hn)
  rw [inv_mul_eq_div,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    linarith only [he,h₁,h₃]
  · rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith only [he,h₂,h₄]

set_option maxHeartbeats 900000 in
/-- The interior weak Harnack estimate for actual directional second
derivatives of arbitrary C² solutions of concave, uniformly elliptic
constant-coefficient equations. Only a pointwise upper bound in that
direction on the closed test ball is used to define the deficit. -/
theorem directional_weak_harnack [Nonempty d] {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
    ∀ {u : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
    ∀ {x v : E} {R S : ℝ}, R < S → closedBall x S ⊆ ball (0:E) 1 →
    ‖v‖ = 1 → ∀ M : ℝ, (∀ y ∈ closedBall x R, Jet.d2 u y v v ≤ M) →
    let w := fun y => M - Jet.d2 u y v v
    ∀ y ∈ ball x (R / 4),
      eLpNorm w (ENNReal.ofReal p) (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
        ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p)) * ENNReal.ofReal (w y) := by
  obtain ⟨p,C,hp,hC,hw⟩ := second_weak_harnack (d := d) hl hL
  refine ⟨p,C,hp,hC,?_⟩
  intro G hG u hu x v R S hrs hi hv M hm w y hy
  have hR : 0 < R := by linarith only [pos_of_mem_ball hy]
  let K := C * R ^ ((Fintype.card d : ℝ) / p)
  have hK : 0 ≤ K := by unfold K; positivity
  let A := ball x (R / (16 * √(Fintype.card d)))
  have hsub : A ⊆ closedBall x R := by
    refine ball_subset_closedBall.trans (closedBall_subset_closedBall (div_le_self hR.le ?_))
    linarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Fintype.card_pos (α := d)))]
  have hc : ContinuousOn w A := by
    intro z hz
    have hz' := hi (closedBall_subset_closedBall hrs.le (hsub hz))
    have hd : ContinuousAt (Jet.d2 u) z :=
      (((hu z hz').1.fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
        (by simp)).continuousAt
    exact (continuousAt_const.sub ((hd.clm_apply continuousAt_const).clm_apply
      continuousAt_const)).continuousWithinAt
  have hme := hc.aestronglyMeasurable (μ := volume) (show MeasurableSet A from measurableSet_ball)
  have hb (ε : ℝ) (hε : 0 < ε) :
      eLpNorm w (ENNReal.ofReal p) (volume.restrict A) ≤ ENNReal.ofReal (K*(w y + 2*ε)) := by
    obtain ⟨t,ht,ht'⟩ := uniform_directional_difference
      (fun z hz => (hu z hz).1) hrs hi hv hε
    let f := fun z => (t^2)⁻¹*(u (z+t • v)+u (z-t • v)-2*u z)
    have hbound (z) (hz : z ∈ closedBall x R) : f z ≤ M+ε := by
      unfold f
      linarith only [(abs_le.mp (ht' z hz).2).2, hm z hz]
    have hineq := hw hG hu (t • v) (by positivity : 0 < (t^2)⁻¹) (M+ε)
      (fun z hz => (ht' z hz).1) hbound y hy
    refine le_trans ?_ (hineq.trans ?_)
    · apply eLpNorm_mono_ae_real hme
      filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_ball)] with z hz
      have hz' := hsub hz
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ w z from sub_nonneg.mpr (hm z hz'))]
      unfold w
      linarith only [(abs_le.mp (ht' z hz').2).2]
    · rw [ENNReal.ofReal_mul hK]
      refine mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal ?_) bot_le
      have hy' := ball_subset_closedBall (ball_subset_ball
        (show R/4 ≤ R by linarith only [hR]) hy)
      unfold w
      linarith only [(abs_le.mp (ht' y hy').2).1]
  have hlim := ContinuousWithinAt.le_of_forall_gt_le (a := 0)
    (g := fun ε => ENNReal.ofReal (K*(w y + 2*ε)))
    (ENNReal.continuous_ofReal.comp (by fun_prop : Continuous _)).continuousWithinAt hb
  simpa only [mul_zero,add_zero,ENNReal.ofReal_mul hK] using hlim

end MAKH.Frozen
