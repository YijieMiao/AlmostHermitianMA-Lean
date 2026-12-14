module
public import MAKH.ViscSemiHarnack
public import MAKH.ViscEnvelope
public import MAKH.ViscInteriorCompare

@[expose] public section
noncomputable section
open Function MeasureTheory Measure Metric Filter Topology Set Matrix TauCeti.PDE
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal RealInnerProductSpace
namespace MAKH.Regularize
open MAKH.Frozen MAKH.Perron
variable {d : Type*} [Fintype d] [DecidableEq d] {l L k R S M : ℝ}
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ
variable {x : EuclideanSpace ℝ d} {f : EuclideanSpace ℝ d → ℝ}

variable [Nonempty d]

omit [DecidableEq d] in
theorem small_ball {x : E} (hR : 0 < R) (hs : R < S) :
    ball x (R / (16 * √(Fintype.card d))) ⊆ closedBall x S := by
  have hn : 1 ≤ (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : 1 ≤ 16 * √(Fintype.card d) := by
    have hh := Real.sqrt_le_sqrt hn
    rw [Real.sqrt_one] at hh
    linarith
  exact (ball_subset_ball ((div_le_self hR.le h).trans hs.le)).trans ball_subset_closedBall

/-- Interior weak Harnack for the nonnegative deficit of a viscosity
subsolution of the upper extremal inequality. No differentiability assumption. -/
theorem weak_harnack (hl : 0 < l) (hL : l ≤ L) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ {f : E → ℝ} {x : E} {R S M : ℝ}, R < S → ContinuousOn f (closedBall x S) →
    (∀ y ∈ closedBall x S, f y ≤ M) → (∀ y ∈ ball x S, UpperAt e l L f y) →
    ∀ y ∈ ball x (R / 4),
      eLpNorm (fun z => M - f z) (ENNReal.ofReal p)
        (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
        ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p)) * ENNReal.ofReal (M - f y) := by
  obtain ⟨p,C,hp,hC,hw⟩ := semi_harnack (d:=d) hl hL
  refine ⟨p,C,hp,hC,?_⟩
  intro f x R S M hrs hc hM hu y hy
  have hR : 0 < R := by linarith [pos_of_mem_ball hy]
  let K := closedBall x S
  let A := ball x (R / (16 * √(Fintype.card d)))
  have hsub : A ⊆ K := small_ball hR hrs
  have hK := isCompact_closedBall x S
  have h0 : K.Nonempty := nonempty_closedBall.mpr (hR.trans hrs).le
  have hy' : y ∈ K := ball_subset_closedBall (ball_subset_ball (by linarith : R/4 ≤ S) hy)
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  have hlim : Tendsto (fun t => eLpNorm (fun z => M - envelope K f t z)
      (ENNReal.ofReal p) (volume.restrict A)) (𝓝[>] 0)
      (𝓝 (eLpNorm (fun z => M - f z) (ENNReal.ofReal p) (volume.restrict A))) := by
    refine bounded_eLp (C:=|M|+B) (by positivity) (by finiteness)
      ((continuousOn_const.sub (hc.mono hsub)).aestronglyMeasurable measurableSet_ball)
      (Eventually.of_forall fun t => (continuous_const.sub
        (envelope_continuous hK h0 hc t)).measurable) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have HH := below hK hc z (hsub hz) t
      rw [sub_self,norm_zero] at HH
      have h' := hB z (hsub hz)
      rw [Real.norm_eq_abs] at h'
      rw [abs_of_nonneg (sub_nonneg.mpr (envelope_le hK h0 hc hM ht z))]
      linarith [(abs_le.mp h').1,le_abs_self M]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using
        tendsto_const_nhds.sub (envelope_limit hK hc (hsub hz))
  have hlim' := ENNReal.Tendsto.const_mul
    (a:=ENNReal.ofReal (C*R^((Fintype.card d : ℝ)/p))) ((ENNReal.continuous_ofReal.tendsto _).comp
      ((tendsto_const_nhds (x:=M)).sub (envelope_limit hK hc hy'))) (Or.inr ENNReal.ofReal_ne_top)
  refine le_of_tendsto_of_tendsto hlim hlim' ?_
  filter_upwards [touch_near hK hc (sub_pos.mpr hrs),self_mem_nhdsWithin] with t ht ht'
  refine hw (envelope_continuous hK h0 hc _) (envelope_convex hK h0 hc _) hrs
    (fun z _ => envelope_le hK h0 hc hM ht' z) ?_ y hy
  intro z hz
  have hz' : z ∈ K := ball_subset_closedBall (ball_subset_ball hrs.le hz)
  obtain ⟨a,ha,he⟩ := touches hK h0 hc z t
  have hi : a ∈ ball x S :=
    mem_ball.mpr (by linarith [ht z hz' a ha he,mem_ball.mp hz,dist_triangle a z x])
  exact envelope_upper e hK hc (interior_maximal ball_subset_closedBall isOpen_ball hi) (hu _ hi) he

def diff (u : E → ℝ) (v : E) (t : ℝ) (y : E) :=
  (t^2)⁻¹ * (u (y+t • v)+u (y-t • v)-2*u y)

end MAKH.Regularize
