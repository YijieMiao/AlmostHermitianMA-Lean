module
public import MAKH.ViscHarnack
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

variable {u : EuclideanSpace ℝ d → ℝ} {v : EuclideanSpace ℝ d}

/-- The local upper bounds range over *all* sufficiently small positive
increments and all nearby centres. -/
def caps (u : E → ℝ) (x v : E) := {m : ℝ | ∃ r : ℝ, 0 < r ∧
    ∀ y ∈ ball x r, ∀ t ∈ Ioo (0:ℝ) r, diff u v t y ≤ m}

omit [DecidableEq d] in
theorem peak (hu : (caps u x v).Nonempty) (hb : BddBelow (caps u x v))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℝ, m ∈ caps u x v ∧ ∀ R : ℝ, 0 < R →
      ∃ (t : ℕ → ℝ), Tendsto t atTop (𝓝[>] 0) ∧ ∀ n, t n ∈ Ioo (0:ℝ) R ∧
        ∃ y ∈ ball x (R / 4), m - diff u v (t n) y ≤ ε := by
  obtain ⟨m,hm,hm'⟩ := exists_lt_of_csInf_lt hu (lt_add_of_pos_right (sInf (caps u x v)) hε)
  refine ⟨m,hm,?_⟩
  intro R hR
  have hp (r : ℝ) (hr : 0 < r) : ∃ y ∈ ball x r, ∃ t ∈ Ioo (0:ℝ) r,
      m - diff u v t y ≤ ε := by
    by_contra! h
    have hlt : m - ε ∈ caps u x v :=
      ⟨r,hr,fun y hy t ht => by linarith [h y hy t ht]⟩
    linarith [csInf_le hb hlt]
  let r := fun n : ℕ => min (R/4) (1/((n:ℝ)+1))
  have hr (n : ℕ) : 0 < r n := by unfold r;positivity
  choose y hy t ht h using fun n => hp (r n) (hr n)
  refine ⟨t,tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (ht n).1⟩,?_⟩
  · exact squeeze_zero (fun n => (ht n).1.le)
      (fun n => (ht n).2.le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  · intro n
    exact ⟨⟨(ht n).1,(ht n).2.trans_le ((min_le_left _ _).trans (by linarith))⟩,y n,
      ball_subset_ball (min_le_left _ _) (hy n),h n⟩

omit [DecidableEq d] in
theorem combine_radii {N : ℕ} {v : Fin N → E} {m : Fin N → ℝ}
    (hm : ∀ i, m i ∈ caps u x (v i)) {s : ℝ} (hs : 0 < s) :
    ∃ R : ℝ, 0 < R ∧ R ≤ s ∧ ∀ i, ∀ y ∈ ball x R, ∀ t ∈ Ioo (0:ℝ) R,
      diff u (v i) t y ≤ m i := by
  have he : ∀ᶠ r : ℝ in 𝓝[>] (0:ℝ), ∀ i, ∀ y ∈ ball x r, ∀ t ∈ Ioo (0:ℝ) r,
      diff u (v i) t y ≤ m i := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨r,hr,h⟩ := hm i
    filter_upwards [Ioo_mem_nhdsGT hr] with R hR y hy t ht
    exact h y (ball_subset_ball hR.2.le hy) t ⟨ht.1,ht.2.trans hR.2⟩
  have hw : ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 s := Ioo_mem_nhdsGT hs
  obtain ⟨R,⟨hR,hR'⟩,H⟩ := (hw.and he).exists
  exact ⟨R,hR,hR'.le,H⟩

omit [DecidableEq d] in
theorem dq_domain (hx : x ∈ ball (0:E) (1/8)) {r : ℝ} (hr : r ≤ 1/8)
    {y : E} (hy : y ∈ closedBall x r) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) r)
    (hv : ‖v‖ = 1) :
    y ∈ ball (0:E) 1 ∧ y+t • v ∈ ball (0:E) 1 ∧ y-t • v ∈ ball (0:E) 1 := by
  have h : ‖y‖ < 1/4 := by
    linarith [norm_le_norm_sub_add y x,mem_ball_zero_iff.mp hx,
      show ‖y-x‖ ≤ r by rw [← dist_eq_norm];exact mem_closedBall.mp hy]
  have h' : ‖t • v‖ = t := by rw [norm_smul,hv,Real.norm_eq_abs,abs_of_pos ht.1,mul_one]
  simp only [mem_ball_zero_iff]
  exact ⟨by linarith,by linarith [norm_add_le y (t • v),ht.2],
    by linarith [norm_sub_le y (t • v),ht.2]⟩

omit [DecidableEq d] in
theorem dq_continuous (hu : ContinuousOn u (ball 0 1))
    (hx : x ∈ ball (0:E) (1/8)) {r : ℝ} (hr : r ≤ 1/8)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) r) (hv : ‖v‖ = 1) :
    ContinuousOn (diff u v t) (closedBall x r) := by
  intro y hy
  obtain ⟨h,hp,hm⟩ := dq_domain hx hr hy ht hv
  have hc := hu.continuousAt (isOpen_ball.mem_nhds h)
  have hc' := (hu.continuousAt (isOpen_ball.mem_nhds hp)).comp (f:=fun z => z+t • v) (x:=y) (by fun_prop)
  have hc'' := (hu.continuousAt (isOpen_ball.mem_nhds hm)).comp (f:=fun z => z-t • v) (x:=y) (by fun_prop)
  exact (continuousAt_const.mul ((hc'.add hc'').sub (continuousAt_const.mul hc))).continuousWithinAt

end MAKH.Regularize
