module

public import Geometry.KahlerDini

/-!
# Local Bedford–Taylor products for bounded potentials

A chart contains only background data. In particular its choice is independent
of the right-hand side and of the potential being tested. The line condition
gives a decreasing smooth approximation on each smaller ball. We construct
the regular Borel measure before imposing its equality to the prescribed
density, and prove that the equality on one ball suffices.

The local potential charts encode the geometric description used at the
beginning of Section 7.4. No local ∂∂̄ lemma for arbitrary real atlases
is asserted here.
-/

@[expose] public section
noncomputable section
open MeasureTheory MAKH.Riemannian MAKH.Mollify MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Strong
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {m : M} {u F : M → ℝ} {n : ℕ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 3300000
set_option synthInstance.maxHeartbeats 150000

/-- A local holomorphic potential chart centered at the image of m.
Only the chosen chart needs to be holomorphic. -/
structure PotentialBall (J : EndField E M) (ωg : TwoField E M) (m : M) where
  p : M
  src : m ∈ (chartAt E p).source
  R : ℝ
  pos : 0 < R
  j : E →L[ℝ] E
  ψ : E → ℝ
  dom : closedBall (extChartAt I₀ p m) R ⊆ (extChartAt I₀ p).target
  hol : ∀ y ∈ closedBall (extChartAt I₀ p m) R, inFrame J p y = j
  pot : ∀ y ∈ closedBall (extChartAt I₀ p m) R, ContDiffAt ℝ ∞ ψ y ∧
    ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y

namespace PotentialBall
variable (c : PotentialBall J ωg m)

def z : E := extChartAt I₀ c.p m
def r : ℝ := c.R / 2
def lift (u : M → ℝ) : E → ℝ := localPotential E u c.p + c.ψ

theorem opening : 0 < c.r ∧ c.r < c.R := ⟨half_pos c.pos, half_lt_self c.pos⟩

/-- A germ of a potential in a holomorphic coordinate domain supplies
the nested coordinate balls used for regularization. -/
theorem of_germ (p : M) (h : m ∈ (chartAt E p).source) (j : E →L[ℝ] E) (ψ : E → ℝ)
    (hg : ∀ᶠ y in 𝓝 (extChartAt I₀ p m), inFrame J p y = j ∧ ContDiffAt ℝ ∞ ψ y ∧
      ∀ X Y, Chart.complexHessian (fun _ => j) ψ y X Y = inFrameForm ωg p y X Y) :
    Nonempty (PotentialBall J ωg m) := by
  have hdom := extChartAt_target_mem_nhds' ((extChartAt I₀ p).map_source
    (show m ∈ (extChartAt I₀ p).source by simpa [mfld_simps] using h))
  obtain ⟨R,hR,hR'⟩ := Metric.mem_nhds_iff.mp (inter_mem hdom hg)
  have hsub := (closedBall_subset_ball (x:=extChartAt I₀ p m) (half_lt_self hR)).trans hR'
  exact ⟨⟨p,h,R/2,half_pos hR,j,ψ,fun _ hy => (hsub hy).1,
    fun _ hy => (hsub hy).2.1,fun _ hy => (hsub hy).2.2⟩⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem square (hJ : IsComplexField J) : ∀ X, c.j (c.j X) = -X := by
  rw [← c.hol c.z (mem_closedBall_self c.pos.le)]
  exact frame_square hJ c.p (c.dom (mem_closedBall_self c.pos.le))

variable [FiniteDimensional ℝ E]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The bound on u is global. The extra summand in the local estimate
is obtained from the smooth background potential on a compact ball. -/

theorem bounded (hu : ∃ B : ℝ, ∀ x, |u x| ≤ B) :
    ∃ D : ℝ, ∀ y ∈ closedBall c.z c.R, |c.lift u y| ≤ D := by
  obtain ⟨B,hB⟩ := hu
  have hc : ContinuousOn c.ψ (closedBall c.z c.R) :=
    fun y hy => (c.pot y hy).1.continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hc
  refine ⟨B+A,fun y hy => (abs_add_le _ _).trans (add_le_add (hB _) ?_)⟩
  simpa only [Real.norm_eq_abs] using hA y hy

theorem decreasing (hJ : IsComplexField J) (hu : UpperSemicontinuous u)
    (hb : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (hs : BT.LineSubmean c.j (c.lift u) (ball c.z c.r)) {a : ℝ} (ha : 0 < a) (har : a < c.r) :
    BT.DecreasingPSH c.j c.z a (c.lift u) := by
  have ht := (ball_subset_ball (x:=c.z) c.opening.2.le).trans ball_subset_closedBall
  have hc : UpperSemicontinuousOn (localPotential E u c.p) (ball c.z c.r) :=
    (hu.upperSemicontinuousOn univ).comp
      ((continuousOn_extChartAt_symm c.p).mono (ht.trans c.dom)) (fun _ _ => mem_univ _)
  have hp : ContinuousOn c.ψ (ball c.z c.r) :=
    fun y hy => (c.pot y (ht hy)).1.continuousAt.continuousWithinAt
  obtain ⟨D,hD⟩ := c.bounded hb
  exact BT.decreasing_of_submean (c.square hJ) (hc.add hp.upperSemicontinuousOn)
    ⟨D, fun y hy => hD y (ht hy)⟩ hs ha har

variable [MeasurableSpace E] [BorelSpace E]

/-- Every smaller ball has a unique product, with uniqueness tested
against all decreasing regularizations. F does not enter the statement. -/
theorem unique_product (hJ : IsComplexField J) (hu : UpperSemicontinuous u)
    (hb : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (hs : BT.LineSubmean c.j (c.lift u) (ball c.z c.r))
    (v : Fin n → E) {a : ℝ} (ha : 0 < a) (har : a < c.r) :
    ∃! μ : Measure (ball c.z a), BT.Represents c.j v c.z a (c.lift u) μ := by
  obtain ⟨D,hD⟩ := c.bounded hb
  exact BT.exists_unique_measure (c.square hJ) v ha (c.decreasing hJ hu hb hs ha har)
    ⟨D,fun y hy => hD y (closedBall_subset_closedBall (har.trans c.opening.2).le hy)⟩

/-- The local product on one fixed inner ball. -/
def product (hJ : IsComplexField J) (hu : UpperSemicontinuous u)
    (hb : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (hs : BT.LineSubmean c.j (c.lift u) (ball c.z c.r))
    (v : Fin n → E) : Measure (ball c.z (c.r/2)) :=
  (c.unique_product hJ hu hb hs v (half_pos c.opening.1) (half_lt_self c.opening.1)).exists.choose

theorem product_spec (hJ : IsComplexField J) (hu : UpperSemicontinuous u)
    (hb : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (hs : BT.LineSubmean c.j (c.lift u) (ball c.z c.r))
    (v : Fin n → E) :
    BT.Represents c.j v c.z (c.r/2) (c.lift u) (c.product hJ hu hb hs v) :=
  (c.unique_product hJ hu hb hs v (half_pos c.opening.1) (half_lt_self c.opening.1)).exists.choose_spec

def rhs (F : M → ℝ) (v : Fin n → E) (y : E) : ℝ :=
  Real.exp (F ((extChartAt I₀ c.p).symm y)) * BT.density c.j v c.ψ y


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem rhs_bounds (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) (v : Fin n → E) :
    ContinuousOn (c.rhs F v) (ball c.z c.r) ∧ ∀ y ∈ ball c.z c.r, 0 ≤ c.rhs F v y := by
  have hpsh : BT.SmoothPSH c.j c.ψ (closedBall c.z c.R) := by
    refine fun y hy => ⟨(c.pot y hy).1,fun X => ?_⟩
    rw [← BT.levi_constant ((c.pot y hy).1.of_le (by simp)) (c.square hJ), (c.pot y hy).2]
    by_cases hx : X = 0
    · simp [hx]
    have hpos := inFrameForm_positive hw c.p (c.dom hy) X hx
    rw [c.hol y hy] at hpos
    exact mul_nonneg (by norm_num) hpos.le
  have ht := (ball_subset_ball (x:=c.z) c.opening.2.le).trans ball_subset_closedBall
  exact ⟨(bt_chart_density_continuous hF c.p c.dom (fun y hy => (c.pot y hy).1) c.j v).mono ht,
    fun y hy => mul_nonneg (Real.exp_pos _).le (hpsh.nonneg (c.square hJ) v y (ht hy))⟩

/-- The equality of two measures on a single ball supplies the tests
on all strictly smaller balls, as required in the original proof. -/
theorem line_cover (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) (hu : UpperSemicontinuous u) (hb : ∃ B : ℝ, ∀ x, |u x| ≤ B)
    (hs : BT.LineSubmean c.j (c.lift u) (ball c.z c.r))
    (v : Fin n → E) (hv : BT.SpansComplex c.j v)
    (he : c.product hJ hu hb hs v = BT.weightedVolume c.z (c.r/2) (c.rhs F v)) :
    BT.LineCoverAt n J ωg u F m := by
  have hrep := c.product_spec hJ hu hb hs v
  rw [he] at hrep
  obtain ⟨D,hD⟩ := c.bounded hb
  have ha := half_pos c.opening.1
  have har := half_lt_self c.opening.1
  have ht := ball_subset_ball (x:=c.z) har.le
  have ht' := closedBall_subset_closedBall (x:=c.z) (har.trans c.opening.2).le
  obtain ⟨hc,hp⟩ := c.rhs_bounds hJ hw hF v
  obtain ⟨hsub,hmeasure⟩ := BT.submean_and_measures (c.square hJ) ha (hc.mono ht)
    (fun y hy => hp y (ht hy)) ⟨D,fun y hy => hD y (ht' hy)⟩
    (c.decreasing hJ hu hb hs ha har) hrep
  exact ⟨c.p,c.src,c.z,c.r/2,mem_ball_self ha,ht'.trans c.dom,c.j,fun y hy => c.hol y (ht' hy),
    c.ψ,fun y hy => c.pot y (ht' hy),hsub,⟨D,fun y hy => hD y (ht' (ball_subset_closedBall hy))⟩,
    v,hv,hmeasure⟩

end PotentialBall
end MAKH.PaperOne
