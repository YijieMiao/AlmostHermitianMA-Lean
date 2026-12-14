module
public import MAKH.ViscCaps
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

variable [Nonempty d] {N : ℕ} {v : Fin N → EuclideanSpace ℝ d}
  {G : Matrix d d ℝ → ℝ} {u : EuclideanSpace ℝ d → ℝ} {A K ε : ℝ}
  {U : ℕ → EuclideanSpace ℝ d → ℝ}

local notation "Hess" => E →L[ℝ] E →L[ℝ] ℝ


theorem sample (hl : 0 < l) (hL : l ≤ L) (hG : UnitOperator l L G)
    (hc : ContinuousOn u (ball 0 1)) (hs : IsSubsolution e G u) (ht : IsSupersolution e G u) :
    ∃ p C : ℝ, 0 < p ∧ 0 < C ∧
    ∀ (x : E), x ∈ ball (0:E) (1/8) →
    ∀ {N : ℕ} (v : Fin N → E), (∀ i, ‖v i‖ = 1) →
      (∀ i, (caps u x (v i)).Nonempty) → (∀ i, BddBelow (caps u x (v i))) →
    ∀ ε : ℝ, 0 < ε → ∃ (R : ℝ) (m : Fin N → ℝ) (s : Fin N → ℕ → ℝ),
      0 < R ∧ 2*R ≤ 1/8 ∧ ball x R ⊆ ball (0:E) (1/8) ∧
      (∀ i, ∀ y ∈ ball x (2*R), ∀ t ∈ Ioo (0:ℝ) (2*R), diff u (v i) t y ≤ m i) ∧
      (∀ i, Tendsto (s i) atTop (𝓝[>] 0)) ∧
      (∀ i n, ContinuousOn (fun z => m i - diff u (v i) (s i n) z) (ball x R)) ∧
      ∀ i n, eLpNorm (fun z => m i - diff u (v i) (s i n) z) (ENNReal.ofReal p)
        (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
        ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p) * ε) := by
  obtain ⟨p,C,hp,hC,h⟩ := weak_harnack (d:=d) hl hL
  refine ⟨p,C,hp,hC,?_⟩
  intro x hx N v hv hcap hb ε hε
  choose m hm hm' using fun i => peak (hcap i) (hb i) hε
  obtain ⟨δ,hδ,hsub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx
  obtain ⟨r,hr,hr',hmax⟩ := combine_radii (v:=v) hm (show 0 < min δ (1/8) by positivity)
  let R := r / 4
  have hR : 0 < R := by unfold R;positivity
  have hr₁ := (le_min_iff.mp hr').1
  have hr₂ := (le_min_iff.mp hr').2
  have h₂ : 2*R < r := by unfold R;linarith
  have h₁ : R < r := by linarith
  choose s hs' hnear using fun i => hm' i R hR
  have ht' (i n) : s i n ∈ Ioo (0:ℝ) r := ⟨(hnear i n).1.1,(hnear i n).1.2.trans h₁⟩
  have hcont (i n) := dq_continuous hc hx hr₂ (ht' i n) (hv i)
  have incl : closedBall x (2*R) ⊆ ball x r := closedBall_subset_ball h₂
  refine ⟨R,m,s,hR,h₂.le.trans hr₂,Subset.trans (ball_subset_ball (h₁.le.trans hr₁)) hsub,
    fun i y hy t ht => hmax i y (ball_subset_ball h₂.le hy) t ⟨ht.1,ht.2.trans h₂⟩,hs',
    fun i n => continuousOn_const.sub ((hcont i n).mono
      ((ball_subset_ball h₁.le).trans ball_subset_closedBall)),?_⟩
  intro i n
  obtain ⟨y,hy,hy'⟩ := (hnear i n).2
  have hu (z) (hz : z ∈ ball x (2*R)) : UpperAt e l L (diff u (v i) (s i n)) z := by
    obtain ⟨hz₁,hz₂,hz₃⟩ := dq_domain hx hr₂ (ball_subset_closedBall (incl (ball_subset_closedBall hz)))
      (ht' i n) (hv i)
    exact ViscInterior.pucci_second_difference e hl hL hG hc ht hs _ (inv_pos.mpr
      (sq_pos_of_pos (ht' i n).1)) hz₁ hz₂ hz₃
  have hw := h (show R < 2*R by linarith) ((hcont i n).mono (incl.trans ball_subset_closedBall))
    (fun z hz => hmax i z (incl hz) _ (ht' i n)) hu y hy
  rw [ENNReal.ofReal_mul (by positivity)]
  exact hw.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hy') bot_le)

end MAKH.Regularize
