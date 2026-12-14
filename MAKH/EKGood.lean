module

public import MAKH.FrozenChainHarnack
public import Mathlib.MeasureTheory.Integral.Average

@[expose] public section

/-!
# A single point for a finite family of directional weak Harnack inequalities

The averaging step uses a sum of p-th powers, so p need only be positive.
The volume of the averaging ball cancels the scale provided by weak Harnack.
No division by the deficit bound is made, and the same proof covers b = 0.
-/

open Matrix Set Metric Filter Topology TauCeti.PDE MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace ENNReal

namespace MAKH.Frozen

section Average

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {ι : Type*} [Fintype ι]

/-- Convert the extended Lᵖ bound without assuming that p is at least one. -/
theorem deficit_integral {p T : ℝ} (hp : 0 < p) (hT : 0 ≤ T)
    {w : X → ℝ}
    (h : eLpNorm w (ENNReal.ofReal p) μ ≤ ENNReal.ofReal T) :
    Integrable (fun z ↦ ‖w z‖ ^ p) μ ∧ (∫ z, ‖w z‖ ^ p ∂μ) ≤ T ^ p := by
  have hl : MemLp w (ENNReal.ofReal p) μ := h.trans_lt ENNReal.ofReal_lt_top
  have hp₀ : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hi := hl.integrable_norm_rpow hp₀ ENNReal.ofReal_ne_top
  rw [hl.eLpNorm_eq_integral_rpow_norm hp₀ ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,ENNReal.ofReal_le_ofReal_iff hT] at h
  rw [ENNReal.toReal_ofReal hp.le] at hi
  have hn : 0 ≤ ∫ z, ‖w z‖ ^ p ∂μ :=
    integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hh := Real.rpow_le_rpow (Real.rpow_nonneg hn _) h hp.le
  rw [Real.rpow_inv_rpow hn hp.ne'] at hh
  exact ⟨hi,hh⟩

/-- A quantitative common point for a finite family on a set whose
volume is V Rᵐ. -/
theorem simultaneous_deficits {p C R V b : ℝ} {m : ℕ} {A : Set X}
    (hp : 0 < p) (hC : 0 < C) (hR : 0 < R) (hV : 0 < V) (hb : 0 ≤ b)
    (hA : μ.real A = V * R^m) (w : ι → X → ℝ)
    (h : ∀ i, eLpNorm (w i) (ENNReal.ofReal p) (μ.restrict A) ≤
      ENNReal.ofReal (C * R ^ ((m : ℝ) / p) * b)) :
    ∃ z ∈ A, ∀ i, w i z ≤ ((Fintype.card ι : ℝ) * C^p / V) ^ p⁻¹ * b := by
  let f := fun i z ↦ ‖w i z‖ ^ p
  have hi i := deficit_integral hp (by positivity) (h i)
  have hi' (i) (_ : i ∈ Finset.univ) : Integrable (f i) (μ.restrict A) := (hi i).1
  have ha : 0 < μ.real A := hA.symm ▸ mul_pos hV (pow_pos hR _)
  have ha' := ENNReal.toReal_pos_iff.mp ha
  obtain ⟨z,hz,hz'⟩ := exists_le_setAverage ha'.1.ne' ha'.2.ne (integrable_finsetSum _ hi')
  rw [setAverage_eq,smul_eq_mul,integral_finsetSum _ hi'] at hz'
  have ht : (C * R ^ ((m : ℝ)/p) * b) ^ p = C^p * R^m * b^p := by
    rw [Real.mul_rpow (by positivity) hb,Real.mul_rpow hC.le (by positivity),
      ← Real.rpow_mul hR.le,div_mul_cancel₀ _ hp.ne',Real.rpow_natCast]
  have hs : (∑ i, ∫ y in A, f i y ∂μ) ≤
      (Fintype.card ι : ℝ) * (C^p * R^m * b^p) := by
    refine (Finset.sum_le_sum (fun i _ ↦ (hi i).2.trans_eq ht)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  have hb' : 0 ≤ (Fintype.card ι : ℝ) * C^p / V := by positivity
  refine ⟨z,hz,fun i ↦ (le_abs_self _).trans ?_⟩
  rw [← Real.norm_eq_abs,← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) hp,
    Real.mul_rpow (by positivity) hb,Real.rpow_inv_rpow hb' hp.ne']
  have hsingle : f i z ≤ ∑ j, f j z :=
    Finset.single_le_sum (f := fun i ↦ f i z) (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) p) (Finset.mem_univ i)
  refine (hsingle.trans hz').trans ?_
  rw [inv_mul_le_iff₀ ha,hA]
  refine hs.trans_eq ?_
  field_simp

end Average

variable {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d
local notation "e" => EuclideanSpace.basisFun d ℝ

/-- All directional deficits are small at one point of the averaging ball.
Each direction may use its own initial point in B(x,R/4). -/
theorem directional_good_point_inner {l L : ℝ} (hl : 0 < l) (hL : l ≤ L)
    {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
      ∀ {u : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
      ∀ (v : Fin N → E), (∀ i, ‖v i‖ = 1) →
      ∀ (x : E) (R S : ℝ), 0 < R → R < S → closedBall x S ⊆ ball 0 1 →
      ∀ (M : Fin N → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i y, y ∈ closedBall x R → Jet.d2 u y (v i) (v i) ≤ M i) →
      (∀ i, ∃ y ∈ ball x (R/4), M i - Jet.d2 u y (v i) (v i) ≤ B) →
      ∃ z ∈ ball x (R / (16 * √(Fintype.card d))),
        ∀ i, M i - Jet.d2 u z (v i) (v i) ≤ C*B := by
  obtain ⟨p,C,hp,hC,hw⟩ := directional_weak_harnack (d := d) hl hL
  let m := Fintype.card d
  let t := 16 * √(m : ℝ)
  let V := (1/t)^m * volume.real (ball (0:E) 1)
  have hm : 0 < m := Fintype.card_pos
  have ht : 0 < t := by unfold t; positivity
  have h₀ : 0 < volume.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hV : 0 < V := mul_pos (pow_pos (one_div_pos.mpr ht) _) h₀
  refine ⟨((N:ℝ)*C^p/V)^p⁻¹,by positivity,?_⟩
  intro G hG u hu v hv x R S hR hrs hi M B hB hM hsmall
  let w := fun i z ↦ M i - Jet.d2 u z (v i) (v i)
  let A := ball x (R/t)
  have hA : volume.real A = V * R^m := by
    unfold A V Measure.real
    rw [Measure.addHaar_ball_of_pos volume x (div_pos hR ht),ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace,div_pow,div_pow,one_pow]
    change R^m / t^m * _ = _
    ring
  have h (i) : eLpNorm (w i) (ENNReal.ofReal p) (volume.restrict A) ≤
      ENNReal.ofReal (C * R ^ ((m : ℝ) / p) * B) := by
    obtain ⟨y,hy,hs⟩ := hsmall i
    have hh := hw hG hu hrs hi (hv i) (M i) (hM i) y hy
    rw [ENNReal.ofReal_mul (by positivity)]
    exact hh.trans (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hs) bot_le)
  simpa only [Fintype.card_fin] using simultaneous_deficits hp hC hR hV hB hA w h

/-- Common point in the original ball, for the inner scale R/8 and a
larger ball of radius 2R in the classical domain. -/
theorem directional_good_point {l L : ℝ} (hl : 0 < l) (hL : l ≤ L) {N : ℕ} (hN : 0 < N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {G : Matrix d d ℝ → ℝ}, UnitOperator l L G →
      ∀ {u : E → ℝ}, (∀ x ∈ ball (0:E) 1, ContDiffAt ℝ 2 u x ∧ G (hessian e u x) = 0) →
      ∀ (v : Fin N → E), (∀ i, ‖v i‖ = 1) →
      ∀ (x : E) (R : ℝ), 0 < R → closedBall x (2*R) ⊆ ball 0 1 →
      ∀ (M : Fin N → ℝ) (B : ℝ), 0 ≤ B →
      (∀ i y, y ∈ closedBall x R → Jet.d2 u y (v i) (v i) ≤ M i) →
      (∀ i, ∃ y ∈ closedBall x (R/8), M i - Jet.d2 u y (v i) (v i) ≤ B) →
      ∃ z ∈ closedBall x R, ∀ i, M i - Jet.d2 u z (v i) (v i) ≤ C*B := by
  obtain ⟨C,hC,h⟩ := directional_good_point_inner (d := d) hl hL hN
  refine ⟨C,hC,?_⟩
  intro G hG u hu v hv x R hR hi M B hB hM hs
  have hsub : closedBall x (R/8) ⊆ ball x (R/4) :=
    closedBall_subset_ball (by linarith)
  obtain ⟨z,hz,hz'⟩ := h hG hu v hv x R (2*R) hR (by linarith) hi M B hB hM
    (fun i ↦ (hs i).imp (fun _ hy ↦ ⟨hsub hy.1,hy.2⟩))
  refine ⟨z,ball_subset_closedBall (ball_subset_ball (div_le_self hR.le ?_) hz),hz'⟩
  linarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr (Fintype.card_pos (α := d)))]

end MAKH.Frozen
