module

public import MAKH.EKGood

@[expose] public section

/-!
# Simultaneous bounds for finitely many limits of weak Harnack deficits

Truncation of the sum of p-th powers permits dominated convergence at every
positive exponent. The limiting vector need only exist pointwise almost
everywhere. No global choice of its representatives is made.
-/

open Set Metric Filter Topology MeasureTheory
open scoped ENNReal

namespace MAKH.Regularize

private theorem finite_common_limit {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {N : ℕ} {p T B : ℝ}
    (hp : 0 < p) (hT : 0 ≤ T) (hB : 0 < B)
    (w : Fin N → ℕ → X → ℝ) (P : X → (Fin N → ℝ) → Prop)
    (hb : ∀ i n, eLpNorm (w i n) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal T)
    (hl : ∀ᵐ z ∂μ, ∃ a : Fin N → ℝ, P z a ∧
      ∀ i, Tendsto (fun n => w i n z) atTop (𝓝 (a i)))
    (hcut : (N : ℝ) * T^p < μ.real univ * B^p) :
    ∃ z a, P z a ∧ ∀ i, a i ≤ B := by
  let F (n : ℕ) (z : X) := ∑ i : Fin N, ‖w i n z‖^p
  let G (n : ℕ) (z : X) := min (B^p) (F n z)
  have hi (i : Fin N) (n : ℕ) := Frozen.deficit_integral hp hT (hb i n)
  have hiF (n : ℕ) : Integrable (F n) μ :=
    integrable_finsetSum _ (fun i _ => (hi i n).1)
  have hiG (n : ℕ) : Integrable (G n) μ :=
    (integrable_const (B^p)).inf (hiF n)
  have hsum (n : ℕ) : (∫ z, G n z ∂μ) ≤ (N : ℝ) * T^p := by
    refine (integral_mono (hiG n) (hiF n) (fun z => min_le_right _ _)).trans ?_
    unfold F
    rw [integral_finsetSum _ (fun i _ => (hi i n).1)]
    refine (Finset.sum_le_sum fun i _ => (hi i n).2).trans_eq ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  by_contra h
  have hlim : ∀ᵐ z ∂μ, Tendsto (fun n => G n z) atTop (𝓝 (B^p)) := by
    filter_upwards [hl] with z hz
    obtain ⟨a,hP,ha⟩ := hz
    have he : ∃ i, B < a i := by
      by_contra! hle
      exact h ⟨z,a,hP,hle⟩
    obtain ⟨i,hi⟩ := he
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(ha i).eventually (lt_mem_nhds hi)] with n hn
    have hn' : B ≤ ‖w i n z‖ :=
      hn.le.trans ((le_abs_self _).trans (Real.norm_eq_abs _).ge)
    exact (min_eq_left ((Real.rpow_le_rpow hB.le hn' hp.le).trans
      (Finset.single_le_sum (f:=fun j => ‖w j n z‖^p)
        (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)))).symm
  have hbound (n : ℕ) : ∀ᵐ z ∂μ, ‖G n z‖ ≤ B^p := by
    filter_upwards with z
    have hn : 0 ≤ G n z := le_min (by positivity)
      (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
    rw [Real.norm_eq_abs,abs_of_nonneg hn]
    exact min_le_left _ _
  have ht := tendsto_integral_of_dominated_convergence (fun _ : X => B^p)
    (fun n => (hiG n).aestronglyMeasurable) (integrable_const _) hbound hlim
  have hfinal := le_of_tendsto ht (Eventually.of_forall hsum)
  rw [integral_const,smul_eq_mul] at hfinal
  exact hcut.not_ge hfinal

variable {d : Type*} [Fintype d] [Nonempty d]
local notation "E" => EuclideanSpace ℝ d

/-- Simultaneous control of the limits at a point where the predicate holds.
The constant is independent of the radius, centre and error scale. -/
theorem common_limit [DecidableEq d] {N : ℕ} (hN : 0 < N) {p C : ℝ} (hp : 0 < p) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (x : E) (R ε : ℝ), 0 < R → 0 < ε →
      ∀ (w : Fin N → ℕ → E → ℝ) (P : E → (Fin N → ℝ) → Prop),
      (∀ i n, eLpNorm (w i n) (ENNReal.ofReal p)
        (volume.restrict (ball x (R / (16 * √(Fintype.card d))))) ≤
          ENNReal.ofReal (C * R ^ ((Fintype.card d : ℝ) / p) * ε)) →
      (∀ i n, ContinuousOn (w i n) (ball x R)) →
      (∀ᵐ z ∂volume, z ∈ ball x R → ∃ a : Fin N → ℝ, P z a ∧
        ∀ i, Tendsto (fun n => w i n z) atTop (𝓝 (a i))) →
      ∃ z ∈ ball x R, ∃ a : Fin N → ℝ, P z a ∧ ∀ i, a i ≤ D*ε := by
  let m := Fintype.card d
  let t := 16 * √(m : ℝ)
  let V := (1/t)^m * volume.real (ball (0:E) 1)
  have hm : 0 < m := Fintype.card_pos
  have ht : 0 < t := by unfold t; positivity
  have h₀ : 0 < volume.real (ball (0:E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  have hV : 0 < V := mul_pos (pow_pos (one_div_pos.mpr ht) _) h₀
  let D := (2 * (N:ℝ) * C^p / V)^p⁻¹
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
  intro x R ε hR hε w P hw _hloc ha
  let A := ball x (R/t)
  have hA : (volume.restrict A).real univ = V * R^m := by
    unfold A V Measure.real
    rw [Measure.restrict_apply_univ, Measure.addHaar_ball_of_pos volume x (div_pos hR ht),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),finrank_euclideanSpace,
      div_pow,div_pow,one_pow]
    change R^m / t^m * _ = _
    ring
  have hsub : A ⊆ ball x R := by
    apply ball_subset_ball
    apply div_le_self hR.le
    unfold t
    linarith [Real.one_le_sqrt.mpr (Nat.one_le_cast.mpr hm)]
  have hcut : (N:ℝ) * (C * R ^ ((m : ℝ) / p) * ε)^p <
      (volume.restrict A).real univ * (D*ε)^p := by
    rw [hA, Real.mul_rpow (by positivity) hε.le, Real.mul_rpow hC.le (by positivity),
      ← Real.rpow_mul hR.le,div_mul_cancel₀ _ hp.ne',Real.rpow_natCast,
      Real.mul_rpow hD.le hε.le]
    unfold D
    rw [Real.rpow_inv_rpow (by positivity) hp.ne']
    have he : V * R^m * (2 * (N:ℝ) * C^p / V * ε^p) =
        2 * ((N:ℝ) * (C^p * R^m * ε^p)) := by field_simp
    rw [he]
    exact lt_two_mul_self (by positivity)
  have hl : ∀ᵐ z ∂volume.restrict A, ∃ a : Fin N → ℝ,
      (z ∈ ball x R ∧ P z a) ∧ ∀ i, Tendsto (fun n => w i n z) atTop (𝓝 (a i)) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae ha] with z hz h
    obtain ⟨a,hp',hlim⟩ := h (hsub hz)
    exact ⟨a,⟨hsub hz,hp'⟩,hlim⟩
  have : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  obtain ⟨z,a,⟨hz,hP⟩,ha'⟩ := finite_common_limit hp (by positivity)
    (mul_pos hD hε) w (fun z a => z ∈ ball x R ∧ P z a) hw hl hcut
  exact ⟨z,hz,a,hP,ha'⟩

end MAKH.Regularize
