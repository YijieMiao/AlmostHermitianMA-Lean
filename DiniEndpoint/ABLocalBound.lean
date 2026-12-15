module

public import DiniEndpoint.ABLocalCenter

/-! Uniform bounds on the actual normalized increments. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart

set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {j : E →L[ℝ] E} {A : E →L[ℝ] E →L[ℝ] ℝ}
  {Ω : ℝ → ℝ} {R ε : ℝ} {n : ℕ}

/-- A coarse growth bound suffices for uniform convergence of the potentials. -/
theorem Plane.size (d : Plane j A)
    (hs : ∀ X Y, A X Y = -A Y X) (hj : ∀ X, j (j X) = -X)
    (ht : ∀ X Y, A (j X) (j Y) = A X Y) (ha : ∀ X, X ≠ 0 → 0 < A X (j X))
    (n : ℕ) (hd : ∀ i, ε * Ω (radius R i) ∈ Icc 0 1) (i : ℕ) (X : E) :
    d.model (stretch n Ω R ε) (shrink n Ω R ε) i X ∈
      Icc 0 ((1+(i:ℝ)) * (‖A‖ * ‖j‖ / 2) * ‖X‖ ^ 2) := by
  have h₁ : 0 ≤ d.γ * d.proj X :=
    mul_nonneg d.pos.le (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have h₂ := d.projection_le hs hj ht ha X
  obtain ⟨hm,hM⟩ := mass_interval hd i
  have h (r : ℝ) (hr : r ≤ 1) : mass Ω R ε i ^ r ∈ Icc 0 (1+(i:ℝ)) :=
    ⟨Real.rpow_nonneg (zero_le_one.trans hm) _,(Real.rpow_le_rpow_of_exponent_le hm hr).trans
      ((Real.rpow_one _).le.trans hM)⟩
  have hl : stretch n Ω R ε i ∈ Icc 0 (1+(i:ℝ)) :=
    h _ (sub_le_self _ (by positivity))
  have ht' : shrink n Ω R ε i ∈ Icc 0 (1+(i:ℝ)) :=
    h (-1 / (n:ℝ)) ((div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)).trans zero_le_one)
  have hu : A X (j X) ≤ ‖A‖ * ‖j‖ * ‖X‖^2 := by
    calc
      _ ≤ ‖A X (j X)‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ‖A X‖ * ‖j X‖ := (A X).le_opNorm _
      _ ≤ ‖A‖ * ‖X‖ * (‖j‖ * ‖X‖) :=
        mul_le_mul (A.le_opNorm _) (j.le_opNorm _) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Plane.model,mul_right_comm d.γ]
  refine ⟨add_nonneg (mul_nonneg h₁ hl.1) (mul_nonneg ht'.1 h₂),?_⟩
  have h₃ := mul_le_mul_of_nonneg_left hl.2 h₁
  have h₄ := mul_le_mul_of_nonneg_right ht'.2 h₂
  have h₅ := mul_le_mul_of_nonneg_left hu (show (0:ℝ) ≤ 1+(i:ℝ) by positivity)
  linarith only [h₃,h₄,h₅]

theorem radius_linear (hR : 0 < R) (i : ℕ) :
    (2+(i:ℝ)) * radius R i ≤ 2*R := by
  induction i with
  | zero => simp [radius]
  | succ i ih =>
    have he : radius R (i+1) = radius R i * (1/4) := by simp [radius,pow_succ,mul_assoc]
    rw [he, Nat.cast_succ]
    refine le_trans ?_ ih
    rw [mul_comm (radius R i) (1/4),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) i]) (radius_pos hR i).le

variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  {o : M} {Q : ℕ → E → ℝ} {u : M → ℝ} {C : ℝ}

theorem correction_bound (hR : 0 < R) (hc : 0 ≤ C)
    (hq : ∀ (i : ℕ) (X : E), Q i X ∈ Icc 0 ((1+(i:ℝ)) * C * ‖X‖^2)) (i : ℕ) (p : M) :
    |correction o R Q i p| ≤ 2 * R * C * radius R i := by
  have hr := radius_pos hR i
  by_cases hp : p ∈ (chartAt E o).source
  · let X := chartAt E o p - chartAt E o o
    rw [correction,ite_eq_left hp]
    by_cases hx : radius R i ≤ ‖X‖
    · rw [bumpTerm_outer hR Q i hx,abs_zero]
      positivity
    have he (k : ℕ) (hk : k ≤ i + 1) : Q k X ≤ 2 * R * C * radius R i := by
      calc
        Q k X ≤ (1+k) * C * ‖X‖^2 := (hq _ _).2
        _ ≤ (2+i) * C * (radius R i)^2 := by
          have hle : (1:ℝ) + k ≤ 2+i := by exact_mod_cast (show 1+k ≤ 2+i by omega)
          gcongr
          exact le_of_not_ge hx
        _ = ((2+i) * radius R i) * C * radius R i := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (radius_linear hR i) hc) hr.le
    rw [bumpTerm,abs_mul,abs_of_nonneg (unitBump E).nonneg]
    refine (mul_le_of_le_one_left (abs_nonneg _) (unitBump E).le_one).trans (abs_le.mpr ?_)
    exact ⟨by linarith only [(hq (i+1) X).1,he i (by omega)],
      by linarith only [(hq i X).1,he (i+1) le_rfl]⟩
  · rw [correction,ite_eq_right hp,abs_zero]
    positivity

variable [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]
local notation "I₀" => 𝓘(ℝ,E)

theorem normalized_max (hR : 0 < R) (hf : Fits E o R) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hq : ∀ i, ContDiff ℝ ∞ (Q i)) (k : ℕ) :
    IsGreatest (range (normalized u o R Q k)) 0 := by
  let _ : Nonempty M := ⟨o⟩
  have h := isCompact_range (raw_smooth hR hf hu hq k).continuous
  obtain ⟨p,hp⟩ := h.sSup_mem (range_nonempty _)
  refine ⟨⟨p,sub_eq_zero.mpr hp⟩,?_⟩
  rintro _ ⟨q,rfl⟩
  exact sub_nonpos.mpr (le_csSup h.bddAbove (mem_range_self q))

theorem normalized_bound (hR : 0 < R) (hf : Fits E o R) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hq : ∀ i, ContDiff ℝ ∞ (Q i)) (hc : 0 ≤ C)
    (hs : ∀ (i : ℕ) (X : E), Q i X ∈ Icc 0 ((1+(i:ℝ)) * C * ‖X‖^2)) (i : ℕ) (p : M) :
    |normalized u o R Q (i+1) p - normalized u o R Q i p| ≤ 4*R*C*radius R i := by
  obtain ⟨⟨x,hx⟩,h⟩ := normalized_max hR hf hu hq i
  obtain ⟨⟨y,hy⟩,h'⟩ := normalized_max hR hf hu hq (i+1)
  have he (z : M) := increment u o R Q i z p
  simp only [centered,Pi.sub_apply] at he
  have ha (z : M) := abs_le.mp (correction_bound (o:=o) hR hc hs i z)
  exact abs_le.mpr ⟨by linarith only [he y,hy,h (mem_range_self y),(ha p).1,(ha y).2],
    by linarith only [he x,hx,h' (mem_range_self x),(ha p).2,(ha x).1]⟩

end MAKH.ABSharp
