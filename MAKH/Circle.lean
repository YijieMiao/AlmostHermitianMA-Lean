module

public import MAKH.CircleCoords
public import MAKH.FirstDeriv
public import Mathlib.Basic.Real.Pointwise

@[expose] public section

/-!
# The first elliptic factor of the non-Dini example in MA §5

The square elliptic curve has period one in both real coordinates.
The distance used here is the max of the two quotient distances.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Real ContDiff

namespace MAKH.Flat

variable {Ω η : ℝ → ℝ} {r₀ R κ : ℝ}

private theorem normalized_constant (hR : R ∈ Ioc (0 : ℝ) (1 / 8))
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) (Ω : ℝ → ℝ) (δ : ℝ) (N : ℕ) :
    ∃ c : ℝ, ∀ z : ℝ × ℝ, 1 / 8 ≤ ‖z‖ → normalized Ω η R δ N z = c := by
  refine ⟨-sSup (range fun w : ℝ × ℝ => δ * potential Ω η R N w.1 w.2), ?_⟩
  intro z hz
  have hρ : ‖z‖ ≤ √(z.1 ^ 2 + z.2 ^ 2) := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)))
      (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_left (sq_nonneg _)))
  have hu : potential Ω η R N z.1 z.2 = 0 := by
    unfold potential
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro i _
    apply mul_eq_zero_of_right
    apply hzero
    exact (one_le_div (mul_pos hR.1 (by positivity))).mpr
      ((mul_le_of_le_one_right hR.1.le
        (pow_le_one₀ (by norm_num) (by norm_num))).trans (hR.2.trans (hz.trans hρ)))
  rw [normalized, hu, mul_zero, zero_sub]

private theorem log_two_sided {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have h : 1 / 2 ≤ 1 + x := by linarith only [(abs_le.mp hx).1]
  have hp : 0 < 1 + x := by linarith only [h]
  apply abs_le.mpr
  constructor
  · have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv, inv_eq_one_div, div_sub_one hp.ne'] at hi
    apply neg_le.mp
    refine hi.trans ((div_le_iff₀ hp).mpr ?_)
    have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ 2 * |x| by positivity)
    linarith only [ht, neg_le_abs x]
  · linarith only [Real.log_le_sub_one_of_pos hp, le_abs_self x, abs_nonneg x]

private theorem shrink_log {a b t : ℝ} (ha : |a| ≤ 1 / 2) (hb : |b| ≤ 1 / 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |Real.log (1 + t * a) - Real.log (1 + t * b)| ≤
      |Real.log (1 + a) - Real.log (1 + b)| := by
  wlog hab : b ≤ a generalizing a b
  · rw [abs_sub_comm, abs_sub_comm (Real.log (1 + a))]
    exact this hb ha (le_of_not_ge hab)
  have h₁ : 0 < 1 + b := by linarith only [(abs_le.mp hb).1]
  have h₂ : 0 < 1 + t * b := by
    have h₀ := mul_le_mul_of_nonneg_left (abs_le.mp hb).1 ht
    linarith only [h₀, ht']
  have h₃ := add_le_add_right hab 1
  have h₄ := add_le_add_right (mul_le_mul_of_nonneg_left hab ht) 1
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h₂ h₄)),
    abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log h₁ h₃)),
    ← Real.log_div (h₂.trans_le h₄).ne' h₂.ne', ← Real.log_div (h₁.trans_le h₃).ne' h₁.ne']
  apply Real.log_le_log (div_pos (h₂.trans_le h₄) h₂)
  rw [div_le_div_iff₀ h₂ h₁]
  linarith only [mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hab)]

private theorem small_amplitude {a t : ℝ} (ha : |a| ≤ 1 / 2)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (htκ : t ≤ κ) :
    |t * a| ≤ 1 / 2 ∧ |t * a| ≤ κ ∧ |Real.log (1 + t * a)| ≤ 1 ∧
      |Real.log (1 + t * a)| ≤ κ := by
  have hu : |t * a| ≤ t * (1 / 2) := by
    rw [abs_mul, abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left ha ht
  have hm : |t * a| ≤ 1 / 2 := by linarith
  have hl := log_two_sided hm
  exact ⟨hm, by linarith, by linarith, by linarith⟩

private def complexEntry (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  laplacian (fun a b => u (a,b)) z.1 z.2 / 4

private theorem entry_mul (u : ℝ × ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    complexEntry (fun w => t * u w) z = t * complexEntry u z := by
  simp only [complexEntry, laplacian, deriv_const_mul_field']
  ring

private theorem scale_bounds {u : ℝ × ℝ → ℝ} {C t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (htκ : t ≤ κ)
    (h : ∀ z, |u z| + ‖fderiv ℝ u z‖ ≤ C ∧ |complexEntry u z| ≤ 1 / 2 ∧
      |Real.log (1 + complexEntry u z)| ≤ 1 ∧
      ∀ w, dist z w ≤ r₀ → |Real.log (1 + complexEntry u z) -
        Real.log (1 + complexEntry u w)| ≤ Ω (dist z w)) :
    ∀ z : ℝ × ℝ,
      let U := fun w => t * u w
      let B := complexEntry U
      |U z| + ‖fderiv ℝ U z‖ ≤ C ∧ |B z| ≤ 1 / 2 ∧ |B z| ≤ κ ∧
      |Real.log (1 + B z)| ≤ 1 ∧ |Real.log (1 + B z)| ≤ κ ∧
      ∀ w, dist z w ≤ r₀ → |Real.log (1 + B z) - Real.log (1 + B w)| ≤ Ω (dist z w) := by
  intro z
  dsimp only
  simp_rw [entry_mul]
  have hf : fderiv ℝ (fun w => t * u w) = t • fderiv ℝ u :=
    fderiv_const_smul_field t
  obtain ⟨h₁, h₂, h₃, h₄⟩ := small_amplitude (h z).2.1 ht ht' htκ
  refine ⟨?_, h₁, h₂, h₃, h₄, ?_⟩
  · rw [hf, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht, ← mul_add]
    exact (mul_le_of_le_one_left (by positivity) ht').trans (h z).1
  · intro w hw
    exact (shrink_log (h z).2.1 (h w).2.1 ht ht').trans ((h z).2.2.2 w hw)

private theorem transfer_bounds {u : ℝ × ℝ → ℝ} {C c : ℝ}
    (hf : Differentiable ℝ u) (hflat : ∀ z, 1 / 8 ≤ ‖z‖ → u z = c)
    (h : ∀ z, |u z| + ‖fderiv ℝ u z‖ ≤ C ∧ |complexEntry u z| ≤ 1 / 2 ∧
      |complexEntry u z| ≤ κ ∧ |Real.log (1 + complexEntry u z)| ≤ 1 ∧
      |Real.log (1 + complexEntry u z)| ≤ κ ∧
      ∀ w, dist z w ≤ r₀ → |Real.log (1 + complexEntry u z) -
        Real.log (1 + complexEntry u w)| ≤ Ω (dist z w)) :
    ∀ z : ℝ × ℝ,
      let U := lift2 (periodize u)
      let B := complexEntry U
      |U z| + ‖fderiv ℝ U z‖ ≤ C ∧ |B z| ≤ 1 / 2 ∧ |B z| ≤ κ ∧
      |Real.log (1 + B z)| ≤ 1 ∧ |Real.log (1 + B z)| ≤ κ ∧
      ∀ w, dist (wrap z) (wrap w) ≤ r₀ →
        |Real.log (1 + B z) - Real.log (1 + B w)| ≤ Ω (dist (wrap z) (wrap w)) := by
  have hB {z t : ℝ × ℝ} (he : wrap t = wrap z) (ht : ‖t‖ ≤ 3 / 4) :
      complexEntry (lift2 (periodize u)) z = complexEntry u t :=
    congrArg (· / 4) (periodize_laplacian hflat he (ht.trans_lt (by norm_num)))
  intro z U B
  have hz : ‖rep2 (wrap z)‖ ≤ 3 / 4 := (norm_rep2_le _).trans (by norm_num)
  have hz' : B z = complexEntry u (rep2 (wrap z)) := hB (wrap_rep2 _) hz
  obtain ⟨h₁, h₂, h₃, h₄, h₅, _⟩ := h (rep2 (wrap z))
  refine ⟨?_, hz'.symm ▸ h₂, hz'.symm ▸ h₃, hz'.symm ▸ h₄, hz'.symm ▸ h₅, ?_⟩
  · dsimp only [U]
    rw [periodize_fderiv hflat hf (wrap_rep2 _) (hz.trans_lt (by norm_num))]
    exact h₁
  · intro w hw
    obtain ⟨x, y, hx, hy, hnx, hny, hd⟩ := simultaneous_reps (wrap z) (wrap w)
    dsimp only [B, U]
    rw [hB hx hnx, hB hy hny, ← hd]
    exact (h x).2.2.2.2.2 y (hd.le.trans hw)

/-- The first elliptic factor of the non-Dini example. Both scalar
perturbations may be made arbitrarily small, uniformly in the truncation
index. The modulus uses quotient distance, even across a fundamental cut. -/
theorem exists_circle_example (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) (hk : 0 < κ) :
    ∃ (φ : ℕ → Two → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ N : ℕ, ContDiff ℝ ∞ (lift2 (φ N)) ∧ sSup (range (φ N)) = 0 ∧
        ∀ z : ℝ × ℝ,
          let U := lift2 (φ N)
          let B := fun w : ℝ × ℝ => laplacian (fun a b => U (a, b)) w.1 w.2 / 4
          |U z| + ‖fderiv ℝ U z‖ ≤ C ∧ |B z| ≤ 1 / 2 ∧ |B z| ≤ κ ∧
          |Real.log (1 + B z)| ≤ 1 ∧ |Real.log (1 + B z)| ≤ κ ∧
          ∀ w : ℝ × ℝ, dist (wrap z) (wrap w) ≤ r₀ →
            |Real.log (1 + B z) - Real.log (1 + B w)| ≤ Ω (dist (wrap z) (wrap w))) ∧
      Tendsto (fun N : ℕ => deriv (deriv (fun t => lift2 (φ N) (t, 0))) 0)
        atTop atTop := by
  let R := min r₀ (1 / 8 : ℝ)
  have hR : R ∈ Ioc 0 r₀ := ⟨lt_min hr (by norm_num), min_le_left _ _⟩
  have hR' : R ∈ Ioc 0 (1 / 8) := ⟨hR.1, min_le_right _ _⟩
  let η := fun t : ℝ => Real.smoothTransition (2 - 2 * t)
  have hf : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.fun_comp (by fun_prop)
  have hη : ∀ t ∈ Icc (0 : ℝ) (1 / 2), η t = 1 :=
    fun _ ht => Real.smoothTransition.one_of_one_le (by linarith [ht.2])
  have hzero : ∀ t ∈ Ici (1 : ℝ), η t = 0 :=
    fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith [show 1 ≤ t from ht])
  obtain ⟨δ, C, _, hC, hN, hlim⟩ := smooth_local_example hm hc hz hd hR hf hη hzero
  let u := normalized Ω η R δ
  let a := min 1 κ
  have ha : 0 < a := lt_min one_pos hk
  let g := fun (N : ℕ) (z : ℝ × ℝ) => a * u N z
  have hflat (N : ℕ) : ∃ c : ℝ, ∀ z, 1 / 8 ≤ ‖z‖ → g N z = c := by
    obtain ⟨c, h⟩ := normalized_constant hR' hzero Ω δ N
    exact ⟨a * c, fun z hz => congrArg (a * ·) (h z hz)⟩
  have hsup (N : ℕ) : sSup (range (u N)) = 0 := by
    have hbound (z) : u N z ≤ C :=
      (le_abs_self _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans ((hN N).2 z).1)
    let f := fun w : ℝ × ℝ => δ * potential Ω η R N w.1 w.2
    let M := sSup (range f)
    have hb : BddAbove (range f) := ⟨C + M, by
      rintro _ ⟨w, rfl⟩
      exact sub_le_iff_le_add.mp (hbound w)⟩
    have hb' : BddAbove (range (u N)) := ⟨C, by rintro _ ⟨w, rfl⟩; exact hbound w⟩
    apply le_antisymm
    · refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨w, rfl⟩
      exact sub_nonpos.mpr (le_csSup hb (mem_range_self w))
    · have hM : M ≤ sSup (range (u N)) + M := by
        refine csSup_le (range_nonempty _) ?_
        rintro _ ⟨w, rfl⟩
        exact sub_le_iff_le_add.mp (le_csSup hb' (mem_range_self w))
      exact le_of_add_le_add_right (by rw [zero_add]; exact hM)
  refine ⟨fun N => periodize (g N), C, hC, ?_, ?_⟩
  · intro N
    obtain ⟨c, h⟩ := hflat N
    have hcd : ContDiff ℝ ∞ (g N) := contDiff_const.mul (hN N).1
    refine ⟨periodize_contDiff h hcd, ?_, ?_⟩
    · rw [periodize_range h]
      change (⨆ z, a • u N z) = 0
      rw [← Real.smul_iSup_of_nonneg ha.le]
      change a • sSup (range (u N)) = 0
      rw [hsup N, smul_zero]
    · exact transfer_bounds (hcd.differentiable (by simp)) h
        (scale_bounds ha.le (min_le_left _ _) (min_le_right _ _) (hN N).2)
  · refine (hlim.const_mul_atTop ha).congr' (Eventually.of_forall fun N => ?_)
    obtain ⟨c, h⟩ := hflat N
    dsimp only
    rw [periodize_center_xx h]
    simp only [g, u, deriv_const_mul_field']

end MAKH.Flat
