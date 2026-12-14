module

public import MAKH.CircleBase
public import MAKH.Center

@[expose] public section

/-!
# Real coordinates on the square elliptic curve

We choose representatives jointly when comparing two points. The midpoint
of a shortest segment can be represented in the square of radius 1/2.
Both endpoints then lie in the square of radius 3/4, which is strictly
inside the region of agreement for the periodized functions used below.
-/

noncomputable section

open Set Filter Topology
open scoped Real ContDiff

namespace MAKH.Flat

theorem wrap_add (x y : ℝ × ℝ) : wrap (x + y) = wrap x + wrap y := by
  ext <;> simp [wrap]

theorem wrap_sub (x y : ℝ × ℝ) : wrap (x - y) = wrap x - wrap y := by
  ext <;> simp [wrap]

private theorem scalar_rep (t : Circle) : ∃ a : ℝ, (a : Circle) = t ∧ |a| = ‖t‖ := by
  obtain ⟨x⟩ := t
  change ∃ a : ℝ, (a : Circle) = (x : Circle) ∧ |a| = ‖(x : Circle)‖
  refine ⟨x - round x, ?_, UnitAddCircle.norm_eq.symm⟩
  have hn : (((round x : ℤ) : ℝ) : Circle) = 0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨round x, by simp⟩
  rw [AddCircle.coe_sub, hn, sub_zero]

theorem exists_rep (z : Two) : ∃ a : ℝ × ℝ, wrap a = z ∧ ‖a‖ = ‖z‖ := by
  obtain ⟨x, hx, hnx⟩ := scalar_rep z.1
  obtain ⟨y, hy, hny⟩ := scalar_rep z.2
  exact ⟨(x, y), Prod.ext hx hy,
    by simp only [Prod.norm_def, Real.norm_eq_abs, hnx, hny]⟩

/-- A shortest representative. No regularity of this section is required. -/
def rep2 (z : Two) : ℝ × ℝ := (exists_rep z).choose

theorem wrap_rep2 (z : Two) : wrap (rep2 z) = z := (exists_rep z).choose_spec.1

theorem norm_rep2 (z : Two) : ‖rep2 z‖ = ‖z‖ := (exists_rep z).choose_spec.2

theorem wrap_surjective : Function.Surjective wrap := fun z => ⟨rep2 z, wrap_rep2 z⟩

theorem norm_rep2_le (z : Two) : ‖rep2 z‖ ≤ 1 / 2 := by
  rw [norm_rep2, Prod.norm_def]
  have h (x : Circle) : ‖x‖ ≤ 1 / 2 := by
    simpa using (AddCircle.norm_le_half_period (1 : ℝ) (x := x) one_ne_zero)
  exact max_le (h _) (h _)

private theorem small_zero {x : ℝ} (h : (x : Circle) = 0) (hx : ‖x‖ < 1) : x = 0 := by
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp h
  rw [zsmul_eq_mul, mul_one] at hn
  subst x
  rw [Real.norm_eq_abs, abs_lt] at hx
  by_cases he : n = 0
  · simp [he]
  rcases Int.cast_le_neg_one_or_one_le_cast_of_ne_zero ℝ he with h | h <;> linarith

theorem wrap_injective_of_dist_lt_one {x y : ℝ × ℝ} (he : wrap x = wrap y)
    (hd : dist x y < 1) : x = y := by
  have hz : wrap (x - y) = 0 := by rw [wrap_sub, he, sub_self]
  rw [dist_eq_norm, Prod.norm_def, max_lt_iff] at hd
  apply sub_eq_zero.mp
  exact Prod.ext (small_zero (congrArg Prod.fst hz) hd.1)
    (small_zero (congrArg Prod.snd hz) hd.2)

/-- Choose the midpoint first. Both endpoints of the lifted shortest
segment then lie in the larger square, even when a cut is crossed. -/
theorem simultaneous_reps (x y : Two) :
    ∃ u v : ℝ × ℝ, wrap u = x ∧ wrap v = y ∧ ‖u‖ ≤ 3 / 4 ∧ ‖v‖ ≤ 3 / 4 ∧
      dist u v = dist x y := by
  let d := rep2 (y - x)
  let a := (1 / 2 : ℝ) • d
  let m := rep2 (x + wrap a)
  have hm : wrap m = x + wrap a := wrap_rep2 _
  have hm' : ‖m‖ ≤ 1 / 2 := norm_rep2_le _
  have hd : a + a = d := by
    dsimp only [a]
    rw [← add_smul, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul]
  have ha : ‖a‖ ≤ 1 / 4 := by
    rw [show a = (1 / 2 : ℝ) • d from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [show ‖d‖ ≤ 1 / 2 from norm_rep2_le _]
  refine ⟨m - a, m + a, ?_, ?_, ?_, ?_, ?_⟩
  · rw [wrap_sub, hm, add_sub_cancel_right]
  · rw [wrap_add, hm, add_assoc, ← wrap_add, hd, show wrap d = y - x from wrap_rep2 _]
    abel
  · linarith only [norm_sub_le m a, hm', ha]
  · linarith only [norm_add_le m a, hm', ha]
  · rw [dist_comm, dist_eq_norm, show m + a - (m - a) = a + a by abel, hd,
      dist_comm x y, dist_eq_norm]
    exact norm_rep2 _

/-- Periodization by nearest representatives. -/
def periodize (f : ℝ × ℝ → ℝ) (z : Two) : ℝ := f (rep2 z)

variable {f : ℝ × ℝ → ℝ} {c : ℝ}

/-- A function constant outside the square of radius 1/8 equals its
periodization throughout the open square of radius 7/8. -/
theorem periodize_eq (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c) {x : ℝ × ℝ}
    (hx : ‖x‖ < 7 / 8) : periodize f (wrap x) = f x := by
  unfold periodize
  by_cases h : dist (rep2 (wrap x)) x < 1
  · rw [wrap_injective_of_dist_lt_one (wrap_rep2 _) h]
  have h₁ := norm_rep2_le (wrap x)
  rw [dist_eq_norm] at h
  have h₂ := norm_sub_le (rep2 (wrap x)) x
  rw [hc _ (by linarith), hc x (by linarith)]

theorem periodize_range (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c) :
    range (periodize f) = range f := by
  apply Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨rep2 z, rfl⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : ‖x‖ < 7 / 8
  · exact ⟨wrap x, periodize_eq hc hx⟩
  let a : ℝ × ℝ := (1 / 2, 0)
  have ha : ‖a‖ = 1 / 2 := by norm_num [a, Prod.norm_def]
  refine ⟨wrap a, ?_⟩
  rw [periodize_eq hc (by linarith : ‖a‖ < 7 / 8), hc a (by linarith), hc x (by linarith)]

private theorem lift_eq_translation (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c)
    {z t : ℝ × ℝ} (he : wrap t = wrap z) (ht : ‖t‖ < 7 / 8) :
    lift2 (periodize f) =ᶠ[𝓝 z] fun w => f (w + (t - z)) := by
  have h : ContinuousAt (fun w : ℝ × ℝ => ‖w + (t - z)‖) z := by fun_prop
  have hz : ‖z + (t - z)‖ < 7 / 8 := by rwa [add_sub_cancel]
  filter_upwards [h.eventually_lt continuousAt_const hz] with w hw
  have hw' : wrap (w + (t - z)) = wrap w := by
    rw [wrap_add, wrap_sub, he, sub_self, add_zero]
  change periodize f (wrap w) = f (w + (t - z))
  exact (congrArg (periodize f) hw').symm.trans (periodize_eq hc hw)

/-- Every point of the periodic representative has a neighborhood on
which it is a translate of the original function. -/
theorem periodize_contDiff {n : ℕ∞ω} (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c)
    (hf : ContDiff ℝ n f) : ContDiff ℝ n (lift2 (periodize f)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have ht : ‖rep2 (wrap z)‖ < 7 / 8 :=
    (norm_rep2_le _).trans_lt (by norm_num)
  have h : ContDiff ℝ n (fun w : ℝ × ℝ => f (w + (rep2 (wrap z) - z))) := by fun_prop
  exact h.contDiffAt.congr_of_eventuallyEq (lift_eq_translation hc (wrap_rep2 _) ht)

theorem periodize_fderiv (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c)
    (hf : Differentiable ℝ f) {z t : ℝ × ℝ} (he : wrap t = wrap z) (ht : ‖t‖ < 7 / 8) :
    fderiv ℝ (lift2 (periodize f)) z = fderiv ℝ f t := by
  rw [(lift_eq_translation hc he ht).fderiv_eq]
  have h := (hf (z + (t - z))).hasFDerivAt.comp z
    ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (t - z))
  exact h.fderiv.trans (by rw [add_sub_cancel, ContinuousLinearMap.comp_id])

private theorem second_shift (g : ℝ → ℝ) (a x : ℝ) :
    deriv (deriv (fun t => g (t + a))) x = deriv (deriv g) (x + a) := by
  have h : deriv (fun t => g (t + a)) = fun t => deriv g (t + a) :=
    funext fun t => deriv_comp_add_const g a t
  rw [h, deriv_comp_add_const]

private theorem second_x (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c)
    {z t : ℝ × ℝ} (he : wrap t = wrap z) (ht : ‖t‖ < 7 / 8) :
    deriv (deriv (fun a => lift2 (periodize f) (a, z.2))) z.1 =
      deriv (deriv (fun a => f (a, t.2))) t.1 := by
  have h : Tendsto (fun a : ℝ => (a, z.2)) (𝓝 z.1) (𝓝 z) :=
    (show ContinuousAt (fun a : ℝ => (a, z.2)) z.1 by fun_prop).tendsto
  have hx := (lift_eq_translation hc he ht).comp_tendsto h
  have hx' : (fun a => lift2 (periodize f) (a, z.2)) =ᶠ[𝓝 z.1]
      fun a => f (a + (t.1 - z.1), t.2) := by
    filter_upwards [hx] with a ha
    simpa only [Function.comp_apply, Prod.mk_add_mk, Prod.sub_def, add_sub_cancel] using ha
  rw [hx'.deriv.deriv_eq, second_shift (fun a => f (a, t.2)), add_sub_cancel]

theorem periodize_laplacian (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c)
    {z t : ℝ × ℝ} (he : wrap t = wrap z) (ht : ‖t‖ < 7 / 8) :
    laplacian (fun a b => lift2 (periodize f) (a, b)) z.1 z.2 =
      laplacian (fun a b => f (a, b)) t.1 t.2 := by
  have h : Tendsto (fun b : ℝ => (z.1, b)) (𝓝 z.2) (𝓝 z) :=
    (show ContinuousAt (fun b : ℝ => (z.1, b)) z.2 by fun_prop).tendsto
  have hy := (lift_eq_translation hc he ht).comp_tendsto h
  have hy' : (fun b => lift2 (periodize f) (z.1, b)) =ᶠ[𝓝 z.2]
      fun b => f (t.1, b + (t.2 - z.2)) := by
    filter_upwards [hy] with b hb
    simpa only [Function.comp_apply, Prod.mk_add_mk, Prod.sub_def, add_sub_cancel] using hb
  rw [laplacian, laplacian, second_x hc he ht, hy'.deriv.deriv_eq,
    second_shift (fun b => f (t.1, b)), add_sub_cancel]

theorem periodize_center_xx (hc : ∀ x, 1 / 8 ≤ ‖x‖ → f x = c) :
    deriv (deriv (fun t => lift2 (periodize f) (t, 0))) 0 =
      deriv (deriv (fun t => f (t, 0))) 0 :=
  second_x hc (z := (0,0)) (t := (0,0)) rfl (by norm_num [Prod.norm_def])

end MAKH.Flat
