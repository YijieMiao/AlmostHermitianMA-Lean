module

public import MAKH.Gauge
public import MAKH.Holder

@[expose] public section

open Set MeasureTheory Filter Topology

namespace MAKH

/-- The convention on moduli in MA, lines 174–179. The function is not
assumed concave, subadditive, doubling, or continuous away from zero. -/
def IsDataModulus {X : Type*} [PseudoMetricSpace X] (F : X → ℝ) (Ω : ℝ → ℝ) (R : ℝ) : Prop :=
  0 < R ∧ R ≤ 1 ∧ (∀ t ∈ Icc 0 R, 0 ≤ Ω t) ∧ MonotoneOn Ω (Icc 0 R) ∧
    Ω 0 = 0 ∧ Tendsto Ω (𝓝[>] 0) (𝓝 0) ∧
    ∀ x y, dist x y ≤ R → |F x - F y| ≤ Ω (dist x y)

/-- Finiteness of the Dini integral of the indicated order. -/
def DiniAt (Ω : ℝ → ℝ) (R p : ℝ) : Prop :=
  IntegrableOn (fun t => (Ω t) ^ p / t) (Ioc 0 R)

theorem dini_one {Ω : ℝ → ℝ} {R : ℝ} :
    DiniAt Ω R 1 ↔ IntegrableOn (fun t => Ω t / t) (Ioc 0 R) := by
  simp [DiniAt]

theorem dini_half {Ω : ℝ → ℝ} {R : ℝ} :
    DiniAt Ω R (1/2) ↔ IntegrableOn (fun t => √(Ω t) / t) (Ioc 0 R) := by
  simp [DiniAt, Real.sqrt_eq_rpow]

variable {R : ℝ} {Ω : ℝ → ℝ}

private theorem dyadic {f : ℝ → ℝ} (h : 0 < R) (hm : MonotoneOn f (Ioc 0 R))
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ f t) :
    IntegrableOn (fun t => f t / t) (Ioc 0 R) ↔ Summable (fun i : ℕ => f (R * (1/2) ^ i)) :=
  dini_iff_summable_geometric h (by norm_num) (by norm_num) hm hn

theorem dini_half_implies_one (h : 0 < R) (hm : MonotoneOn Ω (Ioc 0 R))
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t) (hi : DiniAt Ω R (1/2)) : DiniAt Ω R 1 := by
  have hs := (dyadic (f := fun t => √(Ω t)) h (fun _ hx _ hy hxy =>
    Real.sqrt_le_sqrt (hm hx hy hxy)) (fun _ _ => Real.sqrt_nonneg _)).mp (dini_half.mp hi)
  apply dini_one.mpr
  apply (dyadic h hm hn).mpr
  have hmem (i : ℕ) : R * (1/2:ℝ)^i ∈ Ioc 0 R :=
    ⟨by positivity, mul_le_of_le_one_right h.le (pow_le_one₀ (by norm_num) (by norm_num))⟩
  refine (hs.mul_right (√(Ω R))).of_nonneg_of_le (fun i => hn _ (hmem i)) ?_
  intro i
  have he := Real.sqrt_le_sqrt (hm (hmem i) ⟨h,le_rfl⟩ (hmem i).2)
  exact (Real.mul_self_sqrt (hn _ (hmem i))).symm.le.trans
    (mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _))

/-- The two inputs of Lemma 2.2, separately for ordinary and square-root
Dini. Even a modulus with jumps is allowed. -/
theorem scale_inputs (h : 0 < R) (hm : MonotoneOn Ω (Ioc 0 R))
    (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t) :
    let good := fun ρ : ℝ → ℝ => MonotoneOn ρ (Ioc 0 R) ∧ (∀ t ∈ Ioc 0 R, √t ≤ ρ t) ∧
      IntegrableOn (fun t => ρ t / t) (Ioc 0 R)
    (DiniAt Ω R 1 → good (fun t => Ω t + √t)) ∧
    (DiniAt Ω R (1/2) → good (fun t => √(Ω t + t))) := by
  have hsr : IntegrableOn (fun t => √t / t) (Ioc 0 R) := by
    simpa using (holder_root_dini (by norm_num : (0:ℝ) ≤ 1) h
      (by norm_num : (0:ℝ) < 1)).1
  constructor
  · intro hi
    refine ⟨fun _ hx _ hy hxy => add_le_add (hm hx hy hxy) (Real.sqrt_le_sqrt hxy),
      fun t ht => le_add_of_nonneg_left (hn t ht), ?_⟩
    refine IntegrableOn.congr_fun ((dini_one.mp hi).add hsr) ?_ measurableSet_Ioc
    intro x _
    simp [add_div]
  · intro hi
    have hm' : MonotoneOn (fun t => √(Ω t + t)) (Ioc 0 R) :=
      fun _ hx _ hy hxy => Real.sqrt_le_sqrt (add_le_add (hm hx hy hxy) hxy)
    refine ⟨hm',fun t ht => Real.sqrt_le_sqrt (le_add_of_nonneg_left (hn t ht)),?_⟩
    have h1 := (dyadic (f := fun t => √(Ω t)) h (fun _ hx _ hy hxy =>
      Real.sqrt_le_sqrt (hm hx hy hxy)) (fun _ _ => Real.sqrt_nonneg _)).mp (dini_half.mp hi)
    have h2 := (dyadic (f := Real.sqrt) h (fun _ _ _ _ hxy => Real.sqrt_le_sqrt hxy)
      (fun _ _ => Real.sqrt_nonneg _)).mp hsr
    apply (dyadic h hm' (fun _ _ => Real.sqrt_nonneg _)).mpr
    refine (h1.add h2).of_nonneg_of_le (fun _ => Real.sqrt_nonneg _) ?_
    intro i
    have sq (x y : ℝ) : √(x+y) ≤ √x + √y := by
      apply Real.sqrt_le_iff.mpr
      have hx := (Real.sqrt_le_iff.mp (le_refl (√x))).2
      have hy := (Real.sqrt_le_iff.mp (le_refl (√y))).2
      refine ⟨by positivity, ?_⟩
      nlinarith only [hx, hy, mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]
    exact sq _ _

end MAKH
