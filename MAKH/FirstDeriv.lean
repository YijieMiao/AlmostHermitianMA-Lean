module

public import MAKH.Center
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

/-!
# Uniform C¹ estimates for the finite local potentials in MA §5

The constants controlling the rescaled terms are chosen before the radii,
the modulus and the truncation. We use the operator norm of the Fréchet
derivative on the product of the two real axes.
-/

noncomputable section

open Set Filter MeasureTheory Topology
open scoped Real NNReal

namespace MAKH.Flat

variable {ω η : ℝ → ℝ} {R r₀ : ℝ}

/-- A single term before multiplication by the modulus. -/
def dilate (η : ℝ → ℝ) (r : ℝ) (z : ℝ × ℝ) : ℝ :=
  r ^ 2 * profile η (z.1 / r) (z.2 / r)

/-- Express the original finite sum as a sum of scaled copies of a fixed function. -/
theorem potential_decomposition (ω η : ℝ → ℝ) (hR : 0 < R) (N : ℕ) :
    (fun z : ℝ × ℝ => potential ω η R N z.1 z.2) =
      fun z => ∑ i ∈ Finset.range (N + 1),
        ω (R * (1 / 2) ^ i) * dilate η (R * (1 / 2) ^ i) z := by
  ext z
  unfold potential
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  let r := R * (1 / 2) ^ i
  have hr : 0 < r := by dsimp only [r]; positivity
  change (z.1 ^ 2 - z.2 ^ 2) * (ω r * η (√(z.1 ^ 2 + z.2 ^ 2) / r)) = ω r * dilate η r z
  rw [dilate, profile, div_pow, div_pow, ← add_div, Real.sqrt_div (by positivity),
    Real.sqrt_sq hr.le, ← sub_div, ← mul_assoc (r ^ 2), mul_div_cancel₀ _ (pow_ne_zero _ hr.ne')]
  dsimp only [r]
  ring

private theorem cd_profile {n : WithTop ℕ∞} (hf : ContDiff ℝ n η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) :
    ContDiff ℝ n (fun z : ℝ × ℝ => profile η z.1 z.2) := by
  rw [contDiff_iff_contDiffAt]
  let q := fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2
  have hq : ContDiff ℝ n q := by unfold q; fun_prop
  intro z
  have hpol : ContDiffAt ℝ n (fun w : ℝ × ℝ => w.1 ^ 2 - w.2 ^ 2) z := by fun_prop
  by_cases h : 0 < q z
  · exact hpol.mul (hf.contDiffAt.fun_comp z (hq.contDiffAt.sqrt h.ne'))
  have he : √(q z) < 1 / 2 := by
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]
    norm_num
  apply hpol.congr_of_eventuallyEq
  filter_upwards [hq.continuous.continuousAt.sqrt.eventually_lt continuousAt_const he] with w hw
  rw [profile, hη _ ⟨Real.sqrt_nonneg _, hw.le⟩, mul_one]

private theorem cd_dilate {n : WithTop ℕ∞} (hf : ContDiff ℝ n η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (r : ℝ) :
    ContDiff ℝ n (dilate η r) := by
  have hs : ContDiff ℝ n (fun z : ℝ × ℝ => (z.1 / r, z.2 / r)) := by
    simp only [div_eq_mul_inv]
    fun_prop
  exact (contDiff_const (c := r ^ 2)).mul ((cd_profile hf hη).fun_comp hs)

/-- The regularity of the cutoff passes to the whole potential, including
the origin and both cutoff circles, for any order up to smoothness. -/
theorem potential_contDiff {n : WithTop ℕ∞} (hf : ContDiff ℝ n η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1) (ω : ℝ → ℝ) (hR : 0 < R) (N : ℕ) :
    ContDiff ℝ n (fun z : ℝ × ℝ => potential ω η R N z.1 z.2) := by
  rw [potential_decomposition ω η hR N]
  apply ContDiff.sum
  intro i _
  exact contDiff_const.mul (cd_dilate hf hη _)

/-- Each single term contributes O(r²) to the potential and O(r) to the
real gradient. The constant depends only on η. -/
theorem dilate_bounds (hf : ContDiff ℝ 1 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ, 0 < r → ∀ z : ℝ × ℝ,
      |dilate η r z| ≤ C * r ^ 2 ∧ ‖fderiv ℝ (dilate η r) z‖ ≤ C * r := by
  let b := fun z : ℝ × ℝ => profile η z.1 z.2
  have hc : ContDiff ℝ 1 b := cd_profile hf hη
  have hs : HasCompactSupport b := by
    have hI : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
    apply HasCompactSupport.of_support_subset_isCompact (hI.prod hI)
    intro z hz
    have hu : √(z.1 ^ 2 + z.2 ^ 2) < 1 := by
      by_contra! h
      exact hz (by simp [b, profile, hzero _ h])
    have ht := (Real.sqrt_lt (by positivity) zero_le_one).mp hu
    simp only [mem_prod, mem_Icc]
    constructor <;> constructor <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]
  obtain ⟨A, hA⟩ := hs.exists_bound_of_continuous hc.continuous
  obtain ⟨B, hB⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  let C : ℝ := max A B
  have hBC : (B : ℝ) ≤ C := le_max_right _ _
  have hC := (NNReal.coe_nonneg B).trans hBC
  refine ⟨C, hC, ?_⟩
  intro r hr z
  have he (w : ℝ × ℝ) : dilate η r w = r ^ 2 * b (r⁻¹ • w) := by
    simp only [dilate, b, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inv_mul_eq_div]
  constructor
  · rw [he, abs_mul, abs_of_nonneg (sq_nonneg r), mul_comm C]
    exact mul_le_mul_of_nonneg_left ((Real.norm_eq_abs _).symm.le.trans
      ((hA _).trans (le_max_left _ _))) (sq_nonneg _)
  · let K : ℝ≥0 := ⟨C * r, mul_nonneg hC hr.le⟩
    have hl : LipschitzWith K (dilate η r) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      change _ ≤ C * r * dist x y
      rw [he, he, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _),
        ← Real.dist_eq]
      refine (mul_le_mul_of_nonneg_left (hB.dist_le_mul _ _) (sq_nonneg r)).trans ?_
      rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
      calc
        _ = (B : ℝ) * r * dist x y := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hr.le) dist_nonneg
    exact norm_fderiv_le_of_lipschitz ℝ hl

private theorem sum_radii (hR : 0 < R) (N : ℕ) :
    ∑ i ∈ Finset.range (N + 1), R * (1 / 2) ^ i ≤ 2 * R := by
  rw [← Finset.mul_sum, mul_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hR.le
  rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
  rw [div_le_iff_of_neg (by norm_num)]
  linarith only [show 0 ≤ (1 / 2 : ℝ) ^ (N + 1) by positivity]

/-- Uniform bounds on the function and its Fréchet derivative before
normalization. The geometric series gives the factor 2 in both bounds. -/
theorem potential_c1 (hf : ContDiff ℝ 1 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : ℝ → ℝ) (R : ℝ), 0 < R →
      MonotoneOn ω (Ioc 0 R) → (∀ t ∈ Ioc 0 R, 0 ≤ ω t) →
      ∀ (N : ℕ) (z : ℝ × ℝ),
        let U := fun w : ℝ × ℝ => potential ω η R N w.1 w.2
        |U z| ≤ 2 * C * ω R * R ^ 2 ∧ ‖fderiv ℝ U z‖ ≤ 2 * C * ω R * R := by
  obtain ⟨C, hC, hbound⟩ := dilate_bounds hf hη hzero
  refine ⟨C, hC, ?_⟩
  intro ω R hR hm hn N z U
  let r : ℕ → ℝ := fun i => R * (1 / 2) ^ i
  let S := Finset.range (N + 1)
  have hmem (i : ℕ) : r i ∈ Ioc 0 R :=
    ⟨mul_pos hR (by positivity), mul_le_of_le_one_right hR.le
      (pow_le_one₀ (by norm_num) (by norm_num))⟩
  have hω : 0 ≤ ω R := hn R ⟨hR, le_rfl⟩
  have hw (i : ℕ) : |ω (r i)| ≤ ω R := by
    rw [abs_of_nonneg (hn _ (hmem i))]
    exact hm (hmem i) ⟨hR, le_rfl⟩ (hmem i).2
  have hsum (K : ℝ) (hK : 0 ≤ K) :
      (∑ i ∈ S, K * r i) ≤ K * (2 * R) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_radii hR N) hK
  have he : U = fun w => ∑ i ∈ S, ω (r i) * dilate η (r i) w :=
    potential_decomposition ω η hR N
  rw [he]
  constructor
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ S, ω R * C * R * r i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        have hr := (hmem i).1
        have hb := (hbound (r i) hr z).1
        have hsq : (r i) ^ 2 ≤ R * r i := by
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hmem i).2 hr.le
        refine (mul_le_mul (hw i)
          (hb.trans (mul_le_mul_of_nonneg_left hsq hC)) (abs_nonneg _) hω).trans_eq ?_
        ring
      _ ≤ _ := (hsum _ (by positivity)).trans_eq (by ring)
  · have hd (i : ℕ) : DifferentiableAt ℝ (dilate η (r i)) z :=
      (cd_dilate hf hη _).differentiable one_ne_zero _
    rw [fderiv_fun_sum (A := fun i w => ω (r i) * dilate η (r i) w)
      (fun i _ => (hd i).const_mul _)]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ S, ω R * C * r i := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [fderiv_const_mul (hd i), norm_smul, Real.norm_eq_abs, mul_assoc (ω R)]
        exact mul_le_mul (hw i) (hbound (r i) (hmem i).1 z).2 (norm_nonneg _) hω
      _ ≤ _ := (hsum _ (by positivity)).trans_eq (by ring)

/-- Normalization by the actual supremum over the plane. -/
def normalized (ω η : ℝ → ℝ) (R δ : ℝ) (N : ℕ) (z : ℝ × ℝ) : ℝ :=
  δ * potential ω η R N z.1 z.2 -
    sSup (Set.range (fun w : ℝ × ℝ => δ * potential ω η R N w.1 w.2))

/-- Uniform C¹ bound after scaling and subtraction of the supremum. The
constant works for all truncations and every scaling factor. -/
theorem normalized_c1 (hf : ContDiff ℝ 1 η)
    (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) (hR : 0 < R)
    (hm : MonotoneOn ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ ω t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) (N : ℕ) (z : ℝ × ℝ),
      |normalized ω η R δ N z| + ‖fderiv ℝ (normalized ω η R δ N) z‖ ≤ |δ| * C := by
  obtain ⟨K, hK, hest⟩ := potential_c1 hf hη hzero
  let A := 2 * K * ω R * R ^ 2
  let B := 2 * K * ω R * R
  have hω := hn R ⟨hR, le_rfl⟩
  refine ⟨2 * A + B, by dsimp only [A, B]; positivity, ?_⟩
  intro δ N z
  let U := fun w : ℝ × ℝ => potential ω η R N w.1 w.2
  let S := Set.range fun w : ℝ × ℝ => δ * U w
  have hU (w) : |δ * U w| ≤ |δ| * A := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hest ω R hR hm hn N w).1 (abs_nonneg _)
  have hupper : ∀ a ∈ S, a ≤ |δ| * A := by
    rintro _ ⟨w, rfl⟩
    exact (le_abs_self _).trans (hU w)
  have hsup : |sSup S| ≤ |δ| * A :=
    abs_le.mpr ⟨(abs_le.mp (hU z)).1.trans
      (le_csSup ⟨_, hupper⟩ (show δ * U z ∈ S from ⟨z, rfl⟩)),
      csSup_le (Set.range_nonempty _) hupper⟩
  have hdz : DifferentiableAt ℝ U z :=
    (potential_contDiff hf hη ω hR N).differentiable one_ne_zero z
  change |δ * U z - sSup S| +
    ‖fderiv ℝ (fun w => δ * U w - sSup S) z‖ ≤ _
  rw [fderiv_sub_const, fderiv_const_mul hdz, norm_smul, Real.norm_eq_abs]
  exact (add_le_add ((abs_sub _ _).trans (add_le_add (hU z) hsup))
    (mul_le_mul_of_nonneg_left (show ‖fderiv ℝ U z‖ ≤ B from (hest ω R hR hm hn N z).2)
      (abs_nonneg δ))).trans_eq (by ring)

/-- Both real second derivatives commute with the normalization. -/
theorem normalized_laplacian (ω η : ℝ → ℝ) (R δ : ℝ) (N : ℕ) (x y : ℝ) :
    laplacian (fun a b => normalized ω η R δ N (a, b)) x y / 4 =
      δ * (laplacian (potential ω η R N) x y / 4) := by
  simp only [laplacian, normalized, deriv_sub_const_fun, deriv_const_mul_field']
  ring

open scoped ContDiff in
/-- Smooth normalized potentials in the plane. The same functions satisfy
the bound on the real first derivative, the ellipticity and modulus
estimates for the scalar complex Hessian, and divergence of the xx entries. -/
theorem smooth_local_example {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Icc 0 r₀))
    (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) (hR : R ∈ Ioc 0 r₀)
    (hf : ContDiff ℝ ∞ η) (hη : ∀ s ∈ Icc (0 : ℝ) (1 / 2), η s = 1)
    (hzero : ∀ s ∈ Ici (1 : ℝ), η s = 0) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
      (∀ N : ℕ, ContDiff ℝ ∞ (normalized Ω η R δ N) ∧
        ∀ z : ℝ × ℝ,
          let U := normalized Ω η R δ N
          let B := fun w : ℝ × ℝ => laplacian (fun a b => U (a, b)) w.1 w.2 / 4
          |U z| + ‖fderiv ℝ U z‖ ≤ C ∧ |B z| ≤ 1 / 2 ∧ |Real.log (1 + B z)| ≤ 1 ∧
          ∀ w : ℝ × ℝ, dist z w ≤ r₀ →
            |Real.log (1 + B z) - Real.log (1 + B w)| ≤ Ω (dist z w)) ∧
      Tendsto (fun N : ℕ => deriv (deriv (fun t => normalized Ω η R δ N (t, 0))) 0)
        atTop atTop := by
  have hmo : MonotoneOn Ω (Ioc 0 R) :=
    hm.mono ((Ioc_subset_Ioc_right hR.2).trans Ioc_subset_Icc_self)
  have hnn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t := by
    intro t ht
    exact hz ▸ hm ⟨le_rfl, hR.1.le.trans hR.2⟩ ⟨ht.1.le, ht.2.trans hR.2⟩ ht.1.le
  obtain ⟨δ, hδ, hbound, hlim⟩ :=
    local_non_dini hm hc hz hd hR (hf.of_le (by simp)) hη hzero
  obtain ⟨K, hK, hC⟩ := normalized_c1 (hf.of_le (by simp)) hη hzero hR.1 hmo hnn
  let c := fun N => sSup (Set.range (fun w : ℝ × ℝ => δ * potential Ω η R N w.1 w.2))
  refine ⟨δ, |δ| * K, hδ, by positivity, ?_, hlim c⟩
  intro N
  have hcd := potential_contDiff hf hη Ω hR.1 N
  have hu : ContDiff ℝ ∞ (normalized Ω η R δ N) :=
    ((contDiff_const (c := δ)).mul hcd).sub (contDiff_const (c := c N))
  refine ⟨hu, fun z => ⟨hC δ N z, ?_⟩⟩
  simp_rw [normalized_laplacian]
  exact hbound N z

private theorem sup_sub_sup {f : ℝ × ℝ → ℝ} {C : ℝ}
    (h : ∀ z, f z - sSup (range f) ≤ C) :
    sSup (range fun z => f z - sSup (range f)) = 0 := by
  let M := sSup (range f)
  let S := range fun z => f z - M
  have hb : BddAbove (range f) := ⟨C + M, by
    rintro _ ⟨z, rfl⟩
    exact sub_le_iff_le_add.mp (h z)⟩
  have hs : BddAbove S := ⟨C, by rintro _ ⟨z, rfl⟩; exact h z⟩
  apply le_antisymm
  · refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨z, rfl⟩
    exact sub_nonpos.mpr (le_csSup hb (mem_range_self z))
  · have hm : M ≤ sSup S + M := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨z, rfl⟩
      exact sub_le_iff_le_add.mp (le_csSup hs (show f z - M ∈ S from ⟨z, rfl⟩))
    exact le_of_add_le_add_right (by rw [zero_add]; exact hm)

open scoped ContDiff in
/-- Local existence with no assumed cutoff. The displayed supremum
normalization is an equality in ℝ for each N. -/
theorem exists_plane_example {Ω : ℝ → ℝ} (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hc : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) :
    ∃ (φ : ℕ → ℝ × ℝ → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ N : ℕ, ContDiff ℝ ∞ (φ N) ∧ sSup (range (φ N)) = 0 ∧
        ∀ z : ℝ × ℝ,
          let B := fun w : ℝ × ℝ => laplacian (fun a b => φ N (a, b)) w.1 w.2 / 4
          |φ N z| + ‖fderiv ℝ (φ N) z‖ ≤ C ∧ |B z| ≤ 1 / 2 ∧ |Real.log (1 + B z)| ≤ 1 ∧
          ∀ w : ℝ × ℝ, dist z w ≤ r₀ →
            |Real.log (1 + B z) - Real.log (1 + B w)| ≤ Ω (dist z w)) ∧
      Tendsto (fun N : ℕ => deriv (deriv (fun t => φ N (t, 0))) 0) atTop atTop := by
  let η := fun t : ℝ => Real.smoothTransition (2 - 2 * t)
  have hf : ContDiff ℝ ∞ η :=
    Real.smoothTransition.contDiff.fun_comp (by fun_prop)
  have hη : ∀ t ∈ Icc (0 : ℝ) (1 / 2), η t = 1 :=
    fun _ ht => Real.smoothTransition.one_of_one_le (by linarith [ht.2])
  have hzero : ∀ t ∈ Ici (1 : ℝ), η t = 0 :=
    fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith [show 1 ≤ t from ht])
  obtain ⟨δ, C, _, hC, hN, hlim⟩ :=
    smooth_local_example hm hc hz hd (show r₀ / 2 ∈ Ioc 0 r₀ by constructor <;> linarith)
      hf hη hzero
  refine ⟨normalized Ω η (r₀ / 2) δ, C, hC, fun N => ⟨(hN N).1, ?_, (hN N).2⟩, hlim⟩
  apply sup_sub_sup (C := C)
  intro z
  have h := ((hN N).2 z).1
  exact (le_abs_self _).trans ((le_add_of_nonneg_right (norm_nonneg _)).trans h)

end MAKH.Flat
