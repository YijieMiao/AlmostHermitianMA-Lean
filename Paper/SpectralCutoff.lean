module

public import MAKH.LogLine
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

@[expose] public section

/-!
# The smooth extension used in Section 4.4

We work on all real matrices and restrict to symmetric directions for the
second variation. The trace bounds use the two endpoints of the interval.
-/

noncomputable section
open Matrix Filter Set Topology
open scoped MatrixOrder ContDiff Matrix.Norms.Operator

namespace MAKH.SpectralCutoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {l u : ℝ}

omit [Fintype ι] in
theorem posDef_of_mem (hl : 0 < l) {B : Matrix ι ι ℝ} (h : B ∈ Icc (l • (1 : Matrix ι ι ℝ)) (u • 1)) :
    B.PosDef := by
  simpa using (Matrix.PosDef.one.smul hl).add_posSemidef (Matrix.le_iff.mp h.1)

private theorem trace_mul_mono {X Y H : Matrix ι ι ℝ} (h : X ≤ Y) (hH : H.PosSemidef) :
    (X * H).trace ≤ (Y * H).trace := by
  let R := CFC.sqrt H
  have hr : R * R = H := CFC.sqrt_mul_sqrt_self _ hH.nonneg
  have hs : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have ht := ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same R).trace_nonneg
  rw [← Matrix.star_eq_conjTranspose, hs, Matrix.trace_mul_cycle, hr, Matrix.trace_mul_comm,
    sub_mul, Matrix.trace_sub] at ht
  exact sub_nonneg.mp ht

/-- Uniform ellipticity on the prescribed interval. -/
theorem elliptic (hl : 0 < l) (hu : 0 < u) {B H : Matrix ι ι ℝ}
    (h : B ∈ Icc (l • (1 : Matrix ι ι ℝ)) (u • 1)) (hH : H.PosSemidef) :
    H.trace / (2 * u) ≤ (B⁻¹ * H).trace / 2 ∧
    (B⁻¹ * H).trace / 2 ≤ H.trace / (2 * l) := by
  have hB := posDef_of_mem hl h
  let R := CFC.sqrt B⁻¹
  have hr : R * R = B⁻¹ := CFC.sqrt_mul_sqrt_self _ hB.inv.posSemidef.nonneg
  have hs : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hR : IsUnit R := isUnit_of_mul_isUnit_right
    (show IsUnit (R * R) by rw [hr]; exact hB.inv.isUnit)
  have hI : R * B * R = 1 := by
    apply hR.mul_left_cancel
    rw [← mul_assoc, ← mul_assoc, hr, Matrix.nonsing_inv_mul B
      ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit), one_mul, mul_one]
  have hL := star_left_conjugate_le_conjugate h.1 R
  have hU := star_left_conjugate_le_conjugate h.2 R
  rw [hs, mul_smul_comm, mul_one, smul_mul_assoc, hr, hI] at hL hU
  have lo := trace_mul_mono hU hH
  have hi := trace_mul_mono hL hH
  rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, one_mul] at lo hi
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [lo]
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hi]

variable {F : Matrix ι ι ℝ → ℝ} {B H : Matrix ι ι ℝ}

private theorem on_line (he : F =ᶠ[𝓝 B] fun X => Real.log X.det / 2) (P : Matrix ι ι ℝ) :
    (fun s : ℝ => F (B + s • P)) =ᶠ[𝓝 0] fun s => Real.log (B + s • P).det / 2 := by
  have ht : Tendsto (fun s : ℝ => B + s • P) (𝓝 0) (𝓝 B) := by
    simpa using (show Continuous (fun s : ℝ => B + s • P) by fun_prop).tendsto 0
  exact he.comp_tendsto ht

theorem first (he : F =ᶠ[𝓝 B] fun X => Real.log X.det / 2)
    (hB : B.PosDef) (hH : H.IsHermitian) :
    HasDerivAt (fun s : ℝ => F (B + s • H)) ((B⁻¹ * H).trace / 2) 0 := by
  exact ((log_line_deriv hB hH).div_const 2).congr_of_eventuallyEq (on_line he H)

theorem second (he : F =ᶠ[𝓝 B] fun X => Real.log X.det / 2)
    (hB : B.PosDef) (hH : H.IsHermitian) :
    HasDerivAt (deriv (fun s : ℝ => F (B + s • H)))
      (-(∑ i, (log_line_hermitian B hH).eigenvalues i ^ 2) / 2) 0 := by
  refine ((log_line_second hB hH).div_const 2).congr_of_eventuallyEq ?_
  refine (on_line he H).deriv.trans ?_
  exact Eventually.of_forall fun s => deriv_div_const _

/-- The trace form of the second variation and its sign. -/
theorem second_trace (he : F =ᶠ[𝓝 B] fun X => Real.log X.det / 2)
    (hB : B.PosDef) (hH : H.IsHermitian) :
    let Q := CFC.sqrt B⁻¹ * H * CFC.sqrt B⁻¹
    HasDerivAt (deriv (fun s : ℝ => F (B + s • H))) (-(Q ^ 2).trace / 2) 0 ∧
      -(Q ^ 2).trace / 2 ≤ 0 := by
  intro Q
  have hQ := log_line_hermitian B hH
  have ht : (Q ^ 2).trace = ∑ i, hQ.eigenvalues i ^ 2 := by
    conv_lhs =>
      unfold Q
      rw [sq, hQ.spectral_theorem, ← map_mul, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
        Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp only [Function.comp_apply, sq]
    rfl
  rw [ht]
  exact ⟨second he hB hH, div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by norm_num)⟩

theorem concave (hl : 0 < l)
    (he : ∀ B ∈ Icc (l • (1 : Matrix ι ι ℝ)) (u • 1), F =ᶠ[𝓝 B] fun X => Real.log X.det / 2) :
    ConcaveOn ℝ (Icc (l • (1 : Matrix ι ι ℝ)) (u • 1)) F := by
  have hc := convex_Icc (𝕜 := ℝ) (l • (1 : Matrix ι ι ℝ)) (u • 1)
  refine ⟨hc, ?_⟩
  intro X hX Y hY a b ha hb hab
  have h := (log_line_concave (ι := ι) (𝕜 := ℝ)).2
    (posDef_of_mem hl hX) (posDef_of_mem hl hY) ha hb hab
  rw [(he _ hX).self_of_nhds, (he _ hY).self_of_nhds,
      (he _ (hc hX hY ha hb hab)).self_of_nhds]
  change a * Real.log X.det + b * Real.log Y.det ≤ Real.log (a • X + b • Y).det at h
  simp only [smul_eq_mul]
  linarith only [h]


/-- A closed Loewner interval with positive endpoints is compact. -/
theorem compact (hl : 0 < l) (hu : 0 < u) :
    IsCompact (Icc (l • (1 : Matrix ι ι ℝ)) (u • 1)) := by
  have hbox : IsCompact (Icc (fun _ _ : ι => -u) (fun _ _ : ι => u)) := isCompact_Icc
  have hmap : Continuous (fun x : ι → ι → ℝ => Matrix.of x) := continuous_id
  refine (hbox.image hmap).of_isClosed_subset isClosed_Icc ?_
  intro X hX
  refine ⟨X, ?_, rfl⟩
  have hpd := posDef_of_mem hl hX
  let R := CFC.sqrt X
  have hr : R * R = X := CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg
  have hs : star R = R := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hsq := star_left_conjugate_le_conjugate hX.2 R
  rw [hs, mul_smul_comm, mul_one, smul_mul_assoc, hr,
    show R * X * R = X * X by rw [← hr, mul_assoc, mul_assoc, mul_assoc]] at hsq
  have hentry (i j : ι) : |X i j| ≤ u := by
    have hdiag := (Matrix.le_iff.mp hX.2).diag_nonneg (i := i)
    have hsum := (Matrix.le_iff.mp hsq).diag_nonneg (i := i)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Matrix.mul_apply] at hdiag hsum
    have hsym (k : ι) : X k i = X i k := hpd.isHermitian.apply i k
    have hle := Finset.single_le_sum (s := Finset.univ) (f := fun k => X i k * X k i)
      (fun k _ => by rw [hsym]; exact mul_self_nonneg _) (Finset.mem_univ j)
    rw [hsym] at hle
    rw [← sq_le_sq₀ (abs_nonneg _) hu.le, sq_abs]
    nlinarith only [hle, hsum, mul_nonneg hu.le hdiag]
  exact ⟨fun i j => (abs_le.mp (hentry i j)).1, fun i j => (abs_le.mp (hentry i j)).2⟩

omit [DecidableEq ι] in
/-- The cone is open relative to the symmetric matrices. -/
private theorem cone_neighborhood (hB : B.PosDef) :
    ∀ᶠ X in 𝓝 B, X.IsHermitian → X.PosDef := by
  let S := Metric.sphere (0 : ι → ℝ) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q := fun p : Matrix ι ι ℝ × S => star p.2.val ⬝ᵥ p.1 *ᵥ p.2.val
  have hq : Continuous q := by
    have hv : Continuous (fun p : Matrix ι ι ℝ × S => p.2.val) :=
      continuous_subtype_val.comp continuous_snd
    exact hv.star.dotProduct (continuous_fst.matrix_mulVec hv)
  have hc := isClosedMap_fst_of_compactSpace _ (isClosed_le hq (continuous_const (y := 0)))
  have hmem : B ∈ (Prod.fst '' {p | q p ≤ 0})ᶜ := by
    rintro ⟨⟨X, v⟩, h, rfl⟩
    have hv : (v : ι → ℝ) ≠ 0 := by
      have hnorm := v.property
      intro h0
      simp [S, h0] at hnorm
    exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hB).2 hv).not_ge h
  filter_upwards [hc.isOpen_compl.mem_nhds hmem] with X hX
  intro hsym
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, ?_⟩
  intro v hv
  have hm : ‖v‖⁻¹ • v ∈ S := by
    unfold S
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm (𝕜 := ℝ) hv
  by_contra! h
  refine hX ⟨(X, ⟨_, hm⟩), ?_, rfl⟩
  change star (‖v‖⁻¹ • v) ⬝ᵥ X *ᵥ (‖v‖⁻¹ • v) ≤ 0
  rw [star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)

/-- A smooth, compactly supported extension of the half log determinant.
On symmetric matrices its support lies in the positive definite cone. -/
theorem exists_cutoff (hl : 0 < l) (hu : 0 < u) :
    ∃ G : Matrix ι ι ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ X ∈ tsupport G, X.IsHermitian → X.PosDef) ∧
      (∀ X ∈ Icc (l • (1 : Matrix ι ι ℝ)) (u • 1), G =ᶠ[𝓝 X] fun Y => Real.log Y.det / 2) ∧
      ConcaveOn ℝ (Icc (l • (1 : Matrix ι ι ℝ)) (u • 1)) G := by
  have : LocallyCompactSpace (Matrix ι ι ℝ) :=
    inferInstanceAs (LocallyCompactSpace (ι → ι → ℝ))
  let K := Icc (l • (1 : Matrix ι ι ℝ)) (u • 1)
  let U := {X : Matrix ι ι ℝ | 0 < X.det ∧ (X.IsHermitian → X.PosDef)}
  have hKU : K ⊆ interior U := by
    intro X hX
    have hpd := posDef_of_mem hl hX
    rw [mem_interior_iff_mem_nhds]
    have hd : Continuous (fun B : Matrix ι ι ℝ => B.det) := continuous_id.matrix_det
    exact inter_mem ((isOpen_lt continuous_const hd).mem_nhds hpd.det_pos) (cone_neighborhood hpd)
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between (compact (ι := ι) hl hu) isOpen_interior hKU
  obtain ⟨D, hD, hKD, hDL⟩ := exists_compact_between (compact (ι := ι) hl hu) isOpen_interior hKL
  obtain ⟨f, hf, _, hs, h1⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hD.isClosed hDL
  let G := fun X => f X * (Real.log X.det / 2)
  have hz (X) (hX : X ∉ L) : G X = 0 := by
    have hx : X ∉ Function.support f := by rw [hs]; exact fun h => hX (interior_subset h)
    exact mul_eq_zero_of_left (not_not.mp hx) _
  have ht : tsupport G ⊆ L := by
    refine closure_minimal ?_ hL.isClosed
    exact fun X hx => Classical.byContradiction fun hX => hx (hz X hX)
  have hU : L ⊆ U := hLU.trans interior_subset
  have he : ∀ X ∈ K, G =ᶠ[𝓝 X] fun Y => Real.log Y.det / 2 := by
    intro X hX
    filter_upwards [isOpen_interior.mem_nhds (hKD hX)] with Y hY
    simp only [G, (h1 Y).mp (interior_subset hY), one_mul]
  refine ⟨G, contDiff_iff_contDiffAt.mpr ?_, hL.of_isClosed_subset (isClosed_tsupport _) ht,
    fun X hx => (hU (ht hx)).2, he, concave hl he⟩
  intro X
  by_cases hX : X ∈ L
  · exact hf.contDiffAt.mul
      ((Matrix.contDiff_det.contDiffAt.log (hU hX).1.ne').div_const 2)
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hX] with Y hY
    exact hz Y hY

/-- The compact interval, smooth operator, and quantitative bounds in H1. -/
theorem exists_operator (hl : 0 < l) (hu : 0 < u) :
    let K := Icc (l • (1 : Matrix ι ι ℝ)) (u • 1)
    IsCompact K ∧ Convex ℝ K ∧
    ∃ G : Matrix ι ι ℝ → ℝ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ X ∈ tsupport G, X.IsHermitian → X.PosDef) ∧
      (∀ B ∈ K, G =ᶠ[𝓝 B] fun Y => Real.log Y.det / 2) ∧
      ConcaveOn ℝ K G ∧ (∃ C : ℝ, ∀ B ∈ K, |G B| ≤ C) ∧
      ∀ B ∈ K, ∀ P : Matrix ι ι ℝ, P.PosSemidef →
        let D := deriv (fun s : ℝ => G (B + s • P)) 0
        P.trace / (2 * u) ≤ D ∧ D ≤ P.trace / (2 * l) := by
  intro K
  obtain ⟨G, hG, hs, ht, he, hc⟩ := exists_cutoff (ι := ι) hl hu
  have hk : IsCompact K := compact hl hu
  obtain ⟨C, hC⟩ := hk.bddAbove_image hG.continuous.abs.continuousOn
  refine ⟨hk, hc.1, G, hG, hs, ht, he, hc, ⟨C, fun X hX => hC ⟨X, hX, rfl⟩⟩, ?_⟩
  intro X hX P hP D
  unfold D
  rw [(first (he X hX) (posDef_of_mem hl hX) hP.isHermitian).deriv]
  exact elliptic hl hu hX hP

end MAKH.SpectralCutoff
