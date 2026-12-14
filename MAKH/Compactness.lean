module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Tactic.Linarith

@[expose] public section

open Set Filter MeasureTheory Topology
namespace MAKH

variable {M ι : Type*} [MetricSpace M] [CompactSpace M]

section L1
variable [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ]

/-- The metric used by the Cauchy condition is the genuine integral distance. -/
theorem dist_toL1_eq_integral (f g : C(M, ℝ)) :
    dist (ContinuousMap.toLp 1 μ ℝ f) (ContinuousMap.toLp 1 μ ℝ g) =
      ∫ x, |f x - g x| ∂μ := by
  rw [dist_eq_norm, ← map_sub, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) μ (f - g)] with x hx
  rw [hx, Real.norm_eq_abs, ContinuousMap.sub_apply]

/-- MA L438–440. A stability estimate transfers Cauchy convergence from L¹
to the uniform norm for the very same sequence. -/
theorem uniform_cauchy_of_L1 (u : ℕ → C(M, ℝ)) {m : ℕ} (hm : 0 < m) {A : ℝ} (hA : 0 < A)
    (hstab : ∀ i j, ‖u i - u j‖ ^ m ≤ A * ∫ x, |u i x - u j x| ∂μ)
    (hl : CauchySeq (fun n => ContinuousMap.toLp 1 μ ℝ (u n))) :
    CauchySeq u := by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl _ (div_pos (pow_pos he m) hA)
  refine ⟨N, fun i hi j hj => ?_⟩
  have h := hN i hi j hj
  rw [dist_toL1_eq_integral, lt_div_iff₀ hA, mul_comm] at h
  rw [dist_eq_norm]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) he.le hm.ne').mp ((hstab i j).trans_lt h)

end L1

private theorem uniform_family_bound (F : ι → C(M, ℝ))
    (hs : ∀ u : ℕ → ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => F (u (φ n)))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, ‖F i‖ ≤ B := by
  by_contra! h
  choose u hu using (fun n : ℕ => h n (Nat.cast_nonneg n))
  obtain ⟨φ, hφ, hc⟩ := hs u
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hc 1 zero_lt_one
  obtain ⟨k, hk⟩ := exists_nat_gt (‖F (u (φ N))‖ + 1)
  let n := max k N
  have hl : (k : ℝ) ≤ φ n := Nat.cast_le.mpr ((le_max_left k N).trans (hφ.id_le n))
  have hd := hN n (le_max_right k N)
  rw [dist_eq_norm] at hd
  have hn := (norm_sub_norm_le _ _).trans_lt hd
  linarith only [hk, hl, hn, hu (φ n)]

private theorem uniform_equicontinuous_of_subseq (F : ι → C(M, ℝ))
    (hs : ∀ u : ℕ → ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => F (u (φ n)))) :
    UniformEquicontinuous (fun i x => F i x) := by
  rw [Metric.uniformEquicontinuous_iff]
  by_contra! h
  obtain ⟨ε, he, hbad⟩ := h
  have hseq (n : ℕ) : ∃ i x y, dist x y < 1 / ((n:ℝ) + 1) ∧ ε ≤ dist (F i x) (F i y) := by
    obtain ⟨x,y,hxy,i,hi⟩ := hbad (1 / ((n:ℝ) + 1))
      (one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_one))
    exact ⟨i,x,y,hxy,hi⟩
  choose u x y hd hv using hseq
  obtain ⟨φ, hφ, hc⟩ := hs u
  have he' : 0 < ε / 3 := by linarith
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp hc _ he'
  let g := F (u (φ N))
  obtain ⟨δ, hδ, hg⟩ := g.uniform_continuity _ he'
  obtain ⟨n, hn, hsmall⟩ := ((eventually_ge_atTop N).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually
      (gt_mem_nhds hδ))).exists
  let X := x (φ n)
  let Y := y (φ n)
  let f := F (u (φ n))
  have hfg : dist f g < ε / 3 := hN n hn
  have hX : dist (f X) (g X) < ε / 3 := (ContinuousMap.dist_apply_le_dist X).trans_lt hfg
  have hY : dist (g Y) (f Y) < ε / 3 :=
    (ContinuousMap.dist_apply_le_dist Y).trans_lt ((dist_comm g f).trans_lt hfg)
  have hg' : dist (g X) (g Y) < ε / 3 := hg ((hd (φ n)).trans hsmall)
  have hlarge : ε ≤ dist (f X) (f Y) := hv (φ n)
  linarith only [hX, hY, hg', hlarge.trans (dist_triangle4 (f X) (g X) (g Y) (f Y))]

private theorem global_modulus (F : ι → C(M, ℝ)) (he : UniformEquicontinuous (fun i x => F i x))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i, ‖F i‖ ≤ B) :
    ∃ ω : ℝ → ℝ, (∀ r, 0 ≤ ω r) ∧ Monotone ω ∧ ω 0 = 0 ∧
      Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ i x y, |F i x - F i y| ≤ ω (dist x y) := by
  let S := fun r : ℝ => {a : ℝ | a = 0 ∨ ∃ i x y, dist x y ≤ r ∧ a = dist (F i x) (F i y)}
  have h0 (r) : 0 ∈ S r := Or.inl rfl
  have hbd (r) : BddAbove (S r) := by
    refine ⟨B + B, ?_⟩
    rintro a (rfl | ⟨i,x,y,_,rfl⟩)
    · exact add_nonneg hB hB
    · exact (dist_le_norm_add_norm _ _).trans
        (add_le_add (((F i).norm_coe_le_norm x).trans (hb i))
          (((F i).norm_coe_le_norm y).trans (hb i)))
  have hnn (r) : 0 ≤ sSup (S r) := le_csSup (hbd r) (h0 r)
  refine ⟨fun r => sSup (S r), hnn, ?_, ?_, ?_, ?_⟩
  · intro r s hrs
    refine csSup_le ⟨0, h0 r⟩ fun a ha => le_csSup (hbd s) ?_
    rcases ha with rfl | ⟨i,x,y,hxy,rfl⟩
    · exact h0 s
    · exact Or.inr ⟨i,x,y,hxy.trans hrs,rfl⟩
  · refine le_antisymm (csSup_le ⟨0, h0 0⟩ ?_) (hnn 0)
    rintro a (rfl | ⟨i,x,y,hxy,rfl⟩)
    · exact le_rfl
    · rw [dist_le_zero.mp hxy, dist_self]
  · refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformEquicontinuous_iff.mp he _ (half_pos hε)
    refine ⟨δ,hδ,?_⟩
    intro r hr hrd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 < r from hr).le] at hrd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hnn r)]
    refine lt_of_le_of_lt (csSup_le ⟨0,h0 r⟩ ?_) (half_lt_self hε)
    rintro a (rfl | ⟨i,x,y,hxy,rfl⟩)
    · exact (half_pos hε).le
    · exact (hmod x y (hxy.trans_lt hrd) i).le
  · intro i x y
    rw [← Real.dist_eq]
    exact le_csSup (hbd _) (Or.inr ⟨i,x,y,le_rfl,rfl⟩)

/-- MA L437–445. Once the two-solution stability estimate and L¹ subsequence
property are supplied, the modulus is common to the entire family. -/
theorem common_modulus_of_L1_subseq [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (F : ι → C(M, ℝ))
    {m : ℕ} (hm : 0 < m) {A : ℝ} (hA : 0 < A)
    (hstab : ∀ i j, ‖F i - F j‖ ^ m ≤ A * ∫ x, |F i x - F j x| ∂μ)
    (hseq : ∀ u : ℕ → ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      CauchySeq (fun n => ContinuousMap.toLp 1 μ ℝ (F (u (φ n))))) :
    UniformEquicontinuous (fun i x => F i x) ∧
      ∃ ω : ℝ → ℝ, (∀ r, 0 ≤ ω r) ∧ Monotone ω ∧ ω 0 = 0 ∧
        Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ ∀ i x y, |F i x - F i y| ≤ ω (dist x y) := by
  have hs (u : ℕ → ι) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ CauchySeq (fun n => F (u (φ n))) := by
    obtain ⟨φ,hφ,hc⟩ := hseq u
    exact ⟨φ,hφ,uniform_cauchy_of_L1 μ _ hm hA (fun i j => hstab _ _) hc⟩
  have he := uniform_equicontinuous_of_subseq F hs
  obtain ⟨B,hB,hb⟩ := uniform_family_bound F hs
  exact ⟨he, global_modulus F he hB hb⟩

/-- MA L429–437. Under the scalar trace inequality and the integration-by-parts
identity, absorb the first derivative term pointwise by Young's inequality.
In the application u = φ, G = |dφ|, L = Δᴿφ and W = dφ(Z₀). -/
theorem energy_of_trace_and_parts [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] (u G L : C(M, ℝ)) (W : M → ℝ)
    (n : ℕ) {K Z : ℝ} (hK : 0 ≤ K)
    (hu : ∀ x, -K ≤ u x ∧ u x ≤ 0)
    (htr : ∀ x, -(n : ℝ) ≤ L x / 2 + W x)
    (hw : ∀ x, W x ≤ Z * G x)
    (hparts : (∫ x, (u x + K) * L x ∂μ) = -(∫ x, G x ^ 2 ∂μ)) :
    (∫ x, u x ^ 2 + G x ^ 2 ∂μ) ≤
      μ.real univ * (K ^ 2 + 4 * ((n : ℝ) * K + (K * Z) ^ 2)) := by
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
    memLp_one_iff_integrable.mp (ContinuousMap.memLp μ ℝ (⟨f, hf⟩ : C(M,ℝ)))
  have hiu : Integrable (fun x => u x ^ 2) μ := hi (u.continuous.pow 2)
  have hiG : Integrable (fun x => G x ^ 2) μ := hi (G.continuous.pow 2)
  have hiL : Integrable (fun x => (u x + K) * L x) μ :=
    hi ((u.continuous.add_const K).mul L.continuous)
  have hiE : Integrable (fun x => u x ^ 2 + G x ^ 2) μ := hiu.add hiG
  have hiZ : Integrable (fun x => (u x + K) * L x + G x ^ 2) μ := hiL.add hiG
  let B := K ^ 2 + 4 * ((n : ℝ) * K + (K * Z) ^ 2)
  calc
    _ = ∫ x, (u x ^ 2 + G x ^ 2) - 2 * ((u x + K) * L x + G x ^ 2) ∂μ := by
      rw [integral_sub hiE (hiZ.const_mul 2), integral_const_mul,
        integral_add hiL hiG, hparts, neg_add_cancel, mul_zero, sub_zero]
    _ ≤ ∫ _ : M, B ∂μ := by
      refine integral_mono (hiE.sub (hiZ.const_mul 2)) (integrable_const B) ?_
      intro x
      have hnn : 0 ≤ u x + K := neg_le_iff_add_nonneg.mp (hu x).1
      have hle : u x + K ≤ K := add_le_of_nonpos_left (hu x).2
      have ht := mul_le_mul_of_nonneg_left ((htr x).trans
        (add_le_add le_rfl (hw x))) hnn
      have hn := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
      have hz := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hle 2) (sq_nonneg Z)
      have hy := sq_nonneg ((u x + K) * Z - G x / 2)
      have hs := sq_le_sq' (hu x).1 ((hu x).2.trans hK)
      change (u x ^ 2 + G x ^ 2) - 2 * ((u x + K) * L x + G x ^ 2) ≤ B
      unfold B
      linarith only [ht, hn, hz, hy, hs]
    _ = _ := by rw [integral_const,smul_eq_mul]

end MAKH
