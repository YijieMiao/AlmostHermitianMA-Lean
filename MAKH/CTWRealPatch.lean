module

public import MAKH.CTWRealTrace

@[expose] public section

noncomputable section
open Set Filter Topology Metric
open scoped NNReal
namespace MAKH.CTW
open MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ≥0}

/-- A finite subcover and its Lebesgue number globalize a family of local Schauder
estimates on a compact set. No derivatives of the parameter are used. -/
theorem patch_jets {I : Type*} {K : Set E} (hK : IsCompact K)
    (u : I → E → ℝ) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (h : ∀ x ∈ K, ∃ U ∈ 𝓝 x, ∃ N : ℝ, 0 < N ∧ ∀ i,
      (∀ z ∈ U, JetBound (N*b i) (u i) z) ∧
        HolderOnWith (N*b i).toNNReal α (Jet.d2 (u i)) U) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, (∀ z ∈ K, JetBound (C*b i) (u i) z) ∧
      HolderOnWith (C*b i).toNNReal α (Jet.d2 (u i)) K := by
  classical
  choose U hU N hN hloc using fun x : K => h x x.2
  let W (x : K) := interior (U x)
  have ho (x : K) : IsOpen (W x) := isOpen_interior
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover W ho (fun x hx => mem_iUnion.mpr
    ⟨⟨x,hx⟩, mem_interior_iff_mem_nhds.mpr (hU ⟨x,hx⟩)⟩)
  have hcov : K ⊆ ⋃ z : s, W z := by
    intro x hx
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,h⟩
  obtain ⟨δ,hδ,hc⟩ := lebesgue_number_lemma_of_metric hK (fun z : s => ho z) hcov
  let B := 1 + ∑ x ∈ s, N x
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => (hN x).le)
  have hBn : 0 ≤ B := zero_le_one.trans hB
  have hNb (z : s) : N z ≤ B :=
    (Finset.single_le_sum (f := N) (fun x _ => (hN x).le) z.2).trans
      (le_add_of_nonneg_left zero_le_one)
  let C := max B (2*B / δ^(α:ℝ))
  have hbc : B ≤ C := le_max_left _ _
  have hcp := hBn.trans hbc
  refine ⟨C,hB.trans hbc,fun i => ?_⟩
  have hb' (x : E) (hx : x ∈ K) : JetBound (B*b i) (u i) x := by
    obtain ⟨z,hz⟩ := hc x hx
    obtain ⟨h₁,h₂,h₃⟩ := (hloc z i).1 x (interior_subset (hz (mem_ball_self hδ)))
    have ht := mul_le_mul_of_nonneg_right (hNb z) (hb i)
    exact ⟨h₁.trans ht,h₂.trans ht,h₃.trans ht⟩
  constructor
  · intro x hx
    obtain ⟨h₁,h₂,h₃⟩ := hb' x hx
    have ht := mul_le_mul_of_nonneg_right hbc (hb i)
    exact ⟨h₁.trans ht,h₂.trans ht,h₃.trans ht⟩
  intro x hx y hy
  by_cases hd : dist y x < δ
  · obtain ⟨z,hz⟩ := hc x hx
    have hl := (hloc z i).2.mono_const (Real.toNNReal_mono
      (mul_le_mul_of_nonneg_right ((hNb z).trans hbc) (hb i)))
    exact hl x (interior_subset (hz (mem_ball_self hδ))) y
      (interior_subset (hz (mem_ball.mpr hd)))
  rw [edist_nndist,edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
    NNReal.coe_rpow, ← dist_nndist, ← dist_nndist, Real.coe_toNNReal _ (mul_nonneg hcp (hb i))]
  have he : 2*B ≤ C * dist x y^(α:ℝ) := by
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hδ (α:ℝ))).mp
      (le_max_right B (2*B / δ^(α:ℝ))) |>.trans
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le
      (by rw [dist_comm]; exact not_lt.mp hd) α.coe_nonneg) hcp
  calc
    _ ≤ ‖Jet.d2 (u i) x‖ + ‖Jet.d2 (u i) y‖ := dist_le_norm_add_norm (Jet.d2 (u i) x) (Jet.d2 (u i) y)
    _ ≤ B*b i+B*b i := add_le_add (hb' x hx).2.2 (hb' y hy).2.2
    _ = 2*B*b i := by ring
    _ ≤ C*dist x y^(α:ℝ)*b i := mul_le_mul_of_nonneg_right he (hb i)
    _ = C*b i*dist x y^(α:ℝ) := mul_right_comm _ _ _

end MAKH.CTW
