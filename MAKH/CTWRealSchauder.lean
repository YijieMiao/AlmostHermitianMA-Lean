module

public import MAKH.CTWRealPatch

@[expose] public section

noncomputable section
open Bundle Set Filter Topology Metric
open scoped Manifold ContDiff NNReal
namespace MAKH.CTW
open MAKH.Chart MAKH.Intrinsic MAKH.AH MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace E M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {ι : Type*} [Fintype ι] {p : ι → M} {K : ι → Set E} {α : ℝ≥0}
  {n : ℕ} {J : EndField E M} {Ω : TwoField E M}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 600000 in
/-- Convert a local interior estimate in each chart to a single global bound
for every smooth test in the finite-atlas domain of the linearized equation. -/
theorem linear_from_charts (hΩ : IsPositiveForm J Ω) (hK : CoordinateCover p K)
    (S : X →L[ℝ] C(M,ℝ))
    (hN : ∀ {C : ℝ}, 0 ≤ C → ∀ x : X, (∀ q, |S x q| ≤ C) →
      (∀ i, ∀ y ∈ interior (K i), JetBound C (localPotential E (S x) (p i)) y) →
      (∀ i, HolderOnWith C.toNNReal α (Jet.d2 (localPotential E (S x) (p i))) (interior (K i))) →
      ‖x‖ ≤ C)
    (h : ∀ (q : M) (z : E), z ∈ (chartAt E q).target → ∃ U ∈ 𝓝 z,
      ∃ k : ℝ, 0 < k ∧ ∀ (f y : C(M,ℝ)) (C : ℝ≥0), ContMDiff I₀ 𝓘(ℝ) ∞ f →
      HolderWith C α y → Canonical n hΩ f y →
      (∀ w ∈ U, JetBound (k*(‖y‖+(C:ℝ)+‖f‖)) (localPotential E f q) w) ∧
      HolderOnWith (k*(‖y‖+(C:ℝ)+‖f‖)).toNNReal α (Jet.d2 (localPotential E f q)) U) :
    ∃ k : ℝ, 0 < k ∧ ∀ (x : X) (y : C(M,ℝ)) (C : ℝ≥0),
        ContMDiff I₀ 𝓘(ℝ) ∞ (S x) → HolderWith C α y →
        Canonical n hΩ (S x) y → ‖x‖ ≤ k * (‖y‖ + C + ‖S x‖) := by
  classical
  let A := {a : X × C(M,ℝ) × ℝ≥0 //
    ContMDiff I₀ 𝓘(ℝ) ∞ (S a.1) ∧ HolderWith a.2.2 α a.2.1 ∧ Canonical n hΩ (S a.1) a.2.1}
  let b (a : A) := ‖a.val.2.1‖ + (a.val.2.2:ℝ) + ‖S a.val.1‖
  have hb (a : A) : 0 ≤ b a := by unfold b; positivity
  let u (i : ι) (a : A) := localPotential E (S a.val.1) (p i)
  have hloc (i : ι) (z : E) (hz : z ∈ K i) :
      ∃ U ∈ 𝓝 z, ∃ k : ℝ, 0 < k ∧ ∀ a : A,
      (∀ w ∈ U, JetBound (k*b a) (u i a) w) ∧
        HolderOnWith (k*b a).toNNReal α (Jet.d2 (u i a)) U := by
    obtain ⟨U,hU,k,hk,ht⟩ := h (p i) z (hK.2.2.1 i hz)
    exact ⟨U,hU,k,hk,fun a => ht _ _ _ a.2.1 a.2.2.1 a.2.2.2⟩
  choose c hc hg using fun i => patch_jets (hK.1 i) (u i) b hb (hloc i)
  let D := 1 + ∑ i, c i
  have hcn (i : ι) : 0 ≤ c i := zero_le_one.trans (hc i)
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hcn i)
  have hmax (i : ι) : c i ≤ D :=
    (Finset.single_le_sum (f := c) (fun j _ => hcn j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨D,zero_lt_one.trans_le hD,fun x y C hx hC hh => ?_⟩
  let a : A := ⟨(x,y,C),hx,hC,hh⟩
  have hdb : b a ≤ D*b a := le_mul_of_one_le_left (hb a) hD
  refine hN ((hb a).trans hdb) x (fun q => ?_) (fun i z hz => ?_) (fun i => ?_)
  · apply le_trans _ hdb
    exact ((S x).norm_coe_le_norm q).trans (le_add_of_nonneg_left (by positivity))
  · obtain ⟨h₁,h₂,h₃⟩ := (hg i a).1 z (interior_subset hz)
    have ht := mul_le_mul_of_nonneg_right (hmax i) (hb a)
    exact ⟨h₁.trans ht,h₂.trans ht,h₃.trans ht⟩
  · exact ((hg i a).2.mono interior_subset).mono_const
      (Real.toNNReal_mono (mul_le_mul_of_nonneg_right (hmax i) (hb a)))

end MAKH.CTW
