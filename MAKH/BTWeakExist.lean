module

public import MAKH.BTIndependent
public import Mathlib.Order.Filter.AtTopBot.Finite

@[expose] public section

noncomputable section
open Metric Filter Topology Set MeasureTheory
open scoped ContDiff
namespace MAKH.BT

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {J : E →L[ℝ] E} {v : Fin n → E}
    {z : E} {R r : ℝ} {u f q : E → ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem DecreasesTo.comp {w : ℕ → E → ℝ} (h : DecreasesTo J z R u w)
    {τ : ℕ → ℕ} (hτ : StrictMono τ) : DecreasesTo J z R u (w ∘ τ) :=
  ⟨fun j => h.1 (τ j),
    fun x hx _ _ hle => h.2.1 x hx (hτ.monotone hle),
    fun x hx => (h.2.2 x hx).comp hτ.tendsto_atTop⟩

/-- Existence and independence of the interior weak limit precede any
choice of a right-hand side. This is the sequential Cauchy criterion
applied to regularizations along two increasing subsequences. -/
theorem weak_limit (hJ : ∀ X, J (J X) = -X) (v : Fin n → E)
    (hR : 0 < R) (hp : DecreasingPSH J z R u)
    (hu : ∃ B : ℝ, ∀ x ∈ closedBall z R, |u x| ≤ B)
    {g : E → ℝ} (hg : Continuous g) (hs : tsupport g ⊆ ball z R) :
    ∃ a : ℝ, ∀ w, DecreasesTo J z R u w →
      Tendsto (fun j => ∫ x in closedBall z R, g x * density J v (w j) x) atTop (𝓝 a) := by
  obtain ⟨w,hw⟩ := hp
  let P (j : ℕ) := ∫ x in closedBall z R, g x * density J v (w j) x
  have hP : CauchySeq P := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    by_contra! h
    choose m hm hd using h
    obtain ⟨τ,hτ,hτ'⟩ := strictMono_subseq_of_id_le hm
    have hh : Tendsto (fun k => P (m (τ k)) - P (τ k)) atTop (𝓝 0) :=
      weak_independent hJ v hR (hw.comp hτ') (hw.comp hτ) hu hg hs
    obtain ⟨k,hk⟩ := (hh.abs.eventually (gt_mem_nhds (by simpa using hε))).exists
    exact (hd (τ k)).not_gt (by simpa only [Real.dist_eq] using hk)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hP
  refine ⟨a,fun b hb => ?_⟩
  have hh := (weak_independent hJ v hR hb hw hu hg hs).add ha
  simpa only [zero_add,P,sub_add_cancel] using hh

end MAKH.BT
