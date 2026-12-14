module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import MAKH.CTWRealNorm

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

theorem point_limit (A : ℕ → X →L[ℝ] ℝ) {f : X → ℝ}
    (h : ∀ x, Tendsto (fun n => A n x) atTop (𝓝 (f x))) :
    ∃ T : X →L[ℝ] ℝ, ∀ x, T x = f x := by
  let L : X →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun x y => tendsto_nhds_unique (h (x+y))
      (by simpa only [map_add] using (h x).add (h y))
    map_smul' := fun r x => tendsto_nhds_unique (h (r • x))
      (by simpa only [map_smul,RingHom.id_apply] using (h x).const_smul r) }
  obtain ⟨C,hC⟩ := banach_steinhaus (g := A) (fun x => by
    obtain ⟨c,hc⟩ := (h x).norm.bddAbove_range
    exact ⟨c, fun i => hc (mem_range_self i)⟩)
  have hb : ∀ x, ‖L x‖ ≤ C * ‖x‖ := fun x =>
    le_of_tendsto (h x).norm (Eventually.of_forall fun n =>
      ((A n).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)))
  exact ⟨L.mkContinuous C hb, fun _ => rfl⟩

theorem derivative_eval {s : Set E} (ho : IsOpen s) (f : X → E → ℝ)
    (hd : ∀ x, DifferentiableOn ℝ (f x) s)
    (h : ∀ y ∈ s, ∃ T : X →L[ℝ] ℝ, ∀ x, T x = f x y) (a y : E) (hy : y ∈ s) :
    ∃ S : X →L[ℝ] ℝ, ∀ x, S x = fderiv ℝ (f x) y a := by
  classical
  choose T hT using h
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[≠] (0:ℝ))
  have hs : ∀ᶠ n in atTop, y + t n • a ∈ s := by
    have he := (ht.mono_right nhdsWithin_le_nhds).smul_const a
    simpa using ((he.const_add y).eventually (ho.eventually_mem
      (by simpa using hy : y + (0:ℝ) • a ∈ s)))
  let A (n : ℕ) := if hn : y + t n • a ∈ s then
    (t n)⁻¹ • (T _ hn - T y hy) else 0
  refine point_limit A fun x => ?_
  apply ((((hd x).differentiableAt (ho.mem_nhds hy)).hasFDerivAt.hasLineDerivAt a
    ).tendsto_slope_zero.comp ht).congr'
  filter_upwards [hs] with n hn
  simp [A,hn,hT]

theorem bounded_lift (f : X → M → ℝ)
    (hc : ∀ x, Continuous (f x)) (hh : ∀ x, MemHolder α (f x))
    (hp : ∀ p, ∃ T : X →L[ℝ] ℝ, ∀ x, T x = f x p) :
    ∃ L : X →L[ℝ] (space M α), ∀ x p, ev M α (L x) p = f x p := by
  choose T hT using hp
  choose g hg using fun x => (range_iff (α := α) ⟨f x,hc x⟩).mpr (hh x)
  have he (x : X) (p : M) : ev M α (g x) p = T p x := by
    rw [hg,hT]; rfl
  let L : X →ₗ[ℝ] (space M α) := {
    toFun := g
    map_add' := by
      intro x y
      apply injective
      ext p
      simp [he]
    map_smul' := by
      intro r x
      apply injective
      ext p
      simp [he] }
  have hgr : (L.graph : Set (X × (space M α))) =
      {z | ∀ p, ev M α z.2 p = T p z.1} := by
    ext z
    change (z.2 = L z.1) ↔ ∀ p, ev M α z.2 p = T p z.1
    refine ⟨fun h p => by rw [h]; exact he z.1 p, fun h => ?_⟩
    apply injective
    ext p
    exact (h p).trans (he z.1 p).symm
  have hcl : IsClosed (L.graph : Set (X × (space M α))) := by
    rw [hgr]
    simp only [ofPred_forall]
    apply isClosed_iInter
    intro p
    exact isClosed_eq (((ContinuousMap.evalCLM ℝ p).comp (ev M α)).continuous.comp continuous_snd)
      ((T p).continuous.comp continuous_fst)
  exact ⟨⟨L,L.continuous_of_isClosed_graph hcl⟩, fun x p => (he x p).trans (hT p x)⟩

end MAKH.CTW.HSpace
