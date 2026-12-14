module

public import MAKH.LeviLimit
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.MetricSpace.UniformConvergence

@[expose] public section

/-!
# MA §4.3. Simultaneous Arzelà–Ascoli for finitely many coordinate patches

The compact set is the product of the compact closures of ranges in the
spaces of bounded continuous functions and the interval for the constants.
Consequently a single strictly increasing subsequence works for every
derivative in every chart and for the constants.
-/

noncomputable section
open Set Metric Filter Topology BoundedContinuousFunction

namespace MAKH.Chart

variable {ι X F : Type*} [Finite ι] [MetricSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Simultaneous extraction on possibly different compact domains. No
compatibility between the functions on different domains is required. -/
theorem finite_ascoli {K : ι → Set X} {u : ℕ → ι → X → F} {β : ℕ → ℝ} {B C : ℝ}
    (hK : ∀ a, IsCompact (K a))
    (hb : ∀ i, |β i| ≤ B) (hu : ∀ i a, ∀ x ∈ K a, ‖u i a x‖ ≤ C)
    (he : ∀ a, UniformEquicontinuous (fun i (x : K a) ↦ u i a x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ b : ℝ, Tendsto (β ∘ σ) atTop (𝓝 b) ∧
      ∃ v : ι → X → F, ∀ a, TendstoUniformlyOn (fun i ↦ u (σ i) a) (v a) atTop (K a) := by
  classical
  let : ProperSpace F := FiniteDimensional.proper ℝ F
  let : ∀ a, CompactSpace (K a) := fun a ↦ isCompact_iff_compactSpace.mp (hK a)
  let f (a : ι) (i : ℕ) : K a →ᵇ F :=
    mkOfCompact ⟨fun x ↦ u i a x, (he a).equicontinuous.continuous i⟩
  have hc (a : ι) : IsCompact (closure (range (f a))) := by
    refine arzela_ascoli (closedBall (0 : F) C) (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ x ⟨i, rfl⟩
      rw [mem_closedBall, dist_zero_right]
      exact hu i a x x.property
    · apply UniformEquicontinuous.equicontinuous
      refine Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_
      obtain ⟨δ,hδ,h⟩ := Metric.uniformEquicontinuous_iff.mp (he a) ε hε
      refine ⟨δ,hδ,?_⟩
      rintro x y hxy ⟨_,i,rfl⟩
      exact h x y hxy i
  let s (i : ℕ) : ℝ × (∀ a, K a →ᵇ F) := (β i, fun a ↦ f a i)
  have hs := (isCompact_Icc (a := -B) (b := B)).prod (isCompact_pi_infinite hc)
  obtain ⟨⟨b,g⟩,_,σ,hσ,hlim⟩ := hs.tendsto_subseq (x := s) (fun i ↦
    ⟨abs_le.mp (hb i),fun a ↦ subset_closure (mem_range_self i)⟩)
  rw [nhds_prod_eq] at hlim
  refine ⟨σ,hσ,b,hlim.fst,fun a x ↦ if h : x ∈ K a then g a ⟨x,h⟩ else 0,fun a ↦ ?_⟩
  have h : Tendsto (fun i ↦ f a (σ i)) atTop (𝓝 (g a)) := tendsto_pi_nhds.mp hlim.snd a
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with i hi
  intro x hx
  rw [dite_eq_left hx, dist_comm]
  exact (dist_coe_le_dist (⟨x,hx⟩ : K a)).trans_lt hi

private theorem pair_uniform {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    {f : ℕ → X → Y} {g : ℕ → X → Z}
    (hf : UniformEquicontinuous f) (hg : UniformEquicontinuous g) :
    UniformEquicontinuous (fun i x ↦ (f i x,g i x)) := by
  refine Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformEquicontinuous_iff.mp hf ε hε
  obtain ⟨η,hη,he⟩ := Metric.uniformEquicontinuous_iff.mp hg ε hε
  refine ⟨min δ η,lt_min hδ hη,fun x y hxy i ↦ ?_⟩
  rw [Prod.dist_eq]
  exact max_lt (hd x y (lt_min_iff.mp hxy).1 i) (he x y (lt_min_iff.mp hxy).2 i)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [FiniteDimensional ℝ F] in
private theorem lower_uniform {K : Set E} (hK : Convex ℝ K)
    {f : ℕ → E → F} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i, ∀ x ∈ K, DifferentiableAt ℝ (f i) x)
    (hb : ∀ i, ∀ x ∈ K, ‖fderiv ℝ (f i) x‖ ≤ C) :
    UniformEquicontinuous (fun i (x : K) ↦ f i x) := by
  apply LipschitzWith.uniformEquicontinuous _ ⟨C,hC⟩
  intro i
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
  exact hK.norm_image_sub_le_of_norm_fderiv_le (hd i) (hb i) y.property x.property

omit [NormedSpace ℝ E] in
/-- A single modulus near zero suffices. The value at zero and the values
at large radii are irrelevant. -/
theorem uniform_of_modulus {Y : Type*} [NormedAddCommGroup Y]
    {K : Set E} {f : ℕ → E → Y} {Ω : ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0))
    (h : ∀ i, ∀ x ∈ K, ∀ y ∈ K, 0 < ‖x - y‖ → ‖x - y‖ < r →
      ‖f i x - f i y‖ ≤ Ω ‖x - y‖) :
    UniformEquicontinuous (fun i (x : K) ↦ f i x) := by
  refine Metric.uniformEquicontinuous_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ,hδ,hlim⟩ := Metric.tendsto_nhdsWithin_nhds.mp hΩ ε hε
  refine ⟨min δ r,lt_min hδ hr,fun x y hxy i ↦ ?_⟩
  rw [Subtype.dist_eq, dist_eq_norm, lt_min_iff] at hxy
  by_cases he : (x : E) = y
  · simpa only [he, dist_self] using hε
  have ht := hlim (show ‖(x : E) - y‖ ∈ Ioi (0:ℝ) from norm_sub_pos_iff.mpr he)
    (by simpa [Real.dist_eq] using hxy.1)
  rw [Real.dist_eq, sub_zero] at ht
  rw [dist_eq_norm]
  exact (h i x x.property y y.property (norm_sub_pos_iff.mpr he) hxy.2).trans_lt
    ((le_abs_self _).trans_lt ht)

/-- A bound on the actual scalar value and its first two Fréchet derivatives. -/
def JetBound (C : ℝ) (u : E → ℝ) (x : E) : Prop :=
  ‖u x‖ ≤ C ∧ ‖fderiv ℝ u x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ u) x‖ ≤ C

variable [FiniteDimensional ℝ E]

/-- On each compact convex set we need to assume equicontinuity only at
order two. The mean value inequality supplies the other two orders. -/
theorem jet_ascoli {K : ι → Set E} {u : ℕ → ι → E → ℝ} {β : ℕ → ℝ} {B C : ℝ}
    (hK : ∀ a, IsCompact (K a)) (hc : ∀ a, Convex ℝ (K a))
    (hs : ∀ i a, ∀ x ∈ K a, ContDiffAt ℝ 2 (u i a) x)
    (hb : ∀ i, |β i| ≤ B) (hC : 0 ≤ C) (hu : ∀ i a, ∀ x ∈ K a, JetBound C (u i a) x)
    (he : ∀ a, UniformEquicontinuous
      (fun i (x : K a) ↦ fderiv ℝ (fderiv ℝ (u i a)) x)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ b : ℝ, Tendsto (β ∘ σ) atTop (𝓝 b) ∧
      ∀ a, ∃ v p q,
        TendstoUniformlyOn (fun i ↦ u (σ i) a) v atTop (K a) ∧
        TendstoUniformlyOn (fun i ↦ fderiv ℝ (u (σ i) a)) p atTop (K a) ∧
        TendstoUniformlyOn (fun i ↦ fderiv ℝ (fderiv ℝ (u (σ i) a))) q atTop (K a) := by
  let z (i : ℕ) (a : ι) (x : E) :=
    (u i a x, fderiv ℝ (u i a) x, fderiv ℝ (fderiv ℝ (u i a)) x)
  have hz (i : ℕ) (a : ι) (x : E) (hx : x ∈ K a) : ‖z i a x‖ ≤ C := by
    rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff]
    exact hu i a x hx
  have heq (a : ι) : UniformEquicontinuous (fun i (x : K a) ↦ z i a x) := by
    have h₀ := lower_uniform (f := fun i ↦ u i a) (hc a) hC
        (fun i x hx ↦ (hs i a x hx).differentiableAt (by simp))
        (fun i x hx ↦ (hu i a x hx).2.1)
    have h₁ := lower_uniform (f := fun i ↦ fderiv ℝ (u i a)) (hc a) hC
        (fun i x hx ↦ ((hs i a x hx).fderiv_right (m := 1) le_rfl).differentiableAt_one)
        (fun i x hx ↦ (hu i a x hx).2.2)
    have h₂ := pair_uniform (g := fun i (x : K a) ↦ fderiv ℝ (fderiv ℝ (u i a)) x) h₁ (he a)
    exact pair_uniform (g := fun i (x : K a) ↦ (fderiv ℝ (u i a) x,
      fderiv ℝ (fderiv ℝ (u i a)) x)) h₀ h₂
  obtain ⟨σ,hσ,b,hb',w,hw⟩ := finite_ascoli (u := z) hK hb hz heq
  refine ⟨σ,hσ,b,hb',fun a ↦ ⟨fun x ↦ (w a x).1,
    fun x ↦ (w a x).2.1,fun x ↦ (w a x).2.2,?_,?_,?_⟩⟩
  · exact uniformContinuous_fst.comp_tendstoUniformlyOn (hw a)
  · exact uniformContinuous_fst.comp_tendstoUniformlyOn
      (uniformContinuous_snd.comp_tendstoUniformlyOn (hw a))
  · exact uniformContinuous_snd.comp_tendstoUniformlyOn
      (uniformContinuous_snd.comp_tendstoUniformlyOn (hw a))

end MAKH.Chart
