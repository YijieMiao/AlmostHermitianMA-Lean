module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import MAKH.CTWRealCut

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
universe u
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

open scoped Manifold
open Bundle MAKH.Chart MAKH.AH MAKH.Intrinsic MAKH.Mollify
variable [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 120000 in
theorem partials (hd : ChartDistance E M) (ha : 0 < α) (ha' : α ≤ 1)
    (S : X →L[ℝ] C(M,ℝ)) (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (S x))
    (hH : ∀ p : M, ∃ U ∈ 𝓝 (chartAt E p p), ∀ x : X, ∃ C,
      HolderOnWith C α (fderiv ℝ (fderiv ℝ (localPotential E (S x) p))) U) :
    ∀ p : M, ∃ U ∈ 𝓝 p,
      let u := fun x ↦ localPotential E (S x) p
      (∀ a, ∃ T : X →L[ℝ] (space M α), ∀ x, ∀ q ∈ U,
        ev M α (T x) q = fderiv ℝ (u x) (chartAt E p q) a) ∧
      (∀ a b, ∃ T : X →L[ℝ] (space M α), ∀ x, ∀ q ∈ U,
        ev M α (T x) q = fderiv ℝ (fderiv ℝ (u x)) (chartAt E p q) a b) := by
  intro p
  let := FiniteDimensional.proper ℝ E
  let c := chartAt E p
  let u := fun x ↦ localPotential E (S x) p
  obtain ⟨K,hK,⟨U,hU,hc⟩,_⟩ := hd p
  obtain ⟨V,hV,hH⟩ := hH p
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (c.open_target.mem_nhds (mem_chart_target E p)))
  let B := closedBall (c p) r
  let W := U ∩ c ⁻¹' B
  have hW : W ∈ 𝓝 p := inter_mem hU ((c.continuousAt
    (mem_chart_source E p)).preimage_mem_nhds (closedBall_mem_nhds _ hr))
  obtain ⟨d,hd,hwd⟩ := Metric.mem_nhds_iff.mp hW
  have hmaps : MapsTo c W B := fun _ hy => hy.2
  have hsub : B ⊆ c.target := hs.trans inter_subset_right
  have hcl : LipschitzOnWith ⟨K,by linarith⟩ c W :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => hc x hx.1 y hy.1
  have he (x : X) : ContDiffOn ℝ 2 (u x) c.target :=
    potential_smoothOn (hu x) p (Subset.refl _)
  have he' (x : X) : ContDiffOn ℝ 1 (fderiv ℝ (u x)) c.target :=
    (he x).fderiv_of_isOpen c.open_target (by norm_num)
  have h₀ (y : E) (_ : y ∈ c.target) : ∃ T : X →L[ℝ] ℝ, ∀ x, T x = u x y :=
    ⟨(ContinuousMap.evalCLM ℝ (c.symm y)).comp S,fun _ => rfl⟩
  have h₁ := derivative_eval c.open_target u (fun x => (he x).differentiableOn (by norm_num)) h₀
  have hs' : ball p (2*(d/2)) ⊆ W := by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hh {Z : Type u} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      {f : E → Z} (L : Z →L[ℝ] ℝ) {C : ℝ≥0} (h : HolderOnWith C α f B) :
      ∃ D, HolderOnWith D α (fun q => L (f (c q))) W := by
    have hb := (holderWith_one.mpr L.lipschitzWith).comp_holderOnWith
      (h.comp hcl.holderOnWith hmaps)
    rw [one_mul, mul_one] at hb
    exact ⟨_,hb⟩
  refine ⟨ball p (d/2),ball_mem_nhds _ (by positivity),?_,?_⟩
  · intro a
    apply localized ha ha' _ _ (fun q hq => h₁ a (c q) (hsub (hmaps hq))) (by positivity) hs'
    intro x
    obtain ⟨L,hL⟩ := ((he' x).mono hsub).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
    obtain ⟨C,hC⟩ := HolderOnWith.exists_holderOnWith_of_le ⟨L,hL.holderOnWith⟩ ha'
      isBounded_closedBall
    exact hh (ContinuousLinearMap.apply ℝ ℝ a) hC
  · intro a b
    have h₂ := derivative_eval c.open_target (fun x y => fderiv ℝ (u x) y b)
      (fun x => ((ContinuousLinearMap.apply ℝ ℝ b).differentiable.comp_differentiableOn
        ((he' x).differentiableOn one_ne_zero))) (h₁ b)
    refine localized ha ha' _ ?_ ?_ (by positivity) hs'
    · intro x
      obtain ⟨C,hC⟩ := hH x
      exact hh ((ContinuousLinearMap.apply ℝ ℝ b).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) a)) (hC.mono (hs.trans inter_subset_left))
    · intro q hq
      obtain ⟨T,hT⟩ := h₂ a (c q) (hsub (hmaps hq))
      refine ⟨T,fun x => ?_⟩
      have hx := ((he' x).differentiableOn one_ne_zero).differentiableAt
        (c.open_target.mem_nhds (hsub (hmaps hq)))
      exact (hT x).trans (DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp
        (c q) hx.hasFDerivAt).fderiv) a)

end MAKH.CTW.HSpace
