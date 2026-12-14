module

public import MAKH.CTWSolveTransport
public import MAKH.CTWSolveAdjoint
public import MAKH.CTWSolveOpen

@[expose] public section

noncomputable section
open Bundle Set Filter MeasureTheory Topology TopologicalSpace Metric
open TauCeti TauCeti.Manifold TauCeti.PDE
open scoped ContDiff Manifold ENNReal Distributions InnerProductSpace NNReal

namespace MAKH.CTW
open SobolevH1

open AH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [CompactSpace M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "μ₀" => riemannianVolume I₀ M

/-- The sup norm estimate follows by solving the *adjoint* probability
problem with a point source at each point. -/
theorem sup_shift (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (u v : C(M,ℝ)) (hu : ContMDiff I₀ 𝓘(ℝ) 2 u)
    (hv : Canonical n hw u v) {s : ℝ} (hs : 0 < s) :
    ‖u‖ ≤ ‖v - s • u‖ / s := by
  rw [ContinuousMap.norm_le _ (by positivity)]
  intro p
  obtain ⟨μ,hμ,h⟩ := solve_adjoint hd hJ hw (Measure.dirac p) hs.le
  have hm := h _ _ hu v.continuous hv
  rw [integral_dirac] at hm
  have hb : ∀ᵐ q ∂μ, ‖s * u q - v q‖ ≤ ‖v - s • u‖ := by
    filter_upwards with q
    rw [norm_sub_rev]
    exact (v - s • u : C(M,ℝ)).norm_coe_le_norm q
  have h' := norm_integral_le_of_norm_le_const hb
  rw [hm,norm_mul,Real.norm_of_nonneg hs.le,probReal_univ,mul_one] at h'
  exact (le_div_iff₀' hs).mpr h'

variable [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Reduce the surjectivity input of the Fredholm argument to the change of
variables on smooth functions, density of smooth data and a Schauder estimate.
No solution, even for smooth data, is supplied as a hypothesis. -/
theorem shift_of_estimate (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ (p : M) (V W : TangentSpace I₀ p),
      atCenter ωg p V (inFrame J p (chartAt E p p) W) = ⟪V,W⟫_ℝ)
    (ev : Y →L[ℝ] C(M,ℝ)) (ι L : X →L[ℝ] Y) (hev : Function.Injective ev)
    (hu : ∀ x, ContMDiff I₀ 𝓘(ℝ) 2 (ev (ι x)))
    (hc : ∀ x, Canonical n hw (ev (ι x)) (ev (L x)))
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p)
    (hdense : Dense {y : Y | ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)})
    (hch : ∀ s : ℝ, 0 < s → ∀ y : Y,
      ContMDiff I₀ 𝓘(ℝ) ∞ (ev y) → ChartEnergy n hw s (ev y))
    (hest : ∀ s : ℝ, 0 < s → ∃ k : ℝ, 0 < k ∧ ∀ x,
      ‖x‖ ≤ k * (‖L x - s • ι x‖ + ‖ev (ι x)‖)) :
    ∃ s : ℝ, 0 < s ∧ Function.Surjective (L - s • ι : X →L[ℝ] Y) := by
  obtain ⟨s,hs,hsol⟩ := solve_of_chartEnergy hd hJ hw hg
  obtain ⟨k,hk,he⟩ := hest s hs
  let A := L - s • ι
  have ha : AntilipschitzWith ⟨k * (1 + ‖ev‖ / s),by positivity⟩ A := by
    apply A.antilipschitz_of_bound
    intro x
    have h := sup_shift hd hJ hw _ _ (hu x) (hc x) hs
    rw [← map_smul,← map_sub] at h
    change ‖x‖ ≤ k * (1 + ‖ev‖ / s) * ‖L x - s • ι x‖
    refine (he x).trans ?_
    rw [mul_assoc,add_mul,one_mul,div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.trans
      (div_le_div_of_nonneg_right (ev.le_opNorm _) hs.le))) hk.le
  have hr : closure (Set.range A) = Set.range A :=
    (ha.isClosed_range A.uniformContinuous).closure_eq
  have hd' : {y : Y | ContMDiff I₀ 𝓘(ℝ) ∞ (ev y)} ⊆ Set.range A := by
    intro y hy
    obtain ⟨v,hv⟩ := hsol _ le_rfl _ (hch s hs y hy)
    obtain ⟨x,hx⟩ := hinc v
    have ht := hc x
    rw [show ⇑(ev (ι x)) = ⇑v from funext hx] at ht
    have hh := (exists_unique_canonical hd hJ hw v).unique ht hv
    refine ⟨x,hev ?_⟩
    change ev (L x - s • ι x) = _
    rw [map_sub,map_smul]
    ext p
    change ev (L x) p - s * ev (ι x) p = ev y p
    rw [hh,hx,add_sub_cancel_right]
  refine ⟨s,hs,fun y => ?_⟩
  change y ∈ Set.range A
  rw [← hr]
  exact closure_mono hd' (hdense y)

end MAKH.CTW
