module

public import DiniEndpoint.ABSharpSeries
public import MAKH.TraceConverseSmooth

@[expose] public section

/-! From a growing eigenvalue at the center to the actual trace measured
with χ and the intrinsic Levi-Civita Hessian supremum. -/

noncomputable section
open Bundle Module Filter Topology Set
open scoped Manifold ContDiff

namespace MAKH.ABSharp
open MAKH.Intrinsic MAKH.CTW MAKH.Strong MAKH.Chart MAKH.AH MAKH.TwoPoint

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {U A τ : ℕ → M → ℝ} {o : M} {b : ℝ}
local notation "I₀" => 𝓘(ℝ,E)

omit [FiniteDimensional ℝ E] in
private theorem frame_component (P : E →L[ℝ] ℝ) (hp : ∃ x, P x ≠ 0)
    (T : E ≃L[ℝ] E) (j : E →L[ℝ] E)
    (e : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)
    (he : ∀ i, e (.inr i) = frameJ T j (e (.inl i))) :
    ∃ i : Fin n, 0 < (P (T (e (.inl i))))^2 + (P (j (T (e (.inl i)))))^2 := by
  obtain ⟨x,hx⟩ := hp
  have h : ∃ k, P (T (e k)) ≠ 0 := by
    by_contra! hall
    have hh := congrArg (P.comp T.toContinuousLinearMap) (e.sum_repr' (T.symm x))
    simp only [map_sum,map_smul,ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe,hall,smul_zero,Finset.sum_const_zero,
      ContinuousLinearEquiv.apply_symm_apply] at hh
    exact hx hh.symm
  obtain ⟨i|i,hi⟩ := h
  · exact ⟨i,add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hi) (sq_nonneg _)⟩
  · rw [he,frameJ_apply] at hi
    exact ⟨i,add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hi)⟩

/-- The square of the first complex coordinate gives this lower bound
in the diagonal model. No relation between χ and the diagonalizing
frame is assumed. -/
def CenterLowerBound (U : ℕ → M → ℝ) (J : EndField E M) (ωg : TwoField E M)
    (o : M) (P : E →L[ℝ] ℝ) (L : ℕ → ℝ) : Prop :=
  ∀ (k : ℕ) (X : E),
    L k * ((P X)^2 + (P (inFrame J o (chartAt E o o) X))^2) ≤
      potentialForm (U k) (inFrame J) (atCenter ωg) o X (inFrame J o (chartAt E o o) X)

theorem trace_at_center (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hs : ∀ k, solution n hw hχ (U k) (A k) b)
    (ht : ∀ k, TraceDensity n hw hχ (U k) (τ k))
    {P : E →L[ℝ] ℝ} (hp : ∃ x, P x ≠ 0) {L : ℕ → ℝ} (hl : Tendsto L atTop atTop)
    (hb : CenterLowerBound U J ωg o P L) : Tendsto (fun k => τ k o) atTop atTop := by
  have hJ := frame_square hj o (mem_extChartAt_target o)
  let j := inFrame J o (chartAt E o o)
  obtain ⟨T,hT⟩ := exists_metric_frame j hJ _ (center_skew hχ o) (center_type hχ o)
    (center_positive hχ o)
  obtain ⟨e,he⟩ := exists_adapted _ (frameJ_sq j hJ T)
    (frameJ_orthogonal j hJ _ (center_skew hχ o) T hT) hd
  obtain ⟨i,hi⟩ := frame_component P hp T j e he
  refine tendsto_atTop_mono (fun k => ?_) (hl.atTop_mul_const hi)
  have heq := (logVariation_iff_trace j hJ _ _ (center_skew hχ o) (center_type hχ o)
    (center_positive hχ o) (potentialForm_skew (U k) (inFrame J) _ o (center_skew hw o))
    (potentialForm_type (U k) _ _ o hJ (center_type hw o)) T hT e he _).mp (ht k o)
  rw [heq]
  refine (hb k (T (e (.inl i)))).trans ?_
  exact Finset.single_le_sum (fun l _ => ((hs k).2.2.1 o (T (e (.inl l)))
    (fun hz => e.orthonormal.ne_zero _ (T.injective (hz.trans (map_zero T).symm)))).le)
      (Finset.mem_univ i)

variable [CompactSpace M] [ConnectedSpace M]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]

/-- Divergence of the χ-trace, at one point only, forces divergence of
the global operator norm of the covariant real Hessian. -/
theorem hessian_of_trace (hd : finrank ℝ E = 2*n) (hj : IsComplexField J)
    (hm : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hs : ∀ k, solution n hw hχ (U k) (A k) b)
    (hu : ∀ k, ContMDiff I₀ 𝓘(ℝ) ∞ (U k))
    (ht : ∀ k, TraceDensity n hw hχ (U k) (τ k))
    (hl : Tendsto (fun k => τ k o) atTop atTop) :
    Tendsto (fun k => hessianSup (E:=E) (U k)) atTop atTop := by
  obtain ⟨C,hC,h⟩ := trace_converse_sup hd hj hw hχ hm
  refine tendsto_atTop.mpr fun a => ?_
  filter_upwards [hl.eventually (eventually_ge_atTop (C*(1+a)))] with k hk
  obtain ⟨t,⟨ht',_,hup⟩,_⟩ := h (U k) (A k) b (hs k) (hu k)
  have heq := (trace_exists hd hj hw hχ (U k)).unique (ht k) ht'
  rw [heq] at hk
  have hle := (trace_sup_attained hd hj (hu k) ht').2 (mem_range_self o)
  have hx := le_of_mul_le_mul_left (hk.trans (hle.trans hup)) hC
  exact le_of_add_le_add_left hx

/-- The two blow-up conclusions of Theorem B on the prescribed metric.
The geometric input is the lower bound from the first diagonal entry
of the realized center matrix B_k. -/
theorem trace_hessian_diverge (hd : finrank ℝ E = 2*n) (hn : 2 ≤ n)
    (hj : IsComplexField J)
    (hm : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y)
    (hs : ∀ k, solution n hw hχ (U k) (A k) b)
    (hu : ∀ k, ContMDiff I₀ 𝓘(ℝ) ∞ (U k))
    {Ω : ℝ → ℝ} {R r₀ ε γ : ℝ} (hR : R ∈ Ioc 0 r₀)
    (he : 0 < ε) (hg : 0 < γ)
    (hmono : MonotoneOn Ω (Ioc 0 r₀)) (hnn : ∀ t ∈ Ioc 0 r₀, 0 ≤ Ω t)
    (hdiv : ¬ DiniAt Ω r₀ 1)
    {P : E →L[ℝ] ℝ} (hp : ∃ x, P x ≠ 0)
    (hb : CenterLowerBound U J ωg o P (fun k => γ * stretch n Ω R ε k)) :
    (∃ τ : ℕ → M → ℝ, (∀ k, TraceDensity n hw hχ (U k) (τ k)) ∧
      Tendsto (fun k => τ k o) atTop atTop) ∧
      Tendsto (fun k => hessianSup (E:=E) (U k)) atTop atTop := by
  choose τ ht using fun k => (trace_exists hd hj hw hχ (U k)).exists
  have hl := stretch_tends hn (mass_tends hR.1 hR.2 he hmono hnn hdiv)
  have hlim := trace_at_center hd hj hs ht hp (hl.const_mul_atTop hg) hb
  exact ⟨⟨τ,ht,hlim⟩,hessian_of_trace hd hj hm hs hu ht hlim⟩

end MAKH.ABSharp
