module
public import DiniEndpoint.ABAUXPrefix
/-!
# Common endpoint threshold from the Dini sum
-/
@[expose] public section
noncomputable section
open Bundle Manifold Filter Topology Set Module TauCeti.Manifold
open scoped ContDiff Manifold
namespace MAKH.AB.Auxiliary
open AH TwoPoint ABDyadic Profile GeoPath Intrinsic CTW Chart
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u v f g : M → ℝ} {a b : ℝ}
  {hw : IsPositiveForm J ωg}
local notation "I₀" => 𝓘(ℝ,E)

variable {p N j : ℕ} {o F w l : M → ℝ} {Ω : ℝ → ℝ} {V : ℕ → M → ℝ}
  {P K κ A C R T H D G B L U Q S W c Z δ D₀ c₁ C₁ t μ β : ℝ}

omit [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [ConnectedSpace M] in
theorem EndpointDecrease.shrink {δ' : ℝ} (h : EndpointDecrease n hw Ω p κ A C B D₀ c₁ C₁ δ)
    (hs : δ' ≤ δ) : EndpointDecrease n hw Ω p κ A C B D₀ c₁ C₁ δ' :=
  fun o F f V P K ho hi hF hδ => h o F f V P K ho hi hF (hδ.trans hs)

theorem endpoint (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hg : ∀ y (X Y : TangentSpace I₀ y), ωg y X (J y Y) = inner ℝ X Y)
    (hdrop : PathDecrease n hw p κ A C H B c₁ C₁ δ)
    (hp : 0 < p) (hk : κ ∈ Icc 0 1) (hA : 0 ≤ A) (hH : 2 ≤ H)
    (hinit : initialBound p A C+2 ≤ H) (hc : 0 < c₁) (hc' : 0 ≤ C₁) (hB : 1 ≤ B)
    (hΩ : CommonModulus Ω R) (hD : 0 < D₀) (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ EndpointDecrease n hw Ω p κ A C B D₀ c₁ C₁ δ' := by
  obtain ⟨δ',hd',h⟩ := small_scales hΩ hD hδ zero_lt_one 1 1 1 C₁
  refine ⟨δ',hd',?_⟩
  intro o F f V P K ho hi hF hr hf hV
  have hP := zero_lt_one.trans_le ho.positive
  have hK := hP.trans_le ho.order
  obtain ⟨hδ',hR,_,ht,hs⟩ := h _ ⟨div_pos hP hK,hr⟩
  have hT := mul_pos hD (div_pos hP hK)
  filter_upwards [first_scale hF hΩ hB hT hR ht] with N hN
  apply path_induction hd hn hJ hg hdrop hp hk hA hH hinit hc hc' hB
    ho hi hδ' hΩ hT hR ht hf (hV N) hN
  · intro i hi'
    rw [cost_step]
    exact ((hs N).2 i hi').1
  · simp only [cost_step]
    exact (hs N).1

end MAKH.AB.Auxiliary
