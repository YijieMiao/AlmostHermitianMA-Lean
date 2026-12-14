module

import MAKH

noncomputable section
open Metric Set Filter Topology Bundle Module TauCeti.PDE
open MAKH MAKH.Chart MAKH.CTW MAKH.AH
open scoped Manifold NNReal ContDiff

section
variable {m : ℕ}
local notation "d" => Fin (m+1)
local notation "X" => EuclideanSpace ℝ (Fin (m+1))

example (p : X) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    {α Ka : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    {l L B : ℝ} (hB : 0 ≤ B)
    {a : X → Matrix d d ℝ} {b : X → (X →L[ℝ] ℝ) →L[ℝ] ℝ}
    (he : UniformlyEllipticOn (closedBall p R) a l L)
    (ha : ∀ i j, HolderOnWith Ka α (fun z => a z i j) (closedBall p R))
    (hb : Frozen.Controlled b (closedBall p R) B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℝ≥0) (u f : X → ℝ),
    (∀ z ∈ closedBall p R, ContDiffAt ℝ 3 u z) →
    (∀ z ∈ closedBall p R, |u z| ≤ M) →
    HolderOnWith M α f (closedBall p R) →
    (∀ z ∈ closedBall p R, Sharp.pair (a z) (Sharp.N u z) + b z (fderiv ℝ u z) = f z) →
    (∀ z ∈ closedBall p (R/2), JetBound (C*M) u z) ∧
    HolderOnWith (C*M).toNNReal α (Jet.d2 u) (closedBall p (R/2)) :=
  TraceSchauder.interior p hR hR₁ hα hα' hB he ha hb

end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)

example {m : ℕ} (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (T : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m+1)))
    {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    (p : M) (x : E) {R : ℝ} (hR : 0 < R) (hR₁ : R ≤ 1)
    (ht : closedBall x R ⊆ (chartAt E p).target) :
    ∃ K : ℝ, 0 < K ∧ ∀ (f y : M → ℝ) (C : ℝ≥0),
    ContMDiff I₀ 𝓘(ℝ) ∞ f → (∀ z, |f z| ≤ C) →
    HolderOnWith C α (localPotential E y p) (closedBall x R) →
    Canonical n hw f y →
    (∀ z ∈ closedBall x (R/2), JetBound (K*C) (localPotential E f p) z) ∧
    HolderOnWith (K*C).toNNReal α (Jet.d2 (localPotential E f p)) (closedBall x (R/2)) :=
  TraceSchauder.canonical_ball hd hJ hw T hα hα' p x hR hR₁ ht

example [CompactSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) M]
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hn : 0 < n) {α : ℝ≥0} (hα : 0 < α) (hα' : α < 1)
    (p : M) (x : E) (hx : x ∈ (chartAt E p).target) :
    ∃ U ∈ 𝓝 x, ∃ K : ℝ, 0 < K ∧ ∀ (f y : C(M,ℝ)) (C : ℝ≥0),
    ContMDiff I₀ 𝓘(ℝ) ∞ f → HolderWith C α y → Canonical n hw f y →
    (∀ z ∈ U, JetBound (K*(‖y‖+(C:ℝ)+‖f‖)) (localPotential E f p) z) ∧
    HolderOnWith (K*(‖y‖+(C:ℝ)+‖f‖)).toNNReal α (Jet.d2 (localPotential E f p)) U :=
  TraceSchauder.canonical hd hJ hw hn hα hα' p x hx

