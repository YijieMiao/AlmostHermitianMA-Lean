module

public import MAKH.AlmostEquation
public import MAKH.LeviLimitFull

@[expose] public section

/-!
# The intrinsic equation in a subsequential limit

The equation requires no uniform Hölder control on the entire atlas.
The separate estimate below uses only the chosen finite family of charts.
-/

noncomputable section
open Bundle Filter Topology
open scoped Manifold ContDiff

namespace MAKH.AH

open MAKH.Intrinsic MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {φ : ℕ → M → ℝ} {ψ : M → ℝ} {U : M → Set E}
  {p : M → E → E →L[ℝ] ℝ} {q : M → E → E →L[ℝ] E →L[ℝ] ℝ}

omit [FiniteDimensional ℝ E] in
theorem potential_smoothOn {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 u) (x : M)
    {V : Set E} (hV : V ⊆ (chartAt E x).target) :
    ContDiffOn ℝ 2 (localPotential E u x) V := by
  intro y hy
  have hx : y ∈ (extChartAt 𝓘(ℝ, E) x).target := by
    simpa [mfld_simps] using hV hy
  have he := (contMDiffWithinAt_extChartAt_symm_range (n := 2) x hx).contMDiffAt
    (by simp [mfld_simps])
  exact ((hu _).comp y he).contDiffAt.contDiffWithinAt

omit [FiniteDimensional ℝ E] in
/-- Identify independently extracted chart derivatives and recover C² on M. -/
theorem intrinsic_jet_limit (ho : ∀ x, IsOpen (U x)) (hx : ∀ x, chartAt E x x ∈ U x)
    (hU : ∀ x, U x ⊆ (chartAt E x).target)
    (hφ : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 (φ i))
    (h₀ : TendstoUniformly φ ψ atTop)
    (h₁ : ∀ x, TendstoLocallyUniformlyOn
      (fun i ↦ fderiv ℝ (localPotential E (φ i) x)) (p x) atTop (U x))
    (h₂ : ∀ x, TendstoLocallyUniformlyOn
      (fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) x))) (q x) atTop (U x)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) 2 ψ ∧ ∀ x,
      Set.EqOn (fderiv ℝ (localPotential E ψ x)) (p x) (U x) ∧
      Set.EqOn (fderiv ℝ (fderiv ℝ (localPotential E ψ x))) (q x) (U x) := by
  have hz (x : M) (y : E) (_ : y ∈ U x) :
      Tendsto (fun i ↦ localPotential E (φ i) x y) atTop (𝓝 (localPotential E ψ x y)) :=
    h₀.tendsto_at ((chartAt E x).symm y)
  have h (x : M) := identify_jet_limits (ho x) (fun i ↦ potential_smoothOn (hφ i) x (hU x))
    (hz x) (h₁ x) (h₂ x)
  refine ⟨?_, fun x ↦ (h x).2⟩
  intro x
  rw [contMDiffAt_iff_source]
  have hr : Set.range 𝓘(ℝ, E) = Set.univ := by simp
  rw [hr, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  exact (ho x).contDiffOn_iff.mp (h x).1 (hx x)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] [CompactSpace M] [Nonempty M]
  {J : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
  {F : ℕ → M → ℝ} {f : M → ℝ} {β : ℕ → ℝ} {b κ : ℝ}

/-- Stability of the normalized intrinsic equation. Neither a Hölder
hypothesis nor regularity of the limiting potential is required here. -/
theorem solution_limit (hd : Module.finrank ℝ E = 2 * n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hs : ∀ i, solution n hw hχ (φ i) (F i) (β i))
    (ho : ∀ x, IsOpen (U x)) (hx : ∀ x, chartAt E x x ∈ U x)
    (hU : ∀ x, U x ⊆ (chartAt E x).target)
    (h₀ : TendstoUniformly φ ψ atTop)
    (h₁ : ∀ x, TendstoLocallyUniformlyOn
      (fun i ↦ fderiv ℝ (localPotential E (φ i) x)) (p x) atTop (U x))
    (h₂ : ∀ x, TendstoLocallyUniformlyOn
      (fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) x))) (q x) atTop (U x))
    (hκ : 0 < κ)
    (hell : ∀ i x X, let Y := inFrame J x (chartAt E x x) X
      κ * atCenter ωg x X Y ≤ potentialForm (φ i) (inFrame J) (atCenter ωg) x X Y ∧
      potentialForm (φ i) (inFrame J) (atCenter ωg) x X Y ≤ κ⁻¹ * atCenter ωg x X Y)
    (hF : ∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x))) (hβ : Tendsto β atTop (𝓝 b)) :
    solution n hw hχ ψ f b ∧
    ∀ x X, let Y := inFrame J x (chartAt E x x) X
      κ * atCenter ωg x X Y ≤ potentialForm ψ (inFrame J) (atCenter ωg) x X Y ∧
      potentialForm ψ (inFrame J) (atCenter ωg) x X Y ≤ κ⁻¹ * atCenter ωg x X Y := by
  obtain ⟨hv, heq⟩ := intrinsic_jet_limit ho hx hU (fun i ↦ (hs i).1) h₀ h₁ h₂
  have hnorm := normalized_uniform_limit (fun i ↦ (hs i).1.continuous)
    (fun i ↦ (hs i).2.1) h₀
  have h (x : M) := potentialForm_limit (φ := φ) (ψ := ψ) (J := inFrame J)
    («ω» := atCenter ωg) (χ := atCenter χ) (F := F) (G := f) (x := x) hd
    (fun i ↦ (ho x).contDiffOn_iff.mp (potential_smoothOn (hs i).1 x (hU x)) (hx x))
    ((ho x).contDiffOn_iff.mp (potential_smoothOn hv x (hU x)) (hx x))
    (by rw [(heq x).1 (hx x)]; exact (h₁ x).tendsto_at (hx x))
    (by rw [(heq x).2 (hx x)]; exact (h₂ x).tendsto_at (hx x))
    (frame_differentiable hJ x) (frame_square hJ x (mem_extChartAt_target x))
    (center_skew hw x) (center_type hw x) (center_positive hw x)
    (center_skew hχ x) (center_type hχ x) (center_positive hχ x) hκ
    (fun i ↦ hell i x) (hF x) hβ (fun i ↦ (hs i).2.2.2 x)
  exact ⟨⟨hv, hnorm, fun x ↦ (h x).2.1, fun x ↦ (h x).2.2⟩, fun x ↦ (h x).1⟩

end MAKH.AH

namespace MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One coordinate second derivative in prescribed coordinate directions. -/
def secondPartial (u : E → ℝ) (X Y x : E) : ℝ :=
  fderiv ℝ (fderiv ℝ u) x X Y

def partialHolderQuotient (α : ℝ) (u : E → ℝ) (X Y x y : E) : ℝ :=
  |secondPartial u X Y x - secondPartial u X Y y| / ‖x - y‖ ^ α

def partialHolderSeminorm (α : ℝ) (u : E → ℝ) (X Y : E) (V : Set E) : ℝ :=
  sSup {r | ∃ x ∈ V, ∃ y ∈ V, x ≠ y ∧ partialHolderQuotient α u X Y x y = r}

/-- The exact scalar Hölder seminorms on the prescribed *finite* collection of
charts pass to the limit component by component. No uniform estimate for the
other charts is required. The direction family may be any coordinate basis. -/
theorem finite_partial_limit {M ι κ : Type*} [Fintype ι] [Fintype κ]
    {φ : ℕ → M → ℝ} {ψ : M → ℝ} (σ : ι → E → M) (V : ι → Set E) (e : κ → E)
    (α : ℝ) (C : ι → κ → κ → ℝ) (hC : ∀ a j k, 0 ≤ C a j k)
    (h₂ : ∀ a, ∀ z ∈ V a, Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (φ i ∘ σ a)) z)
      atTop (𝓝 (fderiv ℝ (fderiv ℝ (ψ ∘ σ a)) z)))
    (hα : ∀ i a j k, ∀ x ∈ V a, ∀ y ∈ V a, x ≠ y →
      partialHolderQuotient α (φ i ∘ σ a) (e j) (e k) x y ≤ C a j k) :
    (∀ a j k, partialHolderSeminorm α (ψ ∘ σ a) (e j) (e k) (V a) ≤ C a j k) ∧
    (∑ a, ∑ j, ∑ k, partialHolderSeminorm α (ψ ∘ σ a) (e j) (e k) (V a)) ≤
      ∑ a, ∑ j, ∑ k, C a j k := by
  have he (a : ι) (j k : κ) :
      partialHolderSeminorm α (ψ ∘ σ a) (e j) (e k) (V a) ≤ C a j k := by
    refine Real.sSup_le ?_ (hC a j k)
    rintro _ ⟨x, hx, y, hy, hne, rfl⟩
    have h (z : E) (hz : z ∈ V a) :
        Tendsto (fun i ↦ secondPartial (φ i ∘ σ a) (e j) (e k) z) atTop
          (𝓝 (secondPartial (ψ ∘ σ a) (e j) (e k) z)) :=
      ((h₂ a z hz).eval_const (e j)).eval_const (e k)
    exact le_of_tendsto (((h x hx).sub (h y hy)).abs.div_const (‖x - y‖ ^ α))
      (Eventually.of_forall fun i ↦ hα i a j k x hx y hy hne)
  exact ⟨he, Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦
    Finset.sum_le_sum fun k _ ↦ he a j k⟩

end MAKH.Chart
