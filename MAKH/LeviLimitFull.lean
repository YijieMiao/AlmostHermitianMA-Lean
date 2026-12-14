module

public import MAKH.LeviLimitForms

@[expose] public section

/-!
# MA §4.3 after subsequence extraction

The potential is given only as a uniform limit. The independently convergent
first and second derivatives of its chart approximations are identified with
the derivatives of that limit. The equation and quantitative conclusions are
proved at every point.
-/

noncomputable section
open Filter Topology

namespace MAKH

variable {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M]
  {φ : ℕ → M → ℝ} {ψ : M → ℝ}

/-- Uniform limits retain the exact supremum normalization. -/
theorem normalized_uniform_limit (hc : ∀ i, Continuous (φ i))
    (hs : ∀ i, (⨆ x, φ i x) = 0) (h : TendstoUniformly φ ψ atTop) :
    (⨆ x, ψ x) = 0 := by
  have hm (x : M) : ψ x ≤ 0 := by
    refine le_of_tendsto (h.tendsto_at x) (Eventually.of_forall fun i ↦ ?_)
    rw [← hs i]
    exact le_ciSup (isCompact_range (hc i)).bddAbove x
  apply le_antisymm (ciSup_le hm)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨i, hi⟩ := (Metric.tendstoUniformly_iff.mp h ε hε).exists
  rw [← hs i]
  apply ciSup_le
  intro x
  have hx := (abs_lt.mp (show |ψ x - φ i x| < ε by simpa [Real.dist_eq] using hi x)).1
  have hu := le_ciSup (show BddAbove (Set.range ψ) from
    ⟨0, by rintro _ ⟨y, rfl⟩; exact hm y⟩) x
  linarith only [hx, hu]

namespace Intrinsic

open Chart Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [ChartedSpace E M] {n : ℕ}
  {J : M → E → E →L[ℝ] E} {ω χ : M → E →L[ℝ] E →L[ℝ] ℝ}
  {F : ℕ → M → ℝ} {G : M → ℝ} {β : ℕ → ℝ} {b κ α C : ℝ}
  {U : M → Set E} {p : M → E → E →L[ℝ] ℝ} {q : M → E → E →L[ℝ] E →L[ℝ] ℝ}

/-- Passing from a subsequence of normalized approximating potentials to
the limiting exterior equation, ellipticity and the original exponent α.
No a priori regularity or admissibility of the limiting potential is assumed. -/
theorem normalized_MA_limit (hd : finrank ℝ E = 2 * n)
    (ho : ∀ x, IsOpen (U x)) (hx : ∀ x, chartAt E x x ∈ U x)
    (hφ : ∀ i x, ContDiffOn ℝ 2 (localPotential E (φ i) x) (U x))
    (hc : ∀ i, Continuous (φ i)) (hn : ∀ i, (⨆ x, φ i x) = 0)
    (h₀ : TendstoUniformly φ ψ atTop)
    (h₁ : ∀ x, TendstoLocallyUniformlyOn
      (fun i ↦ fderiv ℝ (localPotential E (φ i) x)) (p x) atTop (U x))
    (h₂ : ∀ x, TendstoLocallyUniformlyOn
      (fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) x))) (q x) atTop (U x))
    (hC : 0 ≤ C) (hα : ∀ i x, ∀ y ∈ U x, ∀ z ∈ U x, y ≠ z →
      secondHolderQuotient α (localPotential E (φ i) x) y z ≤ C)
    (hJ : ∀ x, DifferentiableAt ℝ (J x) (chartAt E x x))
    (hjj : ∀ x X, J x (chartAt E x x) (J x (chartAt E x x) X) = -X)
    (hs : ∀ x X Y, ω x X Y = -ω x Y X)
    (ht : ∀ x X Y, ω x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) = ω x X Y)
    (hp : ∀ x X, X ≠ 0 → 0 < ω x X (J x (chartAt E x x) X))
    (hχ : ∀ x X Y, χ x X Y = -χ x Y X)
    (htχ : ∀ x X Y, χ x (J x (chartAt E x x) X) (J x (chartAt E x x) Y) = χ x X Y)
    (hpχ : ∀ x X, X ≠ 0 → 0 < χ x X (J x (chartAt E x x) X))
    (hκ : 0 < κ)
    (hell : ∀ i x X, κ * ω x X (J x (chartAt E x x) X) ≤
        potentialForm (φ i) J ω x X (J x (chartAt E x x) X) ∧
      potentialForm (φ i) J ω x X (J x (chartAt E x x) X) ≤
        κ⁻¹ * ω x X (J x (chartAt E x x) X))
    (hF : ∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (G x))) (hβ : Tendsto β atTop (𝓝 b))
    (he : ∀ i x, realWedge (potentialForm (φ i) J ω x) (potentialForm_skew (φ i) J ω x (hs x)) ^ n =
      Real.exp (F i x + β i) • realWedge (χ x) (hχ x) ^ n) :
    (⨆ x, ψ x) = 0 ∧ ∀ x,
    ContDiffOn ℝ 2 (localPotential E ψ x) (U x) ∧
    secondHolderSeminorm α (localPotential E ψ x) (U x) ≤ C ∧
    (∀ X, κ * ω x X (J x (chartAt E x x) X) ≤
        potentialForm ψ J ω x X (J x (chartAt E x x) X) ∧
      potentialForm ψ J ω x X (J x (chartAt E x x) X) ≤
        κ⁻¹ * ω x X (J x (chartAt E x x) X)) ∧
    (∀ X, X ≠ 0 → 0 < potentialForm ψ J ω x X (J x (chartAt E x x) X)) ∧
      realWedge (potentialForm ψ J ω x) (potentialForm_skew ψ J ω x (hs x)) ^ n =
        Real.exp (G x + b) • realWedge (χ x) (hχ x) ^ n := by
  refine ⟨normalized_uniform_limit hc hn h₀, fun x ↦ ?_⟩
  have hz (y : E) (_ : y ∈ U x) :
      Tendsto (fun i ↦ localPotential E (φ i) x y) atTop (𝓝 (localPotential E ψ x y)) :=
    h₀.tendsto_at ((chartAt E x).symm y)
  obtain ⟨hv, eq₁, eq₂⟩ := identify_jet_limits (ho x) (fun i ↦ hφ i x) hz (h₁ x) (h₂ x)
  have hlim (z : E) (hz : z ∈ U x) :
      Tendsto (fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) x)) z) atTop
        (𝓝 (fderiv ℝ (fderiv ℝ (localPotential E ψ x)) z)) := by
    rw [eq₂ hz]
    exact (h₂ x).tendsto_at hz
  refine ⟨hv, (secondHolder_limit hC hlim (fun i ↦ hα i x)).2, ?_⟩
  refine potentialForm_limit (F := F) (G := G) hd
    (fun i ↦ (ho x).contDiffOn_iff.mp (hφ i x) (hx x))
    ((ho x).contDiffOn_iff.mp hv (hx x)) ?_ (hlim _ (hx x))
    (hJ x) (hjj x) (hs x) (ht x) (hp x) (hχ x) (htχ x) (hpχ x) hκ
    (fun i ↦ hell i x) (hF x) hβ (fun i ↦ he i x)
  rw [eq₁ (hx x)]
  exact (h₁ x).tendsto_at (hx x)

end Intrinsic
end MAKH
