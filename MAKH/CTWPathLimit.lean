module

public import MAKH.CTWPathPositive
public import MAKH.CTWPathCompact
public import MAKH.CTWZeroIntrinsic

@[expose] public section

/-!
# Smooth compactness for the intrinsic almost Hermitian equation

All chart derivatives of positive orders are bounded independently of
the index. The normalized zero-order estimate supplies the two remaining
bounds on the potential and the additive constant.
-/

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff
namespace MAKH.CTW
open MAKH.Intrinsic MAKH.AH MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] {p : ι → M} {K : ι → Set E} {φ : ℕ → M → ℝ} {ψ : M → ℝ}

/-- A smooth function remains smooth on the whole chart target. -/
theorem smooth_in_chart (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ψ) (x : M)
    (y : E) (hy : y ∈ (chartAt E x).target) : ContDiffAt ℝ ∞ (localPotential E ψ x) y := by
  have hx : y ∈ (extChartAt 𝓘(ℝ, E) x).target := by
    simpa [mfld_simps] using hy
  have he := (contMDiffWithinAt_extChartAt_symm_range (n := ∞) x hx).contMDiffAt
    (by simp [mfld_simps])
  exact ((h _).comp y he).contDiffAt

/-- The converse transfer uses the interiors of the chosen compact sets. -/
theorem smooth_of_cover (hK : CoordinateCover p K)
    (hc : ∀ a, ContDiffOn ℝ ∞ (localPotential E ψ (p a)) (interior (K a))) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ψ := by
  intro x
  obtain ⟨a,ha,hx⟩ := hK.2.2.2 x
  have hz := mem_extChartAt_target (I := 𝓘(ℝ,E)) x
  have hs : (extChartAt 𝓘(ℝ,E) x).symm (extChartAt 𝓘(ℝ,E) x x) ∈ (chartAt E (p a)).source := by
    simpa [mfld_simps] using ha
  have ht : changeChart E x (p a) (extChartAt 𝓘(ℝ,E) x x) ∈ interior (K a) := by
    simpa [changeChart,mfld_simps] using hx
  have hd : ContDiffAt ℝ ∞ (changeChart E x (p a)) (extChartAt 𝓘(ℝ,E) x x) :=
    change_smooth x (p a) hz hs
  have he : localPotential E ψ x =ᶠ[𝓝 (extChartAt 𝓘(ℝ,E) x x)]
      (localPotential E ψ (p a) ∘ changeChart E x (p a)) :=
    (change_inverse x (p a) hz hs).symm.fun_comp ψ
  rw [contMDiffAt_iff_source]
  have hr : Set.range 𝓘(ℝ, E) = Set.univ := by simp
  rw [hr, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]
  exact ((isOpen_interior.contDiffOn_iff.mp (hc a) ht).comp _ hd).congr_of_eventuallyEq he

variable [FiniteDimensional ℝ E] [Finite ι] [CompactSpace M] [ConnectedSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M}
  {F : ℕ → M → ℝ} {f : M → ℝ} {β : ℕ → ℝ} {B : ℝ}

/-- A convergent sequence of bounded data admits a subsequential smooth
solution at the limit, provided every positive derivative order of the
smooth solutions is uniformly bounded on a fixed finite atlas. -/
theorem smooth_solution_limit (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hs : ∀ i, solution n hw hχ (φ i) (F i) (β i))
    (hm : ∀ i, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (φ i))
    (hF : ∀ x, Tendsto (fun i ↦ F i x) atTop (𝓝 (f x)))
    (hB : ∀ i x, |F i x| ≤ B)
    (hK : CoordinateCover p K)
    (hD : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i a, ∀ x ∈ K a,
      ‖iteratedFDeriv ℝ (k+1) (localPotential E (φ i) (p a)) x‖ ≤ C) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ (ψ : M → ℝ) (b : ℝ),
      Tendsto (β ∘ σ) atTop (𝓝 b) ∧ ChartConvergence p K (φ ∘ σ) ψ ∧
      ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ ψ ∧ solution n hw hχ ψ f b := by
  have hloc (i : ℕ) (a : ι) (x : E) (hx : x ∈ K a) :=
    smooth_in_chart (hm i) (p a) x (hK.2.2.1 a hx)
  obtain ⟨A,ha,hA⟩ := uniform_zero_order hd hJ hw hχ B
  have h₀ (i : ℕ) := hA _ _ _ (hs i) (hB i)
  obtain ⟨C,_,h₁⟩ := hD 0
  obtain ⟨D,_,h₂⟩ := hD 1
  obtain ⟨G,hg,h₃⟩ := hD 2
  have hu (i : ℕ) (a : ι) (x : E) (hx : x ∈ K a) :
      JetBound (max A (max C D)) (localPotential E (φ i) (p a)) x := by
    refine ⟨?_,?_,?_⟩
    · obtain ⟨hl,hr⟩ := ((h₀ i).2 ((chartAt E (p a)).symm x)).1
      rw [Real.norm_eq_abs]
      exact (abs_le.mpr ⟨hl,hr.trans ha.le⟩).trans (le_max_left _ _)
    · rw [← norm_iteratedFDeriv_one]
      exact (h₁ i a x hx).trans ((le_max_left C D).trans (le_max_right _ _))
    · rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
      exact (h₂ i a x hx).trans ((le_max_right C D).trans (le_max_right _ _))
  have he (a : ι) : UniformEquicontinuous
      (fun i (x : K a) ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a))) x) := by
    refine derivative_family_equicontinuous
      (u := fun i ↦ fderiv ℝ (fderiv ℝ (localPotential E (φ i) (p a)))) (hK.2.1 a) ?_ hg ?_
    · intro i x hx
      exact (((hloc i a x hx).fderiv_right (m := 2) (by simp)).fderiv_right
        (m := 1) le_rfl).differentiableAt_one
    · intro i x hx
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_fderiv]
      exact h₃ i a x hx
  obtain ⟨σ,hσ,v,b,hb,_,hv,hconv,_⟩ :=
    chart_ascoli hK (fun i ↦ (hs i).1) (fun i ↦ (h₀ i).1) (ha.le.trans (le_max_left _ _)) hu he
  refine ⟨σ,hσ,v,b,hb,hconv,smooth_of_cover hK ?_,?_⟩
  · intro a
    refine smooth_of_bounds (u := fun i ↦ localPotential E (φ (σ i)) (p a)) (hK.1 a)
      (hK.2.1 a) (fun i ↦ hloc (σ i) a) (fun x _ ↦ ?_) ?_
    · exact hconv.1.tendsto_at ((chartAt E (p a)).symm x)
    · intro k
      obtain ⟨N,hn,h⟩ := hD k
      exact ⟨N,hn,fun i ↦ h (σ i) a⟩
  · exact limit_solution (φ := φ ∘ σ) (F := F ∘ σ) hd hJ hw hχ (fun i ↦ hs (σ i))
      (fun x ↦ (hF x).comp hσ.tendsto_atTop) hb hK hv hconv

end MAKH.CTW
