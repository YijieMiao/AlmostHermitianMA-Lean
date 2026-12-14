module

public import MAKH.CTWRealBound

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg χ : TwoField E M} {F : M → ℝ}

local notation "I₀" => 𝓘(ℝ,E)

/-- For a smooth potential, any logarithmic representative of its
volume ratio is smooth. No admissibility is needed beyond positivity
of the displayed scalar ratio. -/
theorem log_residual_smooth (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) {u : M → ℝ} (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (c : ℝ)
    (he : ∀ p, realWedge (potentialForm u (inFrame J) (atCenter ωg) p)
      (potentialForm_skew _ _ _ p (center_skew hw p)) ^ n =
      Real.exp (F p + c) • realWedge (atCenter ωg p) (center_skew hw p) ^ n) :
    ContMDiff I₀ 𝓘(ℝ) ∞ F := by
  obtain ⟨W,hW⟩ := (exists_unique_volumePath hd hJ hw u).exists
  have h1 (p : M) : W 1 p = Real.exp (F p + c) := by
    have hn := realWedge_power_ne_zero hd _ (frame_square hJ p (mem_extChartAt_target p))
      (atCenter ωg p) (center_skew hw p) (center_type hw p) (center_positive hw p)
    apply smul_left_injective ℝ hn
    dsimp only
    rw [← hW 1 p,← he p]
    have eq (A B : Tensor E) (hA : ∀ v w, A v w = -A w v)
        (hB : ∀ v w, B v w = -B w v) (h : A = B) :
        realWedge A hA ^ n = realWedge B hB ^ n := by subst B; rfl
    refine eq _ _ _ _ ?_
    ext X Y
    simp only [potentialForm_apply,_root_.add_apply,_root_.smul_apply,smul_eq_mul,one_mul,
      direction_apply]
  intro p
  let a := extChartAt I₀ p
  let z := a p
  have hz : z ∈ a.target := mem_extChartAt_target p
  have hs : ContDiffAt ℝ ∞ (fun y : E ↦ ((1:ℝ),y)) z :=
    contDiffAt_const.prodMk contDiffAt_id
  have ht := (volume_chart_smooth hd hJ hu hW p 1 hz).comp z hs
  have hc : ContDiffAt ℝ ∞ (fun y ↦ Real.exp (F (a.symm y) + c)) z := by
    simpa only [Function.comp_def,h1] using ht
  have hl := (hc.log (Real.exp_pos _).ne').sub (contDiffAt_const (c := c))
  rw [contMDiffAt_iff_source,show range I₀ = univ by simp,contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt]
  simpa only [Real.log_exp,add_sub_cancel_right,Function.comp_def] using hl

end MAKH.CTW
