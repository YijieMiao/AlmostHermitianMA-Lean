module

public import MAKH.BTBlockiUpper
public import MAKH.CTWLowerNormalize

@[expose] public section
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic MAKH.Strong Bundle Metric Filter Topology Set
open scoped Manifold ContDiff

namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  {u φ F : M → ℝ} {b : ℝ}

local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 1100000

variable [MeasurableSpace E] [BorelSpace E] [CompactSpace M] [ConnectedSpace M]

/-- Uniqueness up to an additive constant for common local measures when
one bounded potential is C² and strictly admissible. Neither a prescribed
right hand side, any Dini condition, a mass normalization, nor continuity
of the second potential is assumed. -/
theorem blocki_of_c2_positive (hd : Module.finrank ℝ E = 2*n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (h : CommonBT n J ωg u φ) (hφ : ContMDiff I₀ 𝓘(ℝ) 2 φ)
    (hp : ∀ p X, X ≠ 0 → 0 < potentialForm φ (inFrame J) (atCenter ωg) p X
      (inFrame J p (chartAt E p p) X)) :
    ∃ c : ℝ, ∀ p, u p - φ p = c := by
  have he (p : M) := volume_ratio _ (frame_square hJ p (mem_extChartAt_target p)) hd
    _ _ (potentialForm_skew φ _ _ p (center_skew hw p))
    (potentialForm_type _ _ _ _ (frame_square hJ p (mem_extChartAt_target p)) (center_type hw p))
    (hp p) (center_skew hw p) (center_type hw p) (center_positive hw p)
  choose F hF using fun p => (he p).exists
  obtain ⟨a,hg,hs⟩ := CTW.normalize_equation_two (F:=F) (b:=0) hd hJ hw hw hφ
    (fun p => by simpa only [add_zero] using hF p)
  have ht := h.positive_upper hd hJ hw a hs
  let f := u - fun p => φ p - a
  have hc : UpperSemicontinuous f := by
    unfold f
    rw [sub_eq_add_neg]
    exact h.1.add hg.continuous.neg.upperSemicontinuous
  obtain ⟨p,_,hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn univ_nonempty
    isCompact_univ (hc.upperSemicontinuousOn univ)
  have hall := usc_maximum_manifold hc (upper_local hd hJ hs h.1 ht) (x:=p)
    (fun y => hmax (mem_univ y))
  refine ⟨u p - φ p,fun y => ?_⟩
  have hh : u y - (φ y - a) = u p - (φ p - a) := hall y
  linarith

end MAKH.PaperOne
