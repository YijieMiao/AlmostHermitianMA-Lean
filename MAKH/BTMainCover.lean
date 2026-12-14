module

public import MAKH.BTCover
public import MAKH.MainKahlerMeasure

@[expose] public section
noncomputable section
open MeasureTheory MAKH.AH MAKH.Intrinsic Bundle Metric Filter Topology Set
open scoped Manifold ContDiff
namespace MAKH.PaperOne

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ} {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M}
  [MeasurableSpace E] [BorelSpace E] {u F : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)

/-- A single local witness near each manifold point suffices. The
background still has to have potentials in its holomorphic atlas. -/
theorem boundedWeak_iff_cover (hJ : IsComplexField J) :
    BoundedWeak n J ωg u F ↔ PotentialAtlas J ωg ∧ UpperSemicontinuous u ∧
      ∀ m : M, BT.CoverAt n J ωg u F m := by
  constructor
  · intro h
    refine ⟨?_,h.1,fun m => ?_⟩
    · intro p z hz
      obtain ⟨r,hr,hs,j,hj,ψ,hψ,_⟩ := h.2 p z hz
      exact ⟨r,hr,hs,j,hj,ψ,hψ⟩
    · obtain ⟨r,hr,hs,j,hj,ψ,hψ,hp,hb,v,hv,he⟩ := h.2 m _ (mem_extChartAt_target m)
      exact ⟨m,mem_chart_source E m,_,r,mem_ball_self hr,hs,j,hj,ψ,hψ,v,hv,he.approx hp hb⟩
  · rintro ⟨hpot,hu,h⟩
    refine ⟨hu,fun p y hy => ?_⟩
    obtain ⟨r,hr,hp,I,hi,P,hP⟩ := hpot p y hy
    obtain ⟨⟨b,hb⟩,δ,hδ,hs,ha⟩ := BT.CoverAt.at_chart hJ hy (h _) hr hp hi hP
    have hI : ∀ X, I (I X) = -X := by
      rw [← hi y (mem_closedBall_self hr.le)]
      exact frame_square hJ p hy
    have hsub := hs.trans ball_subset_closedBall
    obtain ⟨hB,hpsh,he⟩ := (BT.approx_iff hI hδ).mp (ha b)
    exact ⟨δ,hδ,hsub.trans hp,I,fun x hx => hi x (hsub hx),P,
      fun x hx => hP x (hsub hx),hpsh,hB,b,hb,he⟩

/-- Equivalence between equality of regular measures in the atlas and
testing just one regularization on one covering chart near each point. -/
theorem boundedBT_iff_cover (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hF : Continuous F) :
    BoundedBT n J ωg u F ↔ PotentialAtlas J ωg ∧ UpperSemicontinuous u ∧
      ∀ m : M, BT.CoverAt n J ωg u F m :=
  (boundedBT_iff hJ hw hF).trans (boundedWeak_iff_cover hJ)

end MAKH.PaperOne
