module

public import MAKH.KahlerMeanBounds
public import MAKH.MainKahler
public import MAKH.BTSharedBarrier

@[expose] public section
noncomputable section
open Bundle Filter Topology Set MeasureTheory Metric
open scoped Manifold ContDiff

namespace MAKH.BT
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {J : E →L[ℝ] E} {z : E} {R : ℝ} {u : E → ℝ} {w : ℕ → E → ℝ}

theorem DecreasesTo.translate (h : DecreasesTo J z R u w) (c : ℝ) :
    DecreasesTo J z R (fun x => u x - c) (fun k x => w k x - c) := by
  refine ⟨fun k => ?_,fun x hx i k hik => sub_le_sub (h.2.1 x hx hik) le_rfl,?_⟩
  · simpa only [sub_eq_add_neg] using (h.1 k).add_const (-c)
  · intro x hx
    exact (h.2.2 x hx).sub_const c

theorem density_translate {n : ℕ} (v : Fin n → E) (J : E →L[ℝ] E) (u : E → ℝ) (c : ℝ) :
    density J v (fun x => u x - c) = density J v u := by
  funext x
  simp only [density,matrix,(Chart.shift (fun _ => J) u c).2.2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {n : ℕ} {v : Fin n → E} {f : E → ℝ}

theorem WeakEquation.translate (h : WeakEquation J v z R u f) (c : ℝ) :
    WeakEquation J v z R (fun x => u x-c) f := by
  intro b hb g hg hs
  have h' := hb.translate (-c)
  simp only [sub_neg_eq_add,sub_add_cancel] at h'
  have hw := h _ h' g hg hs
  have he (k : ℕ) :
      density J v (fun x => b k x + c) = density J v (b k) := by
    simpa only [sub_neg_eq_add] using density_translate v J (b k) (-c)
  simpa only [he] using hw

end MAKH.BT

namespace MAKH.PaperOne
open MAKH.AH MAKH.Intrinsic

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    {J : EndField E M} {ωg : TwoField E M} {n : ℕ}
    {u F : M → ℝ}

theorem BoundedWeak.translate (h : BoundedWeak n J ωg u F) (c : ℝ) :
    BoundedWeak n J ωg (fun x => u x-c) F := by
  refine ⟨?_,?_⟩
  · simp only [sub_eq_add_neg]
    exact h.1.add (continuous_const (y:=-c)).upperSemicontinuous
  intro p z hz
  obtain ⟨r,hr,hs,j,hj,ψ,hψ,⟨w,hw⟩,⟨B,hB⟩,v,hv,he⟩ := h.2 p z hz
  refine ⟨r,hr,hs,j,hj,ψ,hψ,?_⟩
  have ht : localPotential E (fun x => u x-c) p + ψ =
      fun y => (localPotential E u p + ψ) y - c := by
    funext y
    simp only [localPotential,Function.comp_apply,Pi.add_apply]
    ring
  rw [ht]
  refine ⟨⟨_,hw.translate c⟩,⟨B+|c|,fun y hy => ?_⟩,v,hv,he.translate c⟩
  exact (abs_sub _ _).trans (add_le_add (hB y hy) le_rfl)

theorem BoundedWeak.normalize [CompactSpace M] [Nonempty M]
    (h : BoundedWeak n J ωg u F) :
    ∃ c : ℝ, BoundedWeak n J ωg (fun x => u x-c) F ∧
      sSup (range (fun x => u x-c)) = 0 := by
  obtain ⟨p,_,hp⟩ := UpperSemicontinuousOn.exists_isMaxOn univ_nonempty isCompact_univ
    (h.1.upperSemicontinuousOn univ)
  refine ⟨u p,h.translate _,IsGreatest.csSup_eq ?_⟩
  refine ⟨⟨p,sub_self _⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact sub_nonpos.mpr (hp (mem_univ x))

end MAKH.PaperOne

namespace MAKH

theorem centered_translate {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M) [IsProbabilityMeasure μ]
    (u : M → ℝ) (c : ℝ) (h : Continuous (fun x => u x-c)) :
    (fun x => u x-c - ∫ y, u y-c ∂μ) = fun x => u x - ∫ y, u y ∂μ := by
  have hc : Continuous u := by simpa only [sub_add_cancel] using h.fun_add (continuous_const (y:=c))
  have hi : Integrable u μ := by
    rw [← integrableOn_univ]
    exact hc.continuousOn.integrableOn_compact isCompact_univ
  funext x
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  ring

end MAKH
