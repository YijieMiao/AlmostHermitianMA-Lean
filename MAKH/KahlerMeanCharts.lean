module

public import MAKH.AscoliApprox
public import MAKH.Mean
public import MAKH.JetTaylor

@[expose] public section
noncomputable section
open Bundle Filter Topology Set MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.AH
open MAKH.Intrinsic MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 680000

variable {ι τ : Type*} {p : ι → M} {K : ι → Set E} {C : ℝ} {u : M → ℝ}

/-- The chart Hessians coincide as functions, including all the differences
appearing in the Hölder seminorms. -/
theorem mean_derivatives (u : M → ℝ) (a : M) (c : ℝ) :
    fderiv ℝ (localPotential E (fun x => u x-c) a) = fderiv ℝ (localPotential E u a) ∧
    Jet.d2 (localPotential E (fun x => u x-c) a) = Jet.d2 (localPotential E u a) := by
  have h := (Chart.shift (fun _ => 0) (localPotential E u a) c)
  exact ⟨h.1,h.2.1⟩

theorem mean_quotient (u : M → ℝ) (a : M) (c α : ℝ) (X Y x y : E) :
    partialHolderQuotient α (localPotential E (fun m => u m-c) a) X Y x y =
      partialHolderQuotient α (localPotential E u a) X Y x y := by
  have he := (mean_derivatives (E:=E) u a c).2
  unfold Jet.d2 at he
  simp only [partialHolderQuotient,secondPartial,he]

theorem mean_chartC2 (c : ℝ)
    (hb : ∀ a, ∀ y ∈ interior (K a), JetBound C (localPotential E u (p a)) y) :
    chartC2 p K (fun x => u x-c) ≤ chartC2 p K u + |c| := by
  have hn : 0 ≤ chartC2 p K u := by
    apply Real.sSup_nonneg
    rintro _ ⟨_,_,_,rfl⟩
    positivity
  let S := {t | ∃ a, ∃ y ∈ interior (K a),
    let v := localPotential E u (p a)
    ‖v y‖ + ‖fderiv ℝ v y‖ + ‖fderiv ℝ (fderiv ℝ v) y‖ = t}
  have hs : BddAbove S := by
    refine ⟨3*C,?_⟩
    rintro _ ⟨a,y,hy,rfl⟩
    obtain ⟨h₁,h₂,h₃⟩ := hb a y hy
    linarith only [h₁,h₂,h₃]
  refine Real.sSup_le ?_ (add_nonneg hn (abs_nonneg _))
  rintro _ ⟨a,y,hy,rfl⟩
  obtain ⟨hd,_⟩ := mean_derivatives (E:=E) u (p a) c
  rw [hd]
  let v := localPotential E u (p a)
  have hh : ‖v y‖ + ‖fderiv ℝ v y‖ + ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ chartC2 p K u :=
    le_csSup hs (show _ ∈ S from ⟨a,y,hy,rfl⟩)
  change ‖v y-c‖ + ‖fderiv ℝ v y‖ + ‖fderiv ℝ (fderiv ℝ v) y‖ ≤ _
  rw [← Real.norm_eq_abs]
  linarith only [norm_sub_le (v y) c,hh]

theorem mean_chartHolder [Fintype ι] [Fintype τ] (c α : ℝ) (e : OrthonormalBasis τ ℝ E)
    (hb : ∀ a, ∀ y ∈ interior (K a), JetBound C (localPotential E u (p a)) y) :
    chartHolder p K e α (fun x => u x-c) ≤ chartHolder p K e α u + |c| := by
  simp only [chartHolder,partialHolderSeminorm,mean_quotient]
  rw [add_right_comm (chartC2 p K u)]
  exact add_le_add (mean_chartC2 c hb) le_rfl

/-- A genuine cover converts local value bounds into an intrinsic
supremum bound on the whole manifold. -/
theorem cover_global_value (hK : CoordinateCover p K)
    (hb : ∀ a, ∀ y ∈ interior (K a), JetBound C (localPotential E u (p a)) y) (x : M) :
    ‖u x‖ ≤ C := by
  obtain ⟨a,hx,hy⟩ := hK.2.2.2 x
  simpa only [localPotential,Function.comp_apply,(chartAt E (p a)).left_inv hx] using
    (hb a _ hy).1

end MAKH.AH
