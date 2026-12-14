module

public import MAKH.KahlerMassDC

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti TauCeti.Manifold Set Filter
open MAKH.Riemannian MAKH.AH MAKH.Intrinsic
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace MAKH.KahlerMass

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  {J : EndField E M} {ωg : TwoField E M} {φ : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 160000
set_option synthInstance.maxHeartbeats 50000


open ContinuousAlternatingMap

/-- Normalized alternation. Applying this map to a skew tensor preserves its values. -/
def alternating (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] E [⋀^Fin 2]→L[ℝ] ℝ :=
  (1/2 : ℝ) • (alternatizeUncurryFinCLM (n:=1) ℝ E ℝ).comp
    ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) (E [⋀^Fin 1]→L[ℝ] ℝ))
      (ofSubsingletonLIE (0:Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem alternating_apply (A : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ X Y, A X Y = -A Y X) (V : Fin 2 → E) :
    alternating E A V = A (V 0) (V 1) := by
  simp only [alternating,_root_.smul_apply,ContinuousLinearMap.comp_apply,
    alternatizeUncurryFinCLM_apply,ContinuousAlternatingMap.smul_apply,
    alternatizeUncurryFin_apply,smul_eq_mul]
  rw [Fin.sum_univ_two]
  simp only [Fin.val_zero,Fin.val_one,pow_zero,pow_one,one_smul,neg_smul]
  change (1/2:ℝ) * (A (V 0) (V 1) + -A (V 1) (V 0)) = _
  linarith only [hA (V 0) (V 1)]

theorem alternating_smooth (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ContDiff ℝ ∞ (alternating E) := by
  exact ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=E →L[ℝ] E →L[ℝ] ℝ)
    (F:=E [⋀^Fin 2]→L[ℝ] ℝ) (alternating E)

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]

def background (β : TwoField E M) : RoughForm I₀ M ℝ 2 :=
  fun x => alternating E (β x)

omit [IsManifold I₀ ∞ M] in
theorem background_chart (β : TwoField E M) (hβ : ∀ x X Y, β x X Y = -β x Y X)
    (p : M) (z : E) :
    (background β).inChartAt p z = alternating E (inFrameForm β p z) := by
  ext V
  rw [RoughForm.inChartAt_apply,mfderivWithin_of_mem_nhds (by simp [mfld_simps])]
  unfold background
  have hs : ∀ X Y, inFrameForm β p z X Y = -inFrameForm β p z Y X :=
    fun X Y => hβ _ (chartTangent p z X) (chartTangent p z Y)
  rw [alternating_apply (inFrameForm β p z) hs]
  exact alternating_apply (E:=E) (β ((extChartAt I₀ p).symm z)) (hβ _)
    (fun i => chartTangent p z (V i))

theorem background_smooth (hw : IsPositiveForm J ωg) :
    IsSmoothForm I₀ ∞ (background ωg) := by
  apply IsSmoothForm.of_contDiffWithinAt_inChartAt_self
  intro p
  rw [show (background ωg).inChartAt p = alternating E ∘ inFrameForm ωg p from
    funext (background_chart ωg hw.2.1 p)]
  have ha : ContDiffAt ℝ ∞ (inFrameForm ωg p) (extChartAt I₀ p p) :=
    (hw.1 p).contDiffAt (extChartAt_target_mem_nhds p)
  exact ((alternating_smooth E).contDiffAt.comp _ ha).contDiffWithinAt

theorem background_at_center (hw : IsPositiveForm J ωg) (p : M) (X Y : E) :
    background ωg p ![X,Y] = atCenter ωg p X Y := by
  have he := RoughForm.inChartAt_extChartAt_self (background ωg) p
  rw [background_chart _ hw.2.1] at he
  rw [← he]
  exact alternating_apply (atCenter ωg p) (center_skew hw p) ![X,Y]

/-- Kähler closedness of the background as a real differential form. -/
def Closed (β : TwoField E M) : Prop := mextDeriv (background β) = 0

def deformed (β : TwoField E M) (J : EndField E M) (φ : M → ℝ) :
    RoughForm I₀ M ℝ 2 := background β + (1/2:ℝ) • mextDeriv (dC J φ)

end MAKH.KahlerMass

