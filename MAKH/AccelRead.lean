module
public import MAKH.AccelJet
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter CovariantDerivative
open scoped ContDiff Manifold Topology
namespace MAKH.Accel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
open MAKH.GeoPath
set_option maxHeartbeats 1250000

def coeff (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (p : M) : E → E →L[ℝ] E →L[ℝ] E :=
  localConnection E p ∘ (extChartAt 𝓘(ℝ,E) p).symm

theorem coeff_smooth (p : M) {z : E} (hz : z ∈ (extChartAt I₀ p).target) :
    ContDiffAt ℝ ∞ (coeff E p) z := by
  let e := trivializationAt E (TangentSpace I₀) p
  let a := extChartAt I₀ p
  have := (leviCivitaConnection I₀ M).contMDiffCovariantDerivativeOn_of_isOpen (n:=∞) e.open_baseSet
  have : ContMDiffVectorBundle (∞ + 1) E (TangentSpace I₀ : M → Type _) I₀ := by
    simpa using (inferInstance : ContMDiffVectorBundle ∞ E (TangentSpace I₀ : M → Type _) I₀)
  have hΓ : ContMDiffAt I₀ 𝓘(ℝ, E →L[ℝ] E →L[ℝ] E) ∞ (localConnection E p) (a.symm z) :=
    (contMDiffOn_christoffelMap (n:=∞) (Module.finBasis ℝ E)
      ((leviCivitaConnection I₀ M).isCovariantDerivativeOn (s := e.baseSet))).contMDiffAt
        (e.open_baseSet.mem_nhds (by simpa [e,a] using a.map_target hz))
  exact (hΓ.comp z ((contMDiffOn_extChartAt_symm p).contMDiffAt
    (extChartAt_target_mem_nhds' hz))).contDiffAt

theorem coeff_comm (p : M) {z : E} (hz : z ∈ (extChartAt I₀ p).target) (X Y : E) :
    coeff E p z X Y = coeff E p z Y X := by
  have htor : (leviCivitaConnection I₀ M).IsTorsionFree :=
    (isTorsionFree_iff_torsion_eq_zero _).2 (torsion_leviCivitaConnection_eq_zero I₀)
  have : IsManifold I₀ (minSmoothness ℝ 2) M := IsManifold.of_le (n:=∞) (by simp)
  exact christoffelMap_comm htor (Module.finBasis ℝ E) p ((extChartAt I₀ p).map_target hz) X Y

theorem read_acceleration (p : M) {γ : ℝ → M}
    (hγ : ContMDiffAt 𝓘(ℝ) I₀ ∞ γ 0) (hp : γ 0 ∈ (extChartAt I₀ p).source) :
    let T := (trivializationAt E (TangentSpace I₀) p).continuousLinearMapAt ℝ (γ 0)
    let c := extChartAt I₀ p ∘ γ
    T (acceleration (leviCivitaConnection I₀ M) γ 0) =
      deriv (deriv c) 0 + coeff E p (c 0) (deriv c 0) (deriv c 0) := by
  intro T c
  let e := trivializationAt E (TangentSpace I₀) p
  let V := curveVelocity I₀ γ
  have hx : γ 0 ∈ e.baseSet := by simpa [e] using hp
  have hd := hγ.mdifferentiableAt (by simp)
  have hV : MDifferentiableAt 𝓘(ℝ) (I₀).tangent (fun s ↦ TotalSpace.mk' E (γ s) (V s)) 0 := by
    have hh : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I₀ ∞ (fun z : ℝ × ℝ ↦ γ z.2) (0,0) :=
      hγ.comp (0,0) contDiff_snd.contDiffAt.contMDiffAt
    exact ((hh.contMDiffAt_curveVelocity_snd (f:=fun _ => γ) (m:=1) (by simp)).comp 0
      (contDiff_prodMk_right (0:ℝ)).contMDiff.contMDiffAt).mdifferentiableAt one_ne_zero
  have heq : deriv c =ᶠ[𝓝 0] sectionCoord ℝ (F:=E) γ V p := by
    have hh := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hγ.of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp))
    filter_upwards [hh,hγ.continuousAt.eventually
      ((isOpen_extChartAt_source (I:=I₀) p).mem_nhds hp)] with s hs ht
    rw [sectionCoord_apply]
    exact (base_coord_deriv p ht (hs.mdifferentiableAt one_ne_zero)).deriv
  have hread := symmL_alongCurveInChartWithin (leviCivitaConnection I₀ M) γ V hx
    (hd.mdifferentiableWithinAt (s:=univ))
    (differentiableWithinAt_sectionCoord γ V hV.mdifferentiableWithinAt
      (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I₀) (γ 0)))
  rw [alongCurveWithin_univ] at hread
  have he := congrArg T hread
  unfold T at he
  rw [e.continuousLinearMapAt_symmL hx, alongCurveInChartWithin_apply] at he
  simp only [derivWithin_univ] at he
  have hc : coeff E p (c 0) = localConnection E p (γ 0) := by
    simp only [coeff,c,Function.comp_apply,(extChartAt I₀ p).left_inv hp]
  rw [hc,heq.deriv_eq]
  rw [← heq.self_of_nhds] at he
  rw [acceleration_def]
  exact he.symm
end MAKH.Accel
