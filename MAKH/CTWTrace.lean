module

public import MAKH.CTWTracePoly
public import MAKH.CTWTraceTest
public import MAKH.CTWChartEnergy
public import MAKH.CTWSmoothCanon

@[expose] public section
noncomputable section
open Bundle Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff
namespace MAKH.CTW
open AH
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "d₀" => Fin (Module.finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

set_option maxHeartbeats 1600000 in
/-- The canonical linearization is a smooth elliptic operator in every chart.
One matrix and one drift work for all functions, on the entire open set. -/
theorem local_trace (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (p : M) (L : E ≃L[ℝ] F₀) (Ω : Opens F₀)
    (ht : MapsTo L.symm Ω (extChartAt I₀ p).target) :
    let e := EuclideanSpace.basisFun d₀ ℝ
    let q := fun z => (extChartAt I₀ p).symm (L.symm z)
    ∃ (a : F₀ → Matrix d₀ d₀ ℝ) (b : F₀ → F₀),
      (∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) ∧ ContDiffOn ℝ ∞ b Ω ∧
      (∀ x ∈ Ω, (a x).PosDef) ∧
      ∀ (v : C^∞⟮I₀,M; ℝ⟯) (g : C(M,ℝ)), Canonical n hw v g →
      ∀ x ∈ Ω, 2 * g (q x) = (∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ (v ∘ q)) x (e i) (e j)) + fderiv ℝ (v ∘ q) x (b x) := by
  intro e q
  have ex (x : F₀) : ∃ (a : Matrix d₀ d₀ ℝ) (b : F₀), x ∈ Ω →
      a.PosDef ∧ ∀ (v : C^∞⟮I₀,M; ℝ⟯) (g : C(M,ℝ)), Canonical n hw v g →
        2 * g (q x) = jetEval a b (v ∘ q) x := by
    by_cases hx : x ∈ Ω
    · obtain ⟨a,b,h⟩ := local_trace_at hd hJ hw p L x (ht hx)
      exact ⟨a,b,fun _ => h⟩
    exact ⟨0,0,fun h => (hx h).elim⟩
  choose a b hab using ex
  have hs (x : F₀) (hx : x ∈ Ω) :
      (∀ i j, ContDiffAt ℝ ∞ (fun z => a z i j) x) ∧ ContDiffAt ℝ ∞ b x := by
    have hΩ := Ω.isOpen.eventually_mem hx
    apply jet_smooth (hΩ.mono (fun z hz => (hab z hz).1))
    intro f hf
    obtain ⟨v,hv⟩ := local_test_germ p L x (ht hx) hf
    obtain ⟨g,hg,hg'⟩ := smooth_canonical hd hJ hw v
    have hc : ContDiffAt ℝ ∞ (g ∘ q) x :=
      ((hg' (q x)).comp x (local_param_smooth p L x (ht hx))).contDiffAt
    apply ((contDiffAt_const (c:=(2:ℝ))).mul hc).congr_of_eventuallyEq
    filter_upwards [hΩ,eventually_eventually_nhds.mpr hv] with z hz hz'
    exact (jetEval_germ (a z) (b z) (show (v ∘ q) =ᶠ[𝓝 z] f from hz')).symm.trans
      ((hab z hz).2 v g hg).symm
  exact ⟨a,b,fun i j x hx => ((hs x hx).1 i j).contDiffWithinAt,
    fun x hx => (hs x hx).2.contDiffWithinAt,fun x hx => (hab x hx).1,
    fun v g hv x hx => (hab x hx).2 v g hv⟩

end MAKH.CTW
