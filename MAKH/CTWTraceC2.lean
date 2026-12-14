module

public import MAKH.CTWTracePoly
public import MAKH.CTWTraceTest
public import MAKH.CTWTrace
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
variable {d : Type*} [Fintype d]
local notation "F₀" => EuclideanSpace ℝ d

omit [T2Space M] [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
private theorem param_smooth (p : M) (L : E ≃L[ℝ] F₀) (x : F₀)
    (hx : L.symm x ∈ (extChartAt I₀ p).target) :
    ContMDiffAt 𝓘(ℝ,F₀) I₀ ∞ (fun z => (extChartAt I₀ p).symm (L.symm z)) x := by
  have hy : L.symm x ∈ (chartAt E p).target := by simpa [mfld_simps] using hx
  have hh : ContMDiffAt I₀ I₀ ∞ (chartAt E p).symm (L.symm x) :=
    (contMDiffOn_chart_symm (L.symm x) hy).contMDiffAt ((chartAt E p).open_target.mem_nhds hy)
  exact hh.comp x (L.symm.toContinuousLinearMap.contMDiff x)

omit [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)] in
private theorem test_germ (p : M) (L : E ≃L[ℝ] F₀) (x : F₀)
    (hx : L.symm x ∈ (extChartAt I₀ p).target) {u : F₀ → ℝ} (h : ContDiff ℝ ∞ u) :
    ∃ v : C^∞⟮I₀,M; ℝ⟯, (fun z => v ((extChartAt I₀ p).symm (L.symm z))) =ᶠ[𝓝 x] u := by
  let A := (stdOrthonormalBasis ℝ E).repr.toContinuousLinearEquiv
  let T := A.symm.trans L
  have hx' : A.symm (T.symm x) ∈ (extChartAt I₀ p).target := by
    simpa only [T,ContinuousLinearEquiv.symm_trans_apply,ContinuousLinearEquiv.symm_symm,
      ContinuousLinearEquiv.symm_apply_apply] using hx
  obtain ⟨v,hv⟩ := local_test_germ p A (T.symm x) hx' (h.comp T.contDiff)
  refine ⟨v,?_⟩
  filter_upwards [T.symm.continuous.continuousAt.eventually hv] with z hz
  simp only [Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply] at hz
  simpa only [T,ContinuousLinearEquiv.symm_trans_apply,ContinuousLinearEquiv.symm_symm,
    ContinuousLinearEquiv.symm_apply_apply] using hz

omit [T2Space M] in
/-- The coefficient pair works simultaneously for every C² potential
in the fixed Euclidean chart. Its second-order coefficient is positive definite. -/
private theorem trace_at (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (p : M) (L : E ≃L[ℝ] F₀) (x : F₀)
    (ht : L.symm x ∈ (extChartAt I₀ p).target) :
    let e := EuclideanSpace.basisFun d ℝ
    let q := fun z => (extChartAt I₀ p).symm (L.symm z)
    ∃ (a : Matrix d d ℝ) (b : F₀), a.PosDef ∧
      ∀ (v g : M → ℝ), ContMDiff I₀ 𝓘(ℝ) 2 v → Canonical n hw v g →
      2 * g (q x) = (∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ (v ∘ q)) x (e i) (e j)) +
        fderiv ℝ (v ∘ q) x b := by
  intro e q
  obtain ⟨T,w,b,h⟩ := local_trace_frame hd hJ hw p (L.symm x) ht
  let W := w.toBasis.map (T.trans L).toLinearEquiv
  obtain ⟨a,ha,he⟩ := symbol_of_basis W e.toBasis
  refine ⟨a,L b,ha,?_⟩
  intro v g hv hg
  have ho : IsOpen (extChartAt I₀ p).target := by
    simpa [mfld_simps] using (chartAt E p).open_target
  have hv' : ContDiffAt ℝ 2 (localPotential E v p) (L.symm x) :=
    ho.contDiffOn_iff.mp (potential_smoothOn hv p (by simp [mfld_simps])) ht
  obtain ⟨h₁,h₂⟩ := jet_transport L hv'
  let U := localPotential E v p ∘ L.symm
  change 2 * g ((extChartAt I₀ p).symm (L.symm x)) =
    (∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ U) x (e.toBasis i) (e.toBasis j)) +
      fderiv ℝ U x (L b)
  rw [h v g hv hg, ← he]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ => (h₂ (T (w i)) (T (w i))).symm) (h₁ b).symm

variable [DecidableEq d]

set_option maxHeartbeats 1600000 in
/-- The canonical linearization is a smooth elliptic operator in every chart.
One matrix and one drift work for all functions, on the entire open set. -/
theorem local_trace_c2 (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (p : M) (L : E ≃L[ℝ] F₀) (Ω : Opens F₀)
    (ht : MapsTo L.symm Ω (extChartAt I₀ p).target) :
    let e := EuclideanSpace.basisFun d ℝ
    let q := fun z => (extChartAt I₀ p).symm (L.symm z)
    ∃ (a : F₀ → Matrix d d ℝ) (b : F₀ → F₀),
      (∀ i j, ContDiffOn ℝ ∞ (fun x => a x i j) Ω) ∧ ContDiffOn ℝ ∞ b Ω ∧
      (∀ x ∈ Ω, (a x).PosDef) ∧
      ∀ (v g : M → ℝ), ContMDiff I₀ 𝓘(ℝ) 2 v → Canonical n hw v g →
      ∀ x ∈ Ω, 2 * g (q x) = (∑ i, ∑ j, a x i j *
        fderiv ℝ (fderiv ℝ (v ∘ q)) x (e i) (e j)) + fderiv ℝ (v ∘ q) x (b x) := by
  intro e q
  have ex (x : F₀) : ∃ (a : Matrix d d ℝ) (b : F₀), x ∈ Ω →
      a.PosDef ∧ ∀ (v g : M → ℝ), ContMDiff I₀ 𝓘(ℝ) 2 v → Canonical n hw v g →
        2 * g (q x) = jetEval a b (v ∘ q) x := by
    by_cases hx : x ∈ Ω
    · obtain ⟨a,b,h⟩ := trace_at hd hJ hw p L x (ht hx)
      exact ⟨a,b,fun _ => h⟩
    exact ⟨0,0,fun h => (hx h).elim⟩
  choose a b hab using ex
  have hs (x : F₀) (hx : x ∈ Ω) :
      (∀ i j, ContDiffAt ℝ ∞ (fun z => a z i j) x) ∧ ContDiffAt ℝ ∞ b x := by
    have hΩ := Ω.isOpen.eventually_mem hx
    apply jet_smooth (hΩ.mono (fun z hz => (hab z hz).1))
    intro f hf
    obtain ⟨v,hv⟩ := test_germ p L x (ht hx) hf
    obtain ⟨g,hg,hg'⟩ := smooth_canonical hd hJ hw v
    have hc : ContDiffAt ℝ ∞ (g ∘ q) x :=
      ((hg' (q x)).comp x (param_smooth p L x (ht hx))).contDiffAt
    apply ((contDiffAt_const (c:=(2:ℝ))).mul hc).congr_of_eventuallyEq
    filter_upwards [hΩ,eventually_eventually_nhds.mpr hv] with z hz hz'
    exact (jetEval_germ (a z) (b z) (show (v ∘ q) =ᶠ[𝓝 z] f from hz')).symm.trans
      ((hab z hz).2 v g (v.contMDiff.of_le (by simp)) hg).symm
  exact ⟨a,b,fun i j x hx => ((hs x hx).1 i j).contDiffWithinAt,
    fun x hx => (hs x hx).2.contDiffWithinAt,fun x hx => (hab x hx).1,
    fun v g hv hg x hx => (hab x hx).2 v g hv hg⟩

end MAKH.CTW

