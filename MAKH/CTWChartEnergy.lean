module

public import MAKH.CTWChartEnergyFrame
public import MAKH.CTWChartEnergyMatrix
public import MAKH.CTWChartEnergyJet

@[expose] public section
noncomputable section
open Bundle Module Set Filter Topology
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.CTW
open AH Intrinsic Chart Strong
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}

local notation "I₀" => 𝓘(ℝ,E)

local notation "d₀" => Fin (finrank ℝ E)
local notation "F₀" => EuclideanSpace ℝ d₀

/-- The coefficient pair works simultaneously for every smooth potential
in the fixed Euclidean chart. Its second-order coefficient is positive definite. -/
theorem local_trace_at (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (p : M) (L : E ≃L[ℝ] F₀) (x : F₀)
    (ht : L.symm x ∈ (extChartAt I₀ p).target) :
    let e := EuclideanSpace.basisFun d₀ ℝ
    let q := fun z => (extChartAt I₀ p).symm (L.symm z)
    ∃ (a : Matrix d₀ d₀ ℝ) (b : F₀), a.PosDef ∧
      ∀ (v : C^∞⟮I₀,M; ℝ⟯) (g : C(M,ℝ)), Canonical n hw v g →
      2 * g (q x) = (∑ i, ∑ j, a i j * fderiv ℝ (fderiv ℝ (v ∘ q)) x (e i) (e j)) +
        fderiv ℝ (v ∘ q) x b := by
  intro e q
  obtain ⟨T,w,b,h⟩ := local_trace_frame hd hJ hw p (L.symm x) ht
  let W := w.toBasis.map (T.trans L).toLinearEquiv
  obtain ⟨a,ha,he⟩ := symbol_of_basis W e.toBasis
  refine ⟨a,L b,ha,?_⟩
  intro v g hg
  have hv : ContMDiff I₀ 𝓘(ℝ) 2 v := v.contMDiff.of_le (by simp)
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

end MAKH.CTW
