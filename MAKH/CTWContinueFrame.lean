module

public import MAKH.CTWContinueLocal

@[expose] public section

noncomputable section

open Bundle Filter Topology Set Module
open scoped Manifold ContDiff

namespace MAKH.CTW

open MAKH.Intrinsic MAKH.AH MAKH.Chart MAKH.Strong

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedRing Y] [NormedAlgebra ℝ Y]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]


local notation "I₀" => 𝓘(ℝ,E)

/-- A smooth coefficient on a chart has a global representative in the
function algebra on a fixed smaller neighbourhood, chosen independently
of the coefficient. -/
theorem local_algebra [T2Space M] (ev : Y →L[ℝ] C(M,ℝ)) (ι : X →L[ℝ] Y)
    (hinc : ∀ v : C^∞⟮I₀,M; ℝ⟯, ∃ x : X, ∀ p, ev (ι x) p = v p) (p : M) :
    ∃ U ∈ 𝓝 p, U ⊆ (chartAt E p).source ∧ ∀ f : E → ℝ,
      ContDiffOn ℝ ∞ f (chartAt E p).target → ∃ y, ∀ q ∈ U, ev y q = f (chartAt E p q) := by
  obtain ⟨ρ,_,_⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I₀) p).mem_iff.mp
    (univ_mem : (univ : Set M) ∈ 𝓝 p)
  refine ⟨(chartAt E p).source ∩ {q | ρ q = 1},
    inter_mem ((chartAt E p).open_source.mem_nhds (mem_chart_source E p)) ρ.eventuallyEq_one,
    inter_subset_left, fun f hf ↦ ?_⟩
  have hu : ContMDiffOn I₀ 𝓘(ℝ) ∞ (f ∘ chartAt E p) (chartAt E p).source := by
    intro q hq
    have h := (chartAt E p).open_target.contDiffOn_iff.mp hf ((chartAt E p).map_source hq)
    exact ((contMDiffAt_iff_contDiffAt.mpr h).comp q
      (contMDiffAt_extChartAt' (I := I₀) (n := ∞) hq)).contMDiffWithinAt
  obtain ⟨x,hx⟩ := hinc ⟨_,ρ.contMDiff_smul hu⟩
  refine ⟨ι x, fun q hq ↦ ?_⟩
  rw [hx]
  change ρ q • f (chartAt E p q) = _
  rw [show ρ q = 1 from hq.2,one_smul]

omit [IsManifold I₀ ∞ M] in
/-- Contraction with smooth vector fields follows from contraction with
constant coordinate vectors and multiplication in the function algebra. -/
theorem contract_local (ev : Y →L[ℝ] C(M,ℝ))
    (hmul : ∀ a b p, ev (a*b) p = ev a p * ev b p)
    (p : M) (U : Set M)
    (ha : ∀ f : E → ℝ, ContDiffOn ℝ ∞ f (chartAt E p).target →
      ∃ y, ∀ q ∈ U, ev y q = f (chartAt E p q))
    (D : X → M → E →L[ℝ] ℝ)
    (hD : ∀ u, ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U, ev (T x) q = D x q u)
    (A : E → E) (hA : ContDiffOn ℝ ∞ A (chartAt E p).target) :
    ∃ T : X →L[ℝ] Y, ∀ x, ∀ q ∈ U, ev (T x) q = D x q (A (chartAt E p q)) := by
  let b := finBasis ℝ E
  let l := fun i ↦ LinearMap.toContinuousLinearMap (b.coord i)
  choose c hc using fun i ↦ ha _ ((l i).contDiff.comp_contDiffOn hA)
  choose T hT using fun i ↦ hD (b i)
  refine ⟨∑ i, (ContinuousLinearMap.mul ℝ Y (c i)).comp (T i),fun x q hq ↦ ?_⟩
  simp only [_root_.sum_apply,map_sum,ContinuousMap.sum_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply',hmul,hc _ q hq,hT _ x q hq]
  change ∑ i, b.repr (A (chartAt E p q)) i * D x q (b i) = _
  simpa only [map_sum,map_smul,smul_eq_mul] using
    congrArg (D x q) (b.sum_repr (A (chartAt E p q)))

end MAKH.CTW
