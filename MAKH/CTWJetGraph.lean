module
public import MAKH.CTWJetLimit

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Classical
namespace MAKH.CTW.Jets
open MAKH.AH MAKH.Chart


variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace E M]
  {ι : Type*} [Fintype ι] {p : ι → M} {K : ι → Set E} {α : ℝ≥0}

local notation "I₀" => 𝓘(ℝ,E)

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

local instance (priority := high) : DistribSMul ℝ (Lin E (Lin E ℝ)) :=
  (inferInstance : NormedSpace ℝ (Lin E (Lin E ℝ))).toModule.toDistribMulAction.toDistribSMul

local instance (priority := high) : NormSMulClass ℝ (Lin E (Lin E ℝ)) :=
  NormedSpace.toNormSMulClass


abbrev Carrier (M : Type*) [MetricSpace M] (K : ι → Set E) :=
  C(M,ℝ) × ∀ i, Packet (interior (K i))

def space (p : ι → M) (K : ι → Set E) (α : ℝ≥0) : Submodule ℝ (Carrier M K) where
  carrier := {x | ∀ i, Valid α (localPotential E x.1 (p i)) (x.2 i)}
  zero_mem' _ := Valid.zero
  add_mem' hx hy i := (hx i).add isOpen_interior (hy i)
  smul_mem' r _ hx i := (hx i).smul r

theorem closed (p : ι → M) (K : ι → Set E) (α : ℝ≥0) :
    IsClosed (space p K α : Set (Carrier M K)) := by
  apply IsSeqClosed.isClosed
  intro u x hu ht i
  refine Valid.limit isOpen_interior (u:=fun n => localPotential E (u n).1 (p i))
    (fun n => hu n i) ?_ ((tendsto_pi_nhds.mp ht.snd_nhds) i)
  intro z _
  exact ((ContinuousMap.evalCLM ℝ _).continuous.tendsto x.1).comp ht.fst_nhds

instance complete (p : ι → M) (K : ι → Set E) (α : ℝ≥0) :
    CompleteSpace (space p K α) := by
  let : IsClosed (space p K α : Set (Carrier M K)) := closed p K α
  exact IsClosed.completeSpace_coe (s := (space p K α : Set (Carrier M K)))

def ev (p : ι → M) (K : ι → Set E) (α : ℝ≥0) : space p K α →L[ℝ] C(M,ℝ) where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val

omit [CompactSpace M] [Fintype ι] in
theorem injective : Function.Injective (ev p K α) := by
  intro x y he
  apply Subtype.ext
  refine Prod.ext he ?_
  funext i
  apply (x.property i).unique
  change x.val.1 = y.val.1 at he
  rw [he]
  exact y.property i

omit [CompactSpace M] [Fintype ι] in
theorem regular [IsManifold I₀ ∞ M] (hK : CoordinateCover p K) (hα : 0 < α)
    (x : space p K α) : ContMDiff I₀ 𝓘(ℝ) 2 (ev p K α x) := by
  have hh := regular_of_cover (m:=2) (ψ:=ev p K α x) hK
    (fun i => by simpa using! (x.property i).regular isOpen_interior hα)
  simpa using hh

theorem holder (x : space p K α) (i : ι) :
    HolderOnWith ‖x‖₊ α
      (fderiv ℝ (fderiv ℝ (localPotential E (ev p K α x) (p i)))) (interior (K i)) :=
  (x.property i).holder.mono_const (by
    rw [← NNReal.coe_le_coe,coe_nnNorm,coe_nnNorm]
    exact (norm_le_pi_norm x.val.2 i).trans (norm_snd_le x.val))

end MAKH.CTW.Jets
