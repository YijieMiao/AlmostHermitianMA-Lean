module

public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.HolderNorm
public import MAKH.CTWRealSmooth

@[expose] public section

noncomputable section
open Filter Topology Set Metric
open scoped ContDiff NNReal BoundedContinuousFunction
namespace MAKH.CTW.HSpace
variable {M : Type*} [MetricSpace M] [CompactSpace M] {α : ℝ≥0}

abbrev Carrier (M : Type*) [MetricSpace M] :=
  C(M,ℝ) × (WithDiscreteTopology (M × M) →ᵇ ((ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))

/-- Upper triangular representation. Its off-diagonal entry is the
normalized difference quotient; no limiting value is imposed on the diagonal. -/
def mat (w x y : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  let a := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b := ContinuousLinearMap.snd ℝ ℝ ℝ
  (x • a + (w * (x-y)) • b).prod (y • b)

theorem mat_apply (w x y : ℝ) (v : ℝ × ℝ) :
    mat w x y v = (x*v.1 + w*(x-y)*v.2,y*v.2) := rfl

theorem mat_mul (w x y a b : ℝ) : mat w x y * mat w a b = mat w (x*a) (y*b) := by
  apply ContinuousLinearMap.ext
  intro v
  rw [mul_apply_eq_comp, mat_apply, mat_apply, mat_apply]
  congr 1 <;> dsimp <;> ring

def space (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    Subalgebra ℝ (Carrier M) where
  carrier := {x | ∀ p q, x.2 (WithTopology.toTopology ⊥ (p,q)) =
    mat (dist p q ^ (α:ℝ))⁻¹ (x.1 p) (x.1 q)}
  add_mem' := by
    intro x y hx hy p q
    change x.2 _ + y.2 _ = mat _ (x.1 p+y.1 p) (x.1 q+y.1 q)
    rw [hx p q, hy p q]
    apply ContinuousLinearMap.ext
    intro v
    rw [add_apply, mat_apply, mat_apply, mat_apply]
    ext <;> simp <;> ring
  mul_mem' := by
    intro x y hx hy p q
    change x.2 _ * y.2 _ = mat _ (x.1 p*y.1 p) (x.1 q*y.1 q)
    rw [hx p q, hy p q, mat_mul]
  algebraMap_mem' := by
    intro r p q
    rw [Algebra.algebraMap_eq_smul_one]
    apply ContinuousLinearMap.ext
    intro v
    change r • v = mat _ (r*1) (r*1) v
    simp [mat_apply]
    rfl
  zero_mem' := by
    intro p q
    change 0 = mat _ 0 0
    simp [mat]
    rfl
  one_mem' := by
    intro p q
    apply ContinuousLinearMap.ext
    intro v
    change v = mat _ 1 1 v
    simp [mat_apply]

theorem closed (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    IsClosed (space M α : Set (Carrier M)) := by
  change IsClosed {x : Carrier M | ∀ p q, x.2 (WithTopology.toTopology ⊥ (p,q)) =
    mat (dist p q ^ (α:ℝ))⁻¹ (x.1 p) (x.1 q)}
  simp only [ContinuousLinearMap.ext_iff, ofPred_forall]
  apply isClosed_iInter
  intro p
  apply isClosed_iInter
  intro q
  apply isClosed_iInter
  intro v
  apply isClosed_eq
  · exact ((BoundedContinuousFunction.evalCLM ℝ _).continuous.comp
      continuous_snd).clm_apply continuous_const
  · simp only [mat_apply]
    fun_prop

instance complete (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    CompleteSpace (space M α) := by
  let : IsClosed (space M α : Set (Carrier M)) := closed M α
  exact IsClosed.completeSpace_coe (s := (space M α : Set (Carrier M)))

def ev (M : Type*) [MetricSpace M] [CompactSpace M] (α : ℝ≥0) :
    (space M α) →L[ℝ] C(M,ℝ) where
  toFun x := x.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_fst.comp continuous_subtype_val

theorem injective : Function.Injective (ev M α) := by
  intro x y h
  change x.val.1 = y.val.1 at h
  apply Subtype.ext
  refine Prod.ext h ?_
  apply BoundedContinuousFunction.ext
  rintro ⟨p,q⟩
  rw [x.property p q, y.property p q, h]

theorem one (p : M) : ev M α 1 p = 1 := rfl

theorem mul (x y : space M α) (p : M) :
    ev M α (x*y) p = ev M α x p * ev M α y p := rfl

end MAKH.CTW.HSpace
