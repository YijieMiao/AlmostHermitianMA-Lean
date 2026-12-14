module
public import MAKH.CTWJetBasic

@[expose] public section
noncomputable section
open Bundle Filter Topology Set Metric
open scoped NNReal ContDiff Manifold BoundedContinuousFunction Classical
namespace MAKH.CTW.Jets
open MAKH.AH MAKH.Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    {α : ℝ≥0} {f g : E → ℝ}

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096

local instance (priority := high) : DistribSMul ℝ (Lin E (Lin E ℝ)) :=
  (inferInstance : NormedSpace ℝ (Lin E (Lin E ℝ))).toModule.toDistribMulAction.toDistribSMul

local instance (priority := high) : NormSMulClass ℝ (Lin E (Lin E ℝ)) :=
  NormedSpace.toNormSMulClass


variable {Y : Type*} [NormedAddCommGroup Y]

def read (a : Field U Y) (x : E) : Y := if hx : x ∈ U then get a ⟨x,hx⟩ else 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem read_eq (a : Field U Y) {x : E} (hx : x ∈ U) : read a x = get a ⟨x,hx⟩ :=
  dite_eq_left hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem read_uniform {a : ℕ → Field U Y} {b : Field U Y} (h : Tendsto a atTop (𝓝 b)) :
    TendstoUniformlyOn (fun i => read (a i)) (read b) atTop U := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with i hi x hx
  rw [read_eq _ hx, read_eq _ hx,dist_comm]
  exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hi

theorem Valid.limit (ho : IsOpen U) {u : ℕ → E → ℝ}
    {a : ℕ → Packet U} {b : Packet U}
    (ha : ∀ i, Valid α (u i) (a i)) (hf : ∀ x ∈ U, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (ht : Tendsto a atTop (𝓝 b)) : Valid α f b := by
  have h1 := read_uniform ht.fst_nhds
  have h2 := read_uniform ht.snd_nhds.fst_nhds
  have hp : ∀ x ∈ U, HasFDerivAt f (read b.1 x) x := by
    intro x hx
    refine hasFDerivAt_of_tendstoUniformlyOn ho h1 ?_ hf hx
    intro i y hy
    rw [read_eq _ hy]
    exact (ha i ⟨y,hy⟩).1
  have hf' : ∀ x ∈ U, Tendsto (fun i => fderiv ℝ (u i) x) atTop (𝓝 (fderiv ℝ f x)) := by
    intro x hx
    rw [(hp x hx).fderiv]
    apply (h1.tendsto_at hx).congr'
    filter_upwards with i
    rw [read_eq _ hx]
    exact (ha i ⟨x,hx⟩).1.fderiv.symm
  intro x
  refine ⟨by simpa only [read_eq _ x.property] using hp x.val x.property,?_,?_⟩
  · rw [← read_eq _ x.property]
    refine hasFDerivAt_of_tendstoUniformlyOn ho h2 ?_ hf' x.property
    intro i y hy
    rw [read_eq _ hy]
    exact (ha i ⟨y,hy⟩).2.1
  intro y
  have hd (z : U) : Tendsto (fun i => get (a i).2.1 z) atTop (𝓝 (get b.2.1 z)) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht.snd_nhds.fst_nhds).tendsto_at _
  have hq : Tendsto (fun i => get (a i).2.2 (x,y)) atTop (𝓝 (get b.2.2 (x,y))) :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht.snd_nhds.snd_nhds).tendsto_at _
  exact tendsto_nhds_unique hq (((hd x).sub (hd y)).const_smul _ |>.congr'
    (Eventually.of_forall fun i => ((ha i x).2.2 y).symm))
end MAKH.CTW.Jets
