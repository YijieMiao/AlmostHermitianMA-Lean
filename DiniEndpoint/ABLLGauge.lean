module

public import DiniEndpoint.ABLLExchange
public import DiniEndpoint.ABGaugeBounds
public import DiniEndpoint.ABDetEntries

/-! Passing from derivative bounds in a unitary gauge to arbitrary unit directions. -/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology CovariantDerivative
open scoped ContDiff Manifold
namespace MAKH.AB.Cov

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 4096
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {x : M}


def firstMap (X : Field I x) := leviCivitaConnection I M X.val x

def secondMap (X Z : Field I x) : TangentSpace I x →L[ℝ] TangentSpace I x :=
  firstMap (cov X Z) - (firstMap Z).comp (firstMap X)

theorem secondMap_apply (A X Z : Field I x) :
    secondMap X Z (A.val x) = second A X Z := rfl

/-- The curvature identity makes the other slot linear as well. -/
def secondMapRight (A Z : Field I x) : TangentSpace I x →ₗ[ℝ] TangentSpace I x :=
  (secondMap A Z).toLinearMap +
    ((leviCivitaConnection I M).curvatureTensor x (A.val x)).flip (Z.val x)

theorem secondMapRight_apply (A X Z : Field I x) :
    secondMapRight A Z (X.val x) = second A X Z := by
  change second X A Z + (curvature A X Z).val x = second A X Z
  rw [cov_commute,second,second]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E
  (fun x : M ↦ TangentSpace I x)] in
theorem basis_bound {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (L : TangentSpace I x →ₗ[ℝ] TangentSpace I x) {C : ℝ} (h : ∀ i, ‖L (b i)‖ ≤ C)
    (V : TangentSpace I x) (hv : ‖V‖ ≤ 1) :
    ‖L V‖ ≤ Fintype.card ι * C := by
  conv_lhs => rw [← b.sum_repr' V,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : ι, C := by
      apply Finset.sum_le_sum
      intro i _
      rw [map_smul,norm_smul]
      have hn := norm_inner_le_norm (𝕜:=ℝ) (b i) V
      rw [b.orthonormal.1,one_mul] at hn
      exact (mul_le_of_le_one_left (norm_nonneg _) (hn.trans hv)).trans (h i)
    _ = _ := by simp

theorem second_unit_bounds {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (TangentSpace I x))
    (B : ι → Field I x) (hb : ∀ i, (B i).val x = b i) (Z : Field I x)
    {C : ℝ} (h : ∀ i, ‖(cov (B i) Z).val x‖ ≤ C)
    (h2 : ∀ i j, ‖second (B i) (B j) Z‖ ≤ 2*C)
    (V : Field I x) (hv : ‖V.val x‖ ≤ 1) :
    ‖(cov V Z).val x‖ ≤ Fintype.card ι * C ∧
    ‖second V V Z‖ ≤ Fintype.card ι * (Fintype.card ι * (2*C)) := by
  refine ⟨basis_bound b (firstMap Z).toLinearMap (fun i => ?_) _ hv,?_⟩
  · rw [← hb]
    exact h i
  rw [← secondMapRight_apply]
  apply basis_bound b _ _ _ hv
  intro j
  rw [← hb,secondMapRight_apply,← secondMap_apply]
  exact basis_bound b (secondMap (B j) Z).toLinearMap (fun i => by rw [← hb]; exact h2 i j) _ hv

end MAKH.AB.Cov

namespace MAKH.AB
open MAKH.AH Cov
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u : M → ℝ} {x : M}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Idx" => Fin n ⊕ Fin n
local notation "Ext" => Idx ⊕ (Idx × Idx)

def gaugeConstant (n : ℕ) (C : ℝ) := C + 2*n*C + 2*n*(2*n*(2*C))

theorem DiagonalGauge.unit_bound (P : DiagonalGauge n J ωg u F x)
    (hd : Module.finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    {C : ℝ} (hC : 0 ≤ C) (hP : P.bound C)
    (Z : Cov.Field I₀ x) (hz : ∃ k : Ext, Z.val = expanded J P.X k)
    (V : Cov.Field I₀ x) (hv : ‖V.val x‖ ≤ 1) :
    ‖Z.val x‖ ≤ gaugeConstant n C ∧
    ‖(cov V Z).val x‖ ≤ gaugeConstant n C ∧ ‖second V V Z‖ ≤ gaugeConstant n C := by
  obtain ⟨b,hb,hb'⟩ := P.adapted hd hJ hw hg
  let B : Idx → Cov.Field I₀ x := Sum.elim P.fx (P.fy hJ)
  have he (i : Idx) : (B i).val x = b i := by
    cases i with
    | inl i => rw [hb]; exact P.X_center i
    | inr i => rw [hb',hb]; exact congrArg (J x) (P.X_center i)
  obtain ⟨k,hk⟩ := hz
  have hz' : ‖Z.val x‖ ≤ C := by rw [hk]; exact (hP k k k).1
  have h1 (i : Idx) : ‖(cov (B i) Z).val x‖ ≤ C := by
    change ‖directional E ((B i).val) Z.val x‖ ≤ C
    rw [hk]
    cases i with
    | inl i => exact (hP (.inl (.inl i)) k k).2.1
    | inr i => exact (hP (.inl (.inr i)) k k).2.1
  have h2 (i j : Idx) : ‖second (B i) (B j) Z‖ ≤ 2*C := by
    have he' (i : Idx) : (B i).val = expanded J P.X (.inl i) := by cases i <;> rfl
    rw [second,two_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · change ‖directional E ((B i).val) (directional E ((B j).val) Z.val) x‖ ≤ C
      rw [hk,he',he']
      exact (hP (.inl i) (.inl j) k).2.2.1
    · change ‖directional E (directional E ((B i).val) ((B j).val)) Z.val x‖ ≤ C
      rw [hk,he',he']
      exact (hP (.inl i) (.inl j) k).2.2.2
  obtain ⟨hc1,hc2⟩ := second_unit_bounds b B he Z h1 h2 V hv
  have hcard : (Fintype.card Idx : ℝ) = 2*n := by simp [two_mul]
  rw [hcard] at hc1 hc2
  unfold gaugeConstant
  exact ⟨hz'.trans (by linarith [norm_nonneg ((cov V Z).val x),norm_nonneg (second V V Z)]),
    hc1.trans (by linarith [norm_nonneg (second V V Z)]),
    hc2.trans (by linarith [norm_nonneg ((cov V Z).val x)])⟩

end MAKH.AB
