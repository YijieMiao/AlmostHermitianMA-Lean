module

public import DiniEndpoint.ABGaugeRotate
public import DiniEndpoint.ABFrameBounds

/-! Local derivatives of a unitary gauge on compact subsets. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB
open Manifold TauCeti.Manifold MAKH.Riemannian
open MAKH.Frozen MAKH.ABSharp MAKH.Strong MAKH.Chart MAKH.Intrinsic MAKH.CTW MAKH.AH

set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M} {hw : IsPositiveForm J ωg}
  {F u : M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

local notation "Fld" => FrameField E M
variable {x : M} {U : Set M}

omit [IsManifold I₀ ∞ M] [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem rotated_at {ι : Type*} [Fintype ι] {X : ι → Fld}
    {U T K : Set M} {C : ℝ} {A : Fld}
    (h : ∀ Y : Fld, Rotated E U X Y → ∀ p ∈ K, ‖Y p‖ ≤ C)
    (ha : Rotated E T X A) {p : M} (hp : p ∈ K ∩ T) : ‖A p‖ ≤ C := by
  obtain ⟨a,he,ha'⟩ := ha
  rw [ha' p hp.2]
  exact h (fun z => ∑ i, a i • X i z) ⟨a,he,fun _ _ => rfl⟩ p hp.1

/-- A common constant for all constant unitary rotations of a finite
family, including the two terms in its covariant second derivative. -/
theorem rotations_on_subsets {ι : Type*} [Fintype ι] {K : Set M} {X : ι → Fld} (ho : IsOpen U)
    (hk : IsCompact K) (hku : K ⊆ U) (hs : ∀ i, SmoothOnField E U (X i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T ⊆ U, IsOpen T → ∀ A B D : Fld, Rotated E T X A → Rotated E T X B → Rotated E T X D →
      ∀ p ∈ K ∩ T, ‖A p‖ ≤ C ∧ ‖directional E A B p‖ ≤ C ∧
      ‖directional E A (directional E B D) p‖ ≤ C ∧
      ‖directional E (directional E A B) D p‖ ≤ C := by
  let Y (a : ι × ι) := directional E (X a.1) (X a.2)
  have hY (a) : SmoothOnField E U (Y a) := (hs _).direction (hs _) ho
  obtain ⟨a,ha,h₀⟩ := compact_rotations hk hku hs
  obtain ⟨b,hb,h₁⟩ := compact_rotations hk hku hY
  obtain ⟨c,hc,h₂⟩ := compact_rotations hk hku (X:=fun k : ι × (ι × ι) =>
    directional E (X k.1) (Y k.2)) (fun _ => (hs _).direction (hY _) ho)
  obtain ⟨d,hd,h₃⟩ := compact_rotations hk hku (X:=fun k : (ι × ι) × ι =>
    directional E (Y k.1) (X k.2)) (fun _ => (hY _).direction (hs _) ho)
  refine ⟨1+a+b+c+d,by linarith,?_⟩
  intro T hT ho A B D hA hB hD p hp
  have hs (i) : SmoothOnField E T (X i) := ContMDiffOn.mono (hs i) hT
  have hY (i) : SmoothOnField E T (Y i) := ContMDiffOn.mono (hY i) hT
  have hAB := hA.deriv hB ho hs
  have hBD := hB.deriv hD ho hs
  exact ⟨(rotated_at h₀ hA hp).trans (by linarith),(rotated_at h₁ hAB hp).trans (by linarith),
    (rotated_at h₂ (hA.deriv hBD ho hY) hp).trans (by linarith),
    (rotated_at h₃ (hAB.deriv hD ho hs) hp).trans (by linarith)⟩

local notation "Idx" => Fin n ⊕ Fin n
local notation "Ext" => Idx ⊕ (Idx × Idx)

def directions (J : EndField E M) (X : Fin n → Fld) : Idx → Fld :=
  Sum.elim X (fun i p => J p (X i p))

def expanded (J : EndField E M) (X : Fin n → Fld) : Ext → Fld :=
  let Z := directions J X
  Sum.elim Z (fun k p => polarDrift J p (Z k.1 p) (Z k.2 p))

def DiagonalGauge.bound (Q : DiagonalGauge n J ωg u F x) (C : ℝ) : Prop :=
  let Z := expanded J Q.X
  ∀ i j k, ‖Z i x‖ ≤ C ∧ ‖directional E (Z i) (Z j) x‖ ≤ C ∧
    ‖directional E (Z i) (directional E (Z j) (Z k)) x‖ ≤ C ∧
    ‖directional E (directional E (Z i) (Z j)) (Z k) x‖ ≤ C

theorem expanded_smooth (hJ : IsComplexField J) (ho : IsOpen U) (X : Fin n → Fld)
    (hs : ∀ i, SmoothOnField E U (X i)) :
    ∀ i, SmoothOnField E U (expanded J X i) := by
  have he (i) : SmoothOnField E U (directions J X i) := by
    cases i with
    | inl i => exact hs i
    | inr i =>
      intro p hp
      have hx := hs i
      unfold SmoothOnField at hx
      exact (complex_section hJ (hx.contMDiffAt (ho.mem_nhds hp))).contMDiffWithinAt
  intro i
  cases i with
  | inl i => exact he i
  | inr i =>
    intro p hp
    have hx := he i.1
    have hy := he i.2
    unfold SmoothOnField at hx hy
    exact (polar_smooth hJ (hx.contMDiffAt (ho.mem_nhds hp))
      (hy.contMDiffAt (ho.mem_nhds hp))).contMDiffWithinAt

theorem expanded_rotate (hJ : IsComplexField J) (Z X : Fin n → Fld) (C : unitary Mat)
    (h : ∀ p ∈ U, ∀ i, Z i p =
        ∑ k, (((C : Mat) k i).re • X k p + ((C : Mat) k i).im • J p (X k p))) :
    ∀ i, Rotated E U (expanded J X) (expanded J Z i) := by
  have hn (i j : Fin n) := entry_norm_bound_of_unitary C.property i j
  have hr (i j : Fin n) : |((C : Mat) i j).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (hn i j)
  have hi (i j : Fin n) : |((C : Mat) i j).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (hn i j)
  have he (i) : Rotated E U (directions J X) (directions J Z i) := by
    cases i with
    | inl i =>
      refine ⟨Sum.elim (fun k => ((C : Mat) k i).re) (fun k => ((C : Mat) k i).im),?_,?_⟩
      · rintro (k|k)
        · exact hr k i
        · exact hi k i
      intro p hp
      rw [Fintype.sum_sum_type]
      simpa [directions,Finset.sum_add_distrib] using h p hp i
    | inr i =>
      refine ⟨Sum.elim (fun k => -((C : Mat) k i).im) (fun k => ((C : Mat) k i).re),?_,?_⟩
      · rintro (k|k)
        · simpa using hi k i
        · exact hr k i
      intro p hp
      rw [Fintype.sum_sum_type]
      simp only [directions,Sum.elim_inr,Sum.elim_inl,h p hp i,map_sum,map_add,map_smul,
        hJ.2,Finset.sum_add_distrib,smul_neg,neg_smul,Finset.sum_neg_distrib]
      rw [add_comm]
  rintro (i|i)
  · obtain ⟨a,ha,he'⟩ := he i
    refine ⟨Sum.elim a 0,?_,?_⟩
    · rintro (k|k)
      · exact ha k
      · simp
    intro p hp
    simpa [expanded,Fintype.sum_sum_type] using he' p hp
  · obtain ⟨a,ha,he'⟩ := (he i.1).polar (he i.2) J
    refine ⟨Sum.elim 0 a,?_,?_⟩
    · rintro (k|k)
      · simp
      · exact ha k
    intro p hp
    simpa [expanded,Fintype.sum_sum_type] using he' p hp

end MAKH.AB
