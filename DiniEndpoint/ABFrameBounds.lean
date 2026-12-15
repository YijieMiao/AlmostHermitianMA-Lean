module
public import DiniEndpoint.ABPolar
public import MAKH.OrbitCenterCovLocal

/-! Smoothness and uniform estimates for constant rotations of local frames. -/
@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Filter Topology Set Metric CovariantDerivative
open scoped ContDiff Manifold
namespace MAKH.AB
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
local notation "I₀" => 𝓘(ℝ,E)
abbrev FrameField (E M : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MetricSpace M] [ChartedSpace E M] := ∀ p : M, TangentSpace 𝓘(ℝ,E) p
local notation "Fld" => FrameField E M
variable {U K : Set M} {ι κ : Type*} [Fintype ι] [Fintype κ]

def SmoothOnField (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] (U : Set M)
    (X : ∀ p : M, TangentSpace 𝓘(ℝ,E) p) : Prop :=
  ContMDiffOn 𝓘(ℝ,E) (𝓘(ℝ,E)).tangent ∞
    (fun p => (⟨p,X p⟩ : TangentBundle 𝓘(ℝ,E) M)) U

def directional (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ,E) ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    (X Y : ∀ p : M, TangentSpace 𝓘(ℝ,E) p) (p : M) :=
  leviCivitaConnection 𝓘(ℝ,E) M Y p (X p)

def Rotated (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type*} [MetricSpace M] [ChartedSpace E M] (U : Set M)
    (X : ι → ∀ p : M, TangentSpace 𝓘(ℝ,E) p) (Y : ∀ p : M, TangentSpace 𝓘(ℝ,E) p) : Prop :=
  ∃ a : ι → ℝ, (∀ i, |a i| ≤ 1) ∧ ∀ p ∈ U, Y p = ∑ i, a i • X i p


theorem SmoothOnField.direction {X Y : Fld}
    (hx : SmoothOnField E U X) (hy : SmoothOnField E U Y) (ho : IsOpen U) :
    SmoothOnField E U (directional E X Y) := by
  have : IsManifold I₀ (∞ + 1) M := by simpa using (inferInstance : IsManifold I₀ ∞ M)
  unfold SmoothOnField at *
  have hcov := contMDiffOn_leviCivitaConnection (I:=I₀) (n:=∞) (m:=∞) (k:=∞)
    ho (by simp) (by simp) (by simpa using hy)
  exact hcov.clm_bundle_apply hx

omit [Fintype ι] in
theorem rotated_sum {X : ι → Fld} (ho : IsOpen U) (h : ∀ i, SmoothOnField E U (X i))
    (a : ι → ℝ) (s : Finset ι) :
    SmoothOnField E U (∑ i ∈ s, a i • X i) ∧ ∀ p ∈ U,
    leviCivitaConnection I₀ M (∑ i ∈ s, a i • X i) p =
      ∑ i ∈ s, a i • leviCivitaConnection I₀ M (X i) p := by
  classical
  let D := leviCivitaConnection I₀ M
  have hd := D.isCovariantDerivativeOnUniv
  unfold SmoothOnField at *
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨(contMDiff_zeroSection ℝ (TangentSpace I₀) (F:=E) (IB:=I₀)).contMDiffOn,
      fun p _ => by rw [Finset.sum_empty]; exact hd.zero (mem_univ p)⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hs : SmoothOnField E U (a i • X i) := by
      have ha : ContMDiffOn I₀ 𝓘(ℝ) ∞ (fun _ : M => a i) U := contMDiffOn_const
      exact ha.smul_totalSpace (h i)
    unfold SmoothOnField at hs
    refine ⟨ContMDiffOn.add_sectionAlong (b:=id)
      (s:=a i • X i) (t:=∑ j ∈ s, a j • X j) hs ih.1,?_⟩
    intro p hp
    have hh := hd.add ((hs.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
      ((ih.1.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)) (mem_univ p)
    have hh' := hd.smul_const (a i)
      (((h i).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)) (mem_univ p)
    rw [Finset.sum_insert hi,← ih.2 p hp]
    exact hh.trans (congrArg (· + _) hh')

theorem Rotated.smooth {X : ι → Fld} {Y : Fld} (h : Rotated E U X Y)
    (ho : IsOpen U) (hs : ∀ i, SmoothOnField E U (X i)) : SmoothOnField E U Y := by
  obtain ⟨a,_,ha⟩ := h
  refine (rotated_sum ho hs a Finset.univ).1.congr ?_
  intro p hp
  simp only [ha p hp,Finset.sum_apply,Pi.smul_apply]

theorem Rotated.deriv {X : ι → Fld} {Y : κ → Fld} {A B : Fld}
    (hx : Rotated E U X A) (hy : Rotated E U Y B)
    (ho : IsOpen U) (hs : ∀ i, SmoothOnField E U (Y i)) :
    Rotated E U (fun k : ι × κ => directional E (X k.1) (Y k.2)) (directional E A B) := by
  have hB := hy.smooth ho hs
  obtain ⟨a,ha,hx'⟩ := hx
  obtain ⟨b,hb,hy'⟩ := hy
  refine ⟨fun k => a k.1 * b k.2, fun k => ?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (hb _)
  intro p hp
  obtain ⟨hm,he⟩ := rotated_sum ho hs b Finset.univ
  unfold SmoothOnField at hB hm
  have eq := (leviCivitaConnection I₀ M).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    ((hB.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp))
    ((hm.contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)) univ_mem
    (by filter_upwards [ho.mem_nhds hp] with q hq
        simp only [hy' q hq,Finset.sum_apply,Pi.smul_apply])
  rw [directional,hx' p hp,eq,he p hp,map_sum,Fintype.sum_prod_type]
  simp only [map_smul,_root_.sum_apply,_root_.smul_apply,
    Finset.smul_sum,mul_smul,directional]


omit [FiniteDimensional ℝ E] in
theorem compact_rotations {X : ι → Fld}
    (hk : IsCompact K) (hku : K ⊆ U) (hs : ∀ i, SmoothOnField E U (X i)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : Fld, Rotated E U X Y → ∀ p ∈ K, ‖Y p‖ ≤ C := by
  let W (p : M) := ∑ i, ‖X i p‖
  have hc : ContinuousOn W U := by
    apply continuousOn_finsetSum
    intro i _
    have hh : ContMDiffOn I₀ (I₀).tangent ∞
        (fun p => (⟨p,X i p⟩ : TangentBundle I₀ M)) U := hs i
    have hv := ContMDiffOn.inner_bundle (IB:=I₀) (F:=E) (E:=fun y : M => TangentSpace I₀ y)
      (b:=id) hh hh
    simpa only [real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)] using hv.continuousOn.sqrt
  obtain ⟨C,hC⟩ := hk.bddAbove_image (hc.mono hku)
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  rintro Y ⟨a,ha,hy⟩ p hp
  rw [hy p (hku hp)]
  refine (norm_sum_le _ _).trans (le_trans ?_
    (show W p ≤ max 0 C from (hC (mem_image_of_mem _ hp)).trans (le_max_right _ _)))
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (ha i)

/-- A common constant for all constant unitary rotations of a finite
family, including the two terms in its covariant second derivative. -/
theorem compact_derivatives {X : ι → Fld} (ho : IsOpen U)
    (hk : IsCompact K) (hku : K ⊆ U) (hs : ∀ i, SmoothOnField E U (X i)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ A B D : Fld, Rotated E U X A → Rotated E U X B → Rotated E U X D →
      ∀ p ∈ K, ‖A p‖ ≤ C ∧ ‖directional E A B p‖ ≤ C ∧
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
  intro A B D hA hB hD p hp
  have hAB := hA.deriv hB ho hs
  have hBD := hB.deriv hD ho hs
  exact ⟨(h₀ _ hA p hp).trans (by linarith),(h₁ _ hAB p hp).trans (by linarith),
    (h₂ _ (hA.deriv hBD ho hY) p hp).trans (by linarith),
    (h₃ _ (hAB.deriv hD ho hs) p hp).trans (by linarith)⟩

open AH Intrinsic

theorem Rotated.polar {X : ι → Fld} {Y : κ → Fld} {A B : Fld}
    (hx : Rotated E U X A) (hy : Rotated E U Y B) (J : EndField E M) :
    Rotated E U (fun k : ι × κ => fun p => polarDrift J p (X k.1 p) (Y k.2 p))
      (fun p => polarDrift J p (A p) (B p)) := by
  obtain ⟨a,ha,hx'⟩ := hx
  obtain ⟨b,hb,hy'⟩ := hy
  refine ⟨fun k => a k.1 * b k.2,fun k => ?_,?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (hb _)
  intro p hp
  dsimp only
  rw [hx' p hp,hy' p hp,Fintype.sum_prod_type,map_sum]
  simp only [map_smul,_root_.sum_apply,_root_.smul_apply,Finset.smul_sum,mul_smul,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _))

end MAKH.AB
