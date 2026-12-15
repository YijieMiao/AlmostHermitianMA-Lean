module
public import DiniEndpoint.ABDetExchange
public import DiniEndpoint.ABLLGauge

/-! A uniform row error for the differentiated operator. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology Manifold TauCeti.Manifold
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u : M → ℝ} {x : M} {C L : ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀
local notation "Idx" => Fin n ⊕ Fin n
local notation "Ext" => Idx ⊕ (Idx × Idx)

theorem Cov.errFirst_le (hC : 0 ≤ C) (hl : 0 ≤ L) (hR : GeoPath.CurvatureBound I₀ M C)
    (f : Scalar I₀ x)
    (hH : ∀ X Y, |H f.val x X Y| ≤ L * ‖X‖ * ‖Y‖)
    (hd : ∀ X, |mvfderiv I₀ f.val x X| ≤ L * ‖X‖)
    (V X Y : Cov.Field I₀ x) (hv : ‖V.val x‖ ≤ 1)
    (hx : ‖X.val x‖ ≤ 1) (hy : ‖Y.val x‖ ≤ 1)
    (h₁ : ‖(cov V X).val x‖ ≤ C) (h₂ : ‖(cov V Y).val x‖ ≤ C) :
    |errFirst f V X Y| ≤ 3*C*L := by
  have h₃ : ‖(curvature V X Y).val x‖ ≤ C := by
    refine (hR x _ _ _).trans ?_
    calc
      _ ≤ C*1*1*1 := by gcongr
      _ = _ := by ring
  unfold errFirst
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  refine (add_le_add (add_le_add (hH _ _) (hH _ _)) (hd _)).trans ?_
  calc
    _ ≤ L*C*1 + L*1*C + L*C := by gcongr
    _ = _ := by ring

theorem Cov.first_drift_le (hl : 0 ≤ L) (f : Scalar I₀ x)
    (hH : ∀ X Y, |H f.val x X Y| ≤ L * ‖X‖ * ‖Y‖)
    (hd : ∀ X, |mvfderiv I₀ f.val x X| ≤ L * ‖X‖)
    (V Z : Cov.Field I₀ x) (hv : ‖V.val x‖ ≤ 1)
    (hz : ‖Z.val x‖ ≤ C) (h₁ : ‖(cov V Z).val x‖ ≤ C) :
    |(diff V (diff Z f)).val x| ≤ 2*C*L := by
  rw [diff_diff]
  refine (abs_add_le _ _).trans ((add_le_add (hH _ _) (hd _)).trans ?_)
  calc
    _ ≤ L*1*C + L*C := by gcongr
    _ = _ := by ring

namespace DiagonalGauge
variable (P : DiagonalGauge n J ωg u F x)

def controls (P : DiagonalGauge n J ωg u F x) (C : ℝ) : Prop :=
  ∀ Z : Cov.Field I₀ x, (∃ k : Ext, Z.val = expanded J P.X k) →
    ∀ V : Cov.Field I₀ x, ‖V.val x‖ ≤ 1 →
    ‖Z.val x‖ ≤ C ∧ ‖(cov V Z).val x‖ ≤ C ∧ ‖second V V Z‖ ≤ C

theorem controls_of_bound (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {c : ℝ} (hc : 0 ≤ c) (hp : P.bound c) (h : gaugeConstant n c ≤ C) :
    P.controls C := by
  intro Z hz V hv
  obtain ⟨h₁,h₂,h₃⟩ := P.unit_bound hd hJ hw hg hc hp Z hz V hv
  exact ⟨h₁.trans h,h₂.trans h,h₃.trans h⟩

omit [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M ↦ TangentSpace I₀ x)] in
theorem col_norm (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (i : Fin n) : ‖P.col i‖ = 1 := by
  obtain ⟨b,hb,_⟩ := P.adapted hd hJ hw hg
  rw [← hb]
  exact b.orthonormal.1 _

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
theorem first_bound (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (N : Normal (I:=I₀) x)
    {b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ Tx}
    (hb : ∀ i, b (.inl i) = P.col i) (hb' : ∀ i, b (.inr i) = J x (b (.inl i)))
    (hC : 0 ≤ C) (hl : 0 ≤ L) (hR : GeoPath.CurvatureBound I₀ M C) (hp : P.controls C)
    (hH : ∀ X Y, |H u x X Y| ≤ L * ‖X‖ * ‖Y‖)
    (hdv : ∀ X, |mvfderiv I₀ u x X| ≤ L * ‖X‖)
    (V : Tx) (hv : ‖V‖ ≤ 1) (i k : Fin n) :
    let T := fderiv ℝ (moving u N.frame) 0
    ‖mixedRow b (thirdRow T (P.col i) (J x (P.col i)) V) k - deriv (P.curve V) 0 i k‖ ≤ 8*C*L := by
  intro T
  let f := Scalar.of_global hu x
  let W := normalField N V
  let X := P.fx
  let Y := P.fy hJ
  have hw' : ‖W.val x‖ ≤ 1 := by unfold W; rw [normal_center]; exact hv
  have hx (i : Fin n) : ‖(X i).val x‖ ≤ 1 := by
    change ‖P.X i x‖ ≤ 1
    rw [X_center,P.col_norm hd hJ hw hg]
  have hy (i : Fin n) : ‖(Y i).val x‖ ≤ 1 := by
    change ‖J x (P.X i x)‖ ≤ 1
    rw [J_norm hJ hw hg,X_center,P.col_norm hd hJ hw hg]
  have hx' (i : Fin n) : ‖(cov W (X i)).val x‖ ≤ C :=
    (hp _ ⟨.inl (.inl i),rfl⟩ W hw').2.1
  have hy' (i : Fin n) : ‖(cov W (Y i)).val x‖ ≤ C :=
    (hp _ ⟨.inl (.inr i),rfl⟩ W hw').2.1
  have h₁ := hp (polar hJ (X i) (X k)) ⟨.inr (.inl i,.inl k),rfl⟩ W hw'
  have h₂ := hp (polar hJ (X i) (Y k)) ⟨.inr (.inl i,.inr k),rfl⟩ W hw'
  have hd₁ := first_drift_le hl f hH hdv W _ hw' h₁.1 h₁.2.1
  have hd₂ := first_drift_le hl f hH hdv W _ hw' h₂.1 h₂.2.1
  have he := errFirst_le hC hl hR f hH hdv W
  have hm := P.mixed_errors hJ hg hu N hb hb' V i k
  dsimp only at hm
  rw [norm_sub_rev]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [show 8*C*L = 4*C*L+4*C*L by ring]
  apply add_le_add
  · rw [abs_le]
    constructor <;> linarith only [hm.1,abs_le.mp (he _ _ hw' (hx i) (hx k) (hx' i) (hx' k)),
      abs_le.mp (he _ _ hw' (hy i) (hy k) (hy' i) (hy' k)),abs_le.mp hd₁]
  · rw [abs_le]
    constructor <;> linarith only [hm.2,abs_le.mp (he _ _ hw' (hy i) (hx k) (hy' i) (hx' k)),
      abs_le.mp (he _ _ hw' (hx i) (hy k) (hx' i) (hy' k)),abs_le.mp hd₂]

end DiagonalGauge
end MAKH.AB
