module

public import DiniEndpoint.ABRescale
public import DiniEndpoint.ABLocalCenter
public import MAKH.FrameChange

/-! A unitary basis for the *reference* Hermitian form, not the
auxiliary chart norm, diagonalizes all concentric deformations. -/

@[expose] public section
noncomputable section
open Matrix Set Module Bundle
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.ABSharp
open MAKH.Frozen MAKH.AH MAKH.Intrinsic MAKH.Chart
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {j : E →L[ℝ] E} {A B : E →L[ℝ] E →L[ℝ] ℝ}

structure DiagonalPlane (j : E →L[ℝ] E) (A : E →L[ℝ] E →L[ℝ] ℝ) (i₀ : Fin n)
    extends Plane j A where
  v : Fin n → E
  a : ℝ
  scale : 2 * γ = a^2
  orth : ∀ i k, A (v i) (j (v k)) = if i = k then 1 else 0
  skew : ∀ i k, A (v i) (v k) = 0
  coord : ∀ i, a * P (v i) = if i = i₀ then 1 else 0
  coordJ : ∀ i, P (j (v i)) = 0

theorem diagonalPlane_exists [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = 2*n) (hj : ∀ X, j (j X) = -X)
    (hs : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hp : ∀ X, X ≠ 0 → 0 < A X (j X)) (i₀ : Fin n) :
    Nonempty (DiagonalPlane j A i₀) := by
  obtain ⟨v,hv⟩ := normalized_columns hd j hj A hs ht hp
  have hreal (i k : Fin n) : A (v i) (j (v k)) = if i = k then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i k).re) hv
    simpa [entries,Matrix.one_apply,apply_ite] using h
  have him (i k : Fin n) : A (v i) (v k) = 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (M i k).im) hv
    simpa [entries,Matrix.one_apply,apply_ite] using h
  let a := ‖v i₀‖⁻¹
  let w := a • v i₀
  let P := a⁻¹ • ((A (v i₀)).comp j)
  have hv0 : 0 < ‖v i₀‖ := norm_pos_iff.mpr fun he => by
    have hh := hreal i₀ i₀
    simp [he] at hh
  have ha := inv_pos.mpr hv0
  have ha' : a ≠ 0 := ha.ne'
  have hw : ‖w‖ = 1 := by
    rw [show w = a • v i₀ from rfl,norm_smul,Real.norm_of_nonneg ha.le,inv_mul_cancel₀ hv0.ne']
  have hq : A w (j w) = 2 * (a^2 / 2) := by
    simp only [w,map_smul,_root_.smul_apply,smul_eq_mul,hreal,ite_true]
    ring
  have hr (X : E) : A w (j X) = 2 * (a^2 / 2) * P X := by
    simp only [w,P,map_smul,_root_.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul]
    field_simp
  refine ⟨⟨⟨w,a^2 / 2,P,hw,by positivity,hq,hr⟩,v,a,by dsimp; ring,hreal,him,?_,?_⟩⟩
  · intro i
    change a * P (v i) = _
    simp only [P,_root_.smul_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,hreal,
      mul_inv_cancel_left₀ ha',eq_comm]
  · intro i
    change P (j (v i)) = _
    simp [P,hj,him]

private theorem sym (hj : ∀ X, j (j X) = -X)
    (hs : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (X Y : E) : A Y (j X) = A X (j Y) := by
  have h := ht X (j Y)
  rw [hj,map_neg] at h
  linarith only [h, hs Y (j X)]

theorem Plane.polarization (d : Plane j A)
    (hj : ∀ X, j (j X) = -X)
    (hs : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (bs : ∀ X Y, B X Y = -B Y X) (bt : ∀ X Y, B (j X) (j Y) = B X Y)
    {L T : ℕ → ℝ} {k : ℕ} (hv : ∀ X, B X (j X) = 2*d.model L T k X) (X Y : E) :
    B X (j Y) = T k * A X (j Y) + (L k - T k) *
      ((2*d.γ) * (d.P X*d.P Y + d.P (j X) * d.P (j Y))) := by
  have h := hv (X+Y)
  simp only [Plane.model, Plane.proj,map_add,_root_.add_apply,sym hj hs ht X Y,
    sym hj bs bt X Y] at h
  have hx := hv X
  have hy := hv Y
  unfold Plane.model Plane.proj at hx hy
  linarith only [h,hx,hy]

theorem DiagonalPlane.entries_model {i₀ : Fin n} (d : DiagonalPlane j A i₀)
    (hj : ∀ X, j (j X) = -X)
    (hs : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (bs : ∀ X Y, B X Y = -B Y X) (bt : ∀ X Y, B (j X) (j Y) = B X Y)
    {Ω : ℝ → ℝ} {R ε : ℝ} {k : ℕ}
    (hv : ∀ X, B X (j X) = 2*d.model (stretch n Ω R ε) (shrink n Ω R ε) k X) :
    entries j B d.v = stretched i₀ (mass Ω R ε k) (fun _ => 1) := by
  have hp := d.toPlane.polarization hj hs ht bs bt hv
  apply Matrix.ext
  intro i l
  have hr := hp (d.v i) (d.v l)
  rw [d.orth,d.coordJ,zero_mul,add_zero,d.scale,
    show d.a^2*(d.P (d.v i)*d.P (d.v l)) = (d.a*d.P (d.v i))*(d.a*d.P (d.v l)) by ring,
    d.coord,d.coord] at hr
  have hi := hp (d.v i) (j (d.v l))
  rw [hj,map_neg,map_neg,d.skew,d.coordJ,d.coordJ] at hi
  have hi0 : B (d.v i) (d.v l) = 0 := by simpa using hi
  simp only [entries,Matrix.of_apply,hr,hi0,stretched,diagonalForm]
  by_cases h : i = l
  · subst l
    apply Complex.ext <;> by_cases h' : i = i₀ <;>
      simp [dilation,h',shrink,stretch]
  · have h0 : (if i = i₀ then (1:ℝ) else 0) * (if l = i₀ then 1 else 0) = 0 := by
      by_cases h' : i = i₀
      · have h'' := show l ≠ i₀ from fun he => h (h'.trans he.symm)
        simp [h'']
      · simp [h']
    apply Complex.ext <;> simp [h,h0]

open scoped RealInnerProductSpace
theorem entries_positive [FiniteDimensional ℝ E] {v : Fin n → E}
    (hd : finrank ℝ E = 2*n) (hj : ∀ X, j (j X) = -X)
    (hs : ∀ X Y, A X Y = -A Y X) (ht : ∀ X Y, A (j X) (j Y) = A X Y)
    (hp : (entries j A v).PosDef) : ∀ X, X ≠ 0 → 0 < A X (j X) := by
  let L : E →L[ℝ] E →L[ℝ] ℝ := (innerSL ℝ).comp j
  let G := L - L.flip
  have hg (X Y : E) : G X Y = ⟪j X,Y⟫ - ⟪j Y,X⟫ := rfl
  have hgs (X Y : E) : G X Y = -G Y X := by simp only [hg]; ring
  have hgt (X Y : E) : G (j X) (j Y) = G X Y := by
    simp only [hg,hj,inner_neg_left]
    rw [real_inner_comm X,real_inner_comm Y]
    ring
  have hgp (X : E) (hX : X ≠ 0) : 0 < G X (j X) := by
    rw [hg,hj,inner_neg_left,sub_neg_eq_add]
    exact add_pos_of_nonneg_of_pos real_inner_self_nonneg (real_inner_self_pos.mpr hX)
  obtain ⟨T,hT⟩ := exists_metric_frame j hj G hgs hgt hgp
  have ho := frameJ_orthogonal j hj G hgs T hT
  obtain ⟨b,hb⟩ := exists_adapted _ (frameJ_sq j hj T) ho hd
  obtain ⟨R,hR⟩ := change_entries j hj T b hb v
  rw [hR A ht] at hp
  have hr : IsUnit R := isUnit_of_mul_isUnit_right hp.isUnit
  have hm := (Matrix.IsUnit.posDef_star_left_conjugate_iff hr).mp hp
  have h := (formMatrix_posDef_iff _ (frameJ_sq j hj T) _ (pull_skew A hs T)
    (pull_type j A ht T) b hb).mp hm
  intro X hX
  have hn : T.symm X ≠ 0 := by simpa using hX
  simpa only [pullForm_apply, frameJ_apply, T.apply_symm_apply] using h (T.symm X) hn


section Chart
variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {R ε : ℝ} {Ω : ℝ → ℝ} {u F : M → ℝ} {b : ℝ}

abbrev chartDiagonal (J : EndField E M) (ωg : TwoField E M) (u : M → ℝ)
    (o : M) (i₀ : Fin n) :=
  DiagonalPlane (inFrame J o (chartAt E o o)) (potentialForm u (inFrame J) (atCenter ωg) o) i₀

theorem chartDiagonal_exists (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hs : solution n hw hχ u F b) (o : M) (i₀ : Fin n) :
    Nonempty (chartDiagonal J ωg u o i₀) := by
  have hj := frame_square hJ o (mem_extChartAt_target o)
  exact diagonalPlane_exists hd hj (potentialForm_skew u _ _ o (center_skew hw o))
    (potentialForm_type u _ _ o hj (center_type hw o)) (hs.2.2.1 o) i₀

theorem center_matrix (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hR : 0 < R) (hf : Fits E o R) (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u)
    {i₀ : Fin n} (d : chartDiagonal J ωg u o i₀) (Ω : ℝ → ℝ) (ε : ℝ) (k : ℕ) :
    let U := normalized u o R (d.model (stretch n Ω R ε) (shrink n Ω R ε)) k
    entries (inFrame J o (chartAt E o o))
      (potentialForm U (inFrame J) (atCenter ωg) o) d.v =
      stretched i₀ (mass Ω R ε k) (fun _ => 1) := by
  intro U
  have hj := frame_square hJ o (mem_extChartAt_target o)
  exact d.entries_model hj (potentialForm_skew u _ _ o (center_skew hw o))
    (potentialForm_type u _ _ o hj (center_type hw o))
    (potentialForm_skew U _ _ o (center_skew hw o))
    (potentialForm_type U _ _ o hj (center_type hw o))
    (center_identity hJ hw hR hf hu d.toPlane n Ω ε k)

end Chart
end MAKH.ABSharp
