module
public import DiniEndpoint.ABDetLift

/-! The trace support inequality in a transported unitary basis. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F u v : M → ℝ} {x : M} {C P κ A : ℝ}
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {hw : IsPositiveForm J ωg} {K R G r : ℝ}
open Matrix MAKH.Frozen MAKH.CTW
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
namespace DiagonalGauge
variable (Q : DiagonalGauge n J ωg u F x)

theorem g_bound (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hRaw : ∀ X Y : Tx, ‖TwoPoint.raw J x X Y‖ ≤ R*‖X‖*‖Y‖)
    (hK : 1 ≤ K) (hH : ∀ X Y : Tx, |H u x X Y| ≤ G*K*‖X‖*‖Y‖)
    (hdu : ‖mvfderiv I₀ u x‖ ≤ 2*K) (i : Fin n) :
    Q.g i ≤ (1+G+R)*K := by
  let X := Q.col i
  let Y := J x X
  have hx : ‖X‖ = 1 := Q.col_norm hd hJ hw hg i
  have hy : ‖Y‖ = 1 := (J_norm hJ hw hg X).trans hx
  have h₁ := (abs_le.mp (hH X X)).2
  have h₂ := (abs_le.mp (hH Y Y)).2
  have h₃ := hRaw X X
  rw [hx,mul_one,mul_one] at h₁ h₃
  rw [hy,mul_one,mul_one] at h₂
  have h₄ : mvfderiv I₀ u x (TwoPoint.raw J x X X) ≤ 2*K*R :=
    (le_abs_self _).trans (((mvfderiv I₀ u x).le_opNorm _).trans
      (mul_le_mul hdu h₃ (norm_nonneg _) (by linarith)))
  have ho := Q.op_solution hJ hg hu i
  rw [Q.op_base hu] at ho
  linarith only [ho,h₁,h₂,h₄,hK]

def atRow (Q : DiagonalGauge n J ωg u F x) (e : Frame (I:=I₀) x) (v : M → ℝ) (z : Tx)
    (i : Fin n) : ℝ :=
  let y := riemannianExp I₀ M x z
  let X := e z (Q.col i)
  let Y := e z (J x (Q.col i))
  (H v y X X + H v y Y Y + mvfderiv I₀ v y (TwoPoint.raw J y X X))/2

def atTrace (Q : DiagonalGauge n J ωg u F x) (e : Frame (I:=I₀) x) (v : M → ℝ) (z : Tx) : ℝ :=
  ∑ i, (Q.g i)⁻¹ * Q.atRow e v z i

variable {D : M → ℝ}

omit [IsRiemannianManifold I₀ M] [CompactSpace M]
  [IsContMDiffRiemannianBundle I₀ ∞ E (fun x : M => TangentSpace I₀ x)] in
private theorem entries_unitary (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg) (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    {y : M} (T : Tx ≃ₗᵢ[ℝ] TangentSpace I₀ y) (hj : ∀ X, T (J x X) = J y (T X)) :
    entries (inFrame J y (chartAt E y y)) (atCenter ωg y) (fun i => T (Q.col i)) = 1 := by
  obtain ⟨b,hb,hb'⟩ := Q.adapted hd hJ hw hg
  ext i k
  apply Complex.ext
  · have hr := (CTW.center_compatible hg y (T (Q.col i)) (T (Q.col k))).trans
      (T.inner_map_map _ _)
    refine hr.trans ?_
    rw [← hb,← hb,orthonormal_iff_ite.mp b.orthonormal,Matrix.one_apply]
    by_cases h : i = k <;> simp [h]
  · change atCenter ωg y (T (Q.col i)) (T (Q.col k)) = _
    rw [chart_center hJ hg,← hw.2.2.1 y (T (Q.col i)) (T (Q.col k)), hg,← hj,
      T.inner_map_map,← hb,← hb,← hb',orthonormal_iff_ite.mp b.orthonormal,Matrix.one_apply]
    by_cases h : i = k <;> simp [h]


theorem atTrace_le (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hv : Auxiliary.LogVolume n hw v D)
    {e : OrbitCenter.Frame (I:=I₀) x} {z : Tx}
    (hj : ∀ X : Tx, e z (J x X) = J (riemannianExp I₀ M x z) (e z X)) :
    base (I:=I₀) D x z - F x ≤ Q.atTrace e v z - Q.L (base (I:=I₀) u x) := by
  let y := riemannianExp I₀ M x z
  let j := inFrame J y (chartAt E y y)
  let A := potentialForm v (inFrame J) (atCenter ωg) y
  let V : Fin n → E := fun i => e z (Q.col i)
  let N := entries j A V
  have hs := frame_square hJ y (mem_extChartAt_target y)
  have hnorm : entries j (atCenter ωg y) V = 1 := Q.entries_unitary hd hJ hw hg (e z) hj
  obtain ⟨hN,heq⟩ := change_equation hd j hs A (atCenter ωg y)
    (potentialForm_skew _ _ _ y (center_skew hw y))
    (potentialForm_type _ _ _ y hs (center_type hw y))
    (hv.2.1 y) (center_skew hw y) (center_type hw y) (center_positive hw y)
    V (by rw [hnorm]; simp) (Real.exp (D y))
  have hD := heq.mp (hv.2.2 y)
  rw [hnorm,det_one,mul_one] at hD
  have hrow (i : Fin n) : (N i i).re = 1 + Q.atRow e v z i := by
    have hm := Orbit.form_diagonal hJ hg (hv.1.of_le (by simp)) y (e z (Q.col i))
    rw [(e z).norm_map,Q.col_norm hd hJ hw hg,one_pow,← hj] at hm
    change A (V i) (j (V i)) = 1 + _
    unfold atRow A V j y
    linarith only [hm]
  let B := unitaryField J ωg u x Q.V (chartAt E x x)
  obtain ⟨hB,hF⟩ := Q.volume.self_of_nhds
  rw [(chartAt E x).left_inv (mem_chart_source E x)] at hF
  have hi : B⁻¹ = diagonal (fun i => (((Q.g i)⁻¹ : ℝ) : ℂ)) := by
    apply Matrix.inv_eq_left_inv
    unfold B
    rw [Q.diag,diagonal_mul_diagonal,← Matrix.diagonal_one]
    congr 1
    funext i
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ (Q.pos i).ne',Complex.ofReal_one]
  have h := matrix_log_det_support hN hB
  change Real.log N.det.re - Real.log B.det.re ≤ (B⁻¹ * (N - B)).trace.re at h
  have hdet : Real.log N.det.re = D y := by
    unfold N
    rw [hD,Complex.ofReal_re,Real.log_exp]
  have hb : Real.log B.det.re = F x := hF
  have hb' : B = diagonal (fun i => (Q.g i : ℂ)) := Q.diag
  rw [hdet,hb,hi,hb'] at h
  refine h.trans_eq ?_
  simp only [atTrace,L,Q.op_solution hJ hg hu,← Finset.sum_sub_distrib,Matrix.trace,Complex.re_sum,
    diag_apply,diagonal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Matrix.sub_apply,Complex.sub_re,diagonal_apply_eq,hrow]
  apply Finset.sum_congr rfl
  intros
  ring
