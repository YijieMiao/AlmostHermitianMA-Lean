module

public import DiniEndpoint.ABLiftTransfer

/-! The weighted remainder and its linear part in the displacement. -/

@[expose] public section
noncomputable section
open Bundle Matrix Set Module Filter Topology
open scoped RealInnerProductSpace Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.AB.Lift
open Metric Manifold TauCeti.Manifold MAKH.Riemannian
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



open Profile Paired OrbitCenter
local notation "Ix" => Fin n ⊕ Fin n
local notation "W" => FrameSpace E

variable {e : AtlasFrame 𝓘(ℝ,E) M}

variable [CompactSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M]
  {r R C : ℝ}

variable {z X : TangentSpace 𝓘(ℝ,E) x} {v w : M → ℝ}
local notation "Tx" => TangentSpace I₀ x
open ContinuousLinearMap

def linearPart (R : ℝ) (e : AtlasFrame I₀ M) (P : DiagonalGauge n J ωg u F x)
    (z : Tx) :=
  ∑ i, (P.g i)⁻¹ * correction (transition e R x) (transported J e x)
    (fderiv ℝ (pull e x u) 0) ((e x).symm z) ((e x).symm (P.col i))
      ((e x).symm (J x (P.col i)))

omit [IsRiemannianManifold I₀ M] [CompactSpace M] in
theorem linearPart_scale (R : ℝ) (e : AtlasFrame I₀ M) (P : DiagonalGauge n J ωg u F x)
    (z : Tx) (t : ℝ) : linearPart R e P (t • z) = t * linearPart R e P z := by
  simp only [linearPart,map_smul,correction_linear,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

theorem Patch.trace_bound (h : Patch J R r C x e) (hC : 1 ≤ C)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (P : DiagonalGauge n J ωg u F x)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v)
    (hz : ‖z‖ < r) {A : ℝ} (hq : ‖fderiv ℝ (base (I:=I₀) u x) 0‖ ≤ A)
    (h₁ : ‖fderiv ℝ (base (I:=I₀) v x) z - fderiv ℝ (base (I:=I₀) u x) 0‖ ≤ A*‖z‖)
    (h₂ : ‖Jet.d2 (base (I:=I₀) v x) z‖ ≤ A) :
    |P.lift (tilt e R x z) (endpoint (I:=I₀) (x:=x) v (based e x)) z -
      P.atTrace (based e x) v z - linearPart R e P z| ≤
      (3*C+2*C ^ 2)*A*‖z‖^2*P.mass := by
  let a := (e x).symm z
  have ha : ‖a‖ = ‖z‖ := (e x).symm.norm_map _
  have ha' : e x a = z := (e x).apply_symm_apply _
  have hs := base_smooth hu x
  have ht := base_smooth hv x
  have hd₀ : ‖fderiv ℝ (pull e x u) 0‖ ≤ A := by
    unfold pull
    rw [(frame_bounds (e x) hs 0).1,map_zero]
    exact hq
  have hd₁ : ‖fderiv ℝ (pull e x v) a - fderiv ℝ (pull e x u) 0‖ ≤ A*‖a‖ := by
    unfold pull
    rw [frame_deriv (e x) ht,frame_deriv (e x) hs,map_zero,ha,ha',
      ← ContinuousLinearMap.sub_comp,ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    exact h₁
  have hd₂ : ‖Jet.d2 (pull e x v) a‖ ≤ A := by
    unfold pull
    rw [(frame_bounds (e x) ht a).2,ha']
    exact h₂
  obtain ⟨b,hb,hy⟩ := P.adapted hd hJ hw hg
  unfold DiagonalGauge.lift DiagonalGauge.L DiagonalGauge.atTrace linearPart DiagonalGauge.mass
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  have hX : ‖(e x).symm (P.col i)‖ = 1 := by rw [LinearIsometryEquiv.norm_map,← hb i,b.norm_eq_one]
  have hY : ‖(e x).symm (J x (P.col i))‖ = 1 := by
    rw [LinearIsometryEquiv.norm_map,← hb i,← hy i,b.norm_eq_one]
  have hh := row_cost (zero_lt_one.trans_le hC) h.change (pull_smooth e x hv)
    (ha.trans_lt hz) hX hY hd₀ hd₁ hd₂
  rw [(h.row_eq hv hz P i).1,(h.row_eq hv hz P i).2,ha] at hh
  rw [← mul_sub,← mul_sub,abs_mul,abs_of_pos (inv_pos.mpr (P.pos i)),mul_comm _ (P.g i)⁻¹]
  exact mul_le_mul_of_nonneg_left hh (inv_pos.mpr (P.pos i)).le

end MAKH.AB.Lift
