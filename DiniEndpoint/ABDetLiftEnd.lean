module
public import DiniEndpoint.ABGraphCommute
public import DiniEndpoint.ABDetChain

/-! Cancellation of the fibre-linear error in the lifted equation. -/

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

namespace DiagonalGauge
variable (Q : DiagonalGauge n J ωg v F x)

private theorem linear_error {f g : ℝ → ℝ} {a b d B : ℝ}
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0)
    (h : ∀ᶠ t : ℝ in 𝓝 0, |f t - g t - t*d| ≤ B*t^2) :
    a = b + d := by
  let l := fun t : ℝ => f t - g t - t*d + B*t^2
  have hl : IsLocalMin l 0 := by
    have hz := h.self_of_nhds
    simp only [zero_mul,sub_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,
      abs_nonpos_iff] at hz
    filter_upwards [h] with t ht
    unfold l
    rw [hz,zero_mul,sub_zero,zero_pow (by norm_num),mul_zero,add_zero]
    linarith only [(abs_le.mp ht).1]
  have hd := (((hf.sub hg).sub ((hasDerivAt_id' (0:ℝ)).mul_const d)).add
    (((hasDerivAt_id' (0:ℝ)).pow 2).const_mul B))
  have h₀ := hl.hasDerivAt_eq_zero hd
  norm_num at h₀
  linarith only [h₀]

private theorem L_difference {f g : Tx → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) :
    Q.L (fun a => f a - g a) = Q.L f - Q.L g := by
  simpa only [neg_one_mul,sub_eq_add_neg] using
    (Q.L_add hf (contDiffAt_const.mul hg) (g:=fun a => (-1:ℝ)*g a)).trans
      (congrArg (Q.L f + ·) (Q.L_const_mul hg (-1)))

variable [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {e : OrbitCenter.Frame (I:=𝓘(ℝ,E)) x} {r d B : ℝ} {w G : M → ℝ}

theorem lift_end {z : Tx} {T : Tx →L[ℝ] Tx}
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hv : Auxiliary.LogVolume n hw v F) (hF : ContMDiff I₀ 𝓘(ℝ) ∞ F)
    (hw' : Auxiliary.LogVolume n hw w G)
    (hr : 0 < r) (he : SmoothFrame r e)
    (hj : ∀ a : Tx, ‖a‖ < r → ∀ X : Tx, e a (J x X) = J (riemannianExp I₀ M x a) (e a X))
    (hz : ‖z‖ < r)
    (h₁ : |Q.lift T (endpoint (I:=I₀) (x:=x) w e) z - Q.atTrace e w z - d| ≤ A)
    (h₂ : ∀ᶠ t : ℝ in 𝓝 0,
      |Q.lift (t • T) (endpoint (I:=I₀) (x:=x) v e) (t • z) - Q.atTrace e v (t • z) - t*d| ≤ B*t^2) :
    G (riemannianExp I₀ M x z) - F x - mvfderiv I₀ F x z - A ≤
      Q.lift T (fun h => endpoint (I:=I₀) (x:=x) w e h - base (I:=I₀) v x h.1 -
        covector (I:=I₀) (x:=x) v e h.1 h.2) z := by
  have hs : ContDiffAt ℝ ∞ (Q.atTrace e v) 0 :=
    ContDiffAt.sum (fun i _ => contDiffAt_const.mul (Q.atRow_smooth hJ hv.1 hr he i))
  have ht : HasDerivAt (fun t : ℝ => Q.atTrace e v (t • z)) (mvfderiv I₀ F x z) 0 := by
    rw [← Q.d_atTrace hd hJ hw hg hv hF hr he hj]
    simpa only [one_smul,Function.comp_def] using
      ((hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq 0
        ((hasDerivAt_id' (0:ℝ)).smul_const z) (by simp))
  have hlin := linear_error (Q.lift_time hv.1 hr he T z) ht h₂
  have hw₀ : ContDiffAt ℝ 2 (fun a => endpoint (I:=I₀) (x:=x) w e (a,z+T a)) 0 := by
    apply ContDiffAt.comp _ (g:=endpoint (I:=I₀) (x:=x) w e)
      (f:=fun a => (a,z+T a))
    · exact (endpoint_smooth he hw'.1 0 (by simpa using hr) _).of_le (by simp)
    · fun_prop
  have hv₀ : ContDiffAt ℝ 2 (base (I:=I₀) v x) 0 := (base_smooth hv.1 x).contDiffAt.of_le (by simp)
  have hd₀ : ContDiffAt ℝ 2 (fun a => covector (I:=I₀) (x:=x) v e a (z+T a)) 0 :=
    ((covector_smooth hv.1 hr he).of_le (by simp)).clm_apply (contDiffAt_const.add T.contDiff.contDiffAt)
  have htrace := Q.atTrace_le hd hJ hw hg hv.1 hw' (hj z hz)
  unfold lift at h₁ ⊢
  rw [Q.L_difference (hw₀.sub hv₀) hd₀,Q.L_difference hw₀ hv₀,hlin]
  change base (I:=I₀) G x z - F x - mvfderiv I₀ F x z - A ≤ _
  linarith only [htrace,(abs_le.mp h₁).1]

end DiagonalGauge
end MAKH.AB
