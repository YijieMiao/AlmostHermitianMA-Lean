module

public import DiniEndpoint.ABLLTop

/-!
# Lower supports of the largest geometric Hessian eigenvalue

The entries are computed using the second derivative of the potential
in the tangent fibre. Polarization identifies every entry with the
Levi-Civita Hessian. No spectral or support assumption on the solution is made.
-/

@[expose] public section
noncomputable section
open Bundle Manifold TauCeti.Manifold Set Metric Filter Topology
open scoped ContDiff Manifold
namespace MAKH.AB
open MAKH.OrbitCenter MAKH.Profile

set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 140000
variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompactSpace M]
  {u v w q : M → ℝ} {x : M}
  {p : ℕ} {K t μ β ρ L U d m δ : ℝ} {c : M → ℝ}
  {F : Frame (I:=I) x} {V z : TangentSpace I x}

namespace Largest

def moving (v : M → ℝ) (F : Frame (I:=I) x) (a : TangentSpace I x) :=
  Jet.d2 (tangentPotential I v (fun _ => 1) (riemannianExp I M x a) ∘ F a) 0

theorem moving_smooth (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hδ : 0 < δ) (hf : SmoothFrame δ F) :
    ContDiffAt ℝ ∞ (moving v F) 0 := by
  let f (a : TangentSpace I x) :=
    tangentPotential I v (fun _ => 1) (riemannianExp I M x a) ∘ F a
  have h : ContDiffAt ℝ ∞ (Function.uncurry f) (0,0) := by
    have hy := endpoint_smooth hf hv 0 (by simpa using hδ) 0
    exact (hy.sub ((base_smooth hv x).contDiffAt.comp (0,0) contDiffAt_fst)).div_const 1
  have hh := smooth_partial_derivative (f:=fun a => fderiv ℝ (f a))
    (smooth_partial_derivative (f:=f) h)
  exact hh.comp (f:=fun a : TangentSpace I x => (a,(0:TangentSpace I x)))
    (0:TangentSpace I x) (contDiffAt_id.prodMk contDiffAt_const)

theorem moving_symm (hv : ContMDiff I 𝓘(ℝ) ∞ v) (F : Frame (I:=I) x)
    (a Y Z : TangentSpace I x) : moving v F a Y Z = moving v F a Z Y := by
  have h1 : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => (1:ℝ)) := contMDiff_const
  have hh := (tangent_smooth hv h1 (fun _ => one_pos) (riemannianExp I M x a)).comp
    (F a).toContinuousLinearEquiv.contDiff
  exact (hh.contDiffAt (x:=0)).isSymmSndFDerivAt (by simp) Y Z

theorem moving_diagonal (hv : ContMDiff I 𝓘(ℝ) ∞ v) (F : Frame (I:=I) x)
    (a Y : TangentSpace I x) : moving v F a Y Y = ray v F Y a := by
  have h1 : ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => (1:ℝ)) := contMDiff_const
  have hs := tangent_smooth hv h1 (fun _ => one_pos)
  rw [moving,frame_hess _ (hs _),map_zero,(normal_jet hv h1 (fun _ => one_pos) _ _).2,div_one]
  rfl

theorem moving_eq (hv : ContMDiff I 𝓘(ℝ) ∞ v) (F : Frame (I:=I) x)
    (a Y Z : TangentSpace I x) :
    moving v F a Y Z = hessian I v (riemannianExp I M x a) (F a Y) (F a Z) := by
  have h := moving_diagonal hv F a (Y+Z)
  simp only [map_add,add_apply,moving_diagonal hv,ray,hessian_add_left,hessian_add_right,
    moving_symm hv F a Z Y,hessian_symm _ ((hv.of_le (by simp)) _) (F a Z) (F a Y)] at h
  linarith only [h]

theorem moving_center (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hf : Centered F)
    (Y Z : TangentSpace I x) : moving v F 0 Y Z = hessian I v x Y Z := by
  have he (X : TangentSpace I x) : moving v F 0 X X = hessian I v x X X :=
    (moving_diagonal hv F 0 X).trans
      (congrArg (fun r : TangentBundle I M => hessian I v r.1 r.2 r.2) (hf X))
  have h := he (Y+Z)
  simp only [map_add,add_apply,he,hessian_add_left,hessian_add_right,
    moving_symm hv F 0 Z Y,hessian_symm _ ((hv.of_le (by simp)) _) Z Y] at h
  linarith only [h]

/-- A logarithmic entry and the exact shifted spectral gain, in the
chosen frame. The diagonal term is the second derivative of the genuine
Riemannian Hessian along the geodesic. -/
theorem log_formula (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hδ : 0 < δ) (hf : SmoothFrame δ F)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Spectrum (moving v F 0) ι)
    (hp : 0 < s.l s.k) (X : TangentSpace I x) :
    let V := s.e s.k
    let T := fderiv ℝ (moving v F) 0
    let f := fun t : ℝ => Real.log (s.support (moving v F) (t • X))
    let h := fun t : ℝ => ray v F V (t • X)
    deriv f 0 = T X V V / s.l s.k ∧
    deriv (deriv f) 0 = (deriv (deriv h) 0 + 2 * s.gain T X) / s.l s.k -
      (T X V V)^2 / (s.l s.k)^2 := by
  have h := s.support_log_jets (moving_smooth hv hδ hf) (moving_symm hv F) hp X
  simpa only [moving_diagonal hv] using h

theorem weighted_support (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hq : ContMDiff I 𝓘(ℝ) ∞ q)
    (hK : 0 < K) (hδ : 0 < δ) (hf : SmoothFrame δ F)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Spectrum (moving v F 0) ι)
    (hp : 0 < s.l s.k) (p : ℕ) :
    supports p K v q (s.e s.k)
      (fun a => weight p (s.support (moving v F) a / K) (base (I:=I) q x a)) := by
  have hr := (s.support_smooth (moving_smooth hv hδ hf)).div_const K
  have hpos : 0 < s.support (moving v F) 0 / K := by rw [s.support_zero]; exact div_pos hp hK
  refine ⟨?_,?_,Eventually.of_forall fun a => ?_⟩
  · have hc := ((contDiffAt_const (x:=(0:TangentSpace I x)) (c:=(p:ℝ))).mul
      (base_smooth hq x).contDiffAt).exp
    refine ((hc.mul (hr.pow p)).of_le (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [hr.continuousAt.eventually (lt_mem_nhds hpos)] with a ha
    exact congrArg (fun m => Real.exp (p * base (I:=I) q x a) * m^p) (max_eq_left (le_of_lt ha))
  · dsimp only
    rw [s.support_zero,base_zero,score,← moving_center hv hf.1,s.eval]
  · obtain ⟨Y,hY,hy⟩ := s.support_le a
    rw [moving_diagonal hv] at hy
    refine ⟨F a Y,by simpa using hY,?_⟩
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_max_right _ _) (max_le_max (div_le_div_of_nonneg_right hy hK.le)
        le_rfl) p) (Real.exp_pos _).le

end Largest
open Largest

omit [I.Boundaryless] [IsRiemannianManifold I M] [CompactSpace M] in
theorem Peak.unit_max (h : Peak p u v w q c K t μ β ρ L U d m x V z)
    (hp : 0 < p) (hK : 0 < K) :
    0 < hessian I v x V V ∧ ∀ Y, ‖Y‖ = 1 → hessian I v x Y Y ≤ hessian I v x V V := by
  have hpos : 0 < hessian I v x V V / K := by
    by_contra! hn
    have hb := h.high
    rw [score,weight,max_eq_right hn,zero_pow hp.ne',mul_zero] at hb
    norm_num at hb
  refine ⟨(div_pos_iff_of_pos_right hK).mp hpos,?_⟩
  intro Y hY
  have hh := h.maximum x Y z hY h.interior.le
  simp only [test,add_le_add_iff_right,score,weight] at hh
  by_contra! hlt
  have he := div_lt_div_of_pos_right hlt hK
  rw [max_eq_left hpos.le,max_eq_left (hpos.trans he).le] at hh
  exact (not_lt_of_ge hh) (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he hpos.le hp.ne')
    (Real.exp_pos _))

theorem Peak.spectral_support (h : Peak p u v w q c K t μ β ρ L U d m x V z)
    (hv : ContMDiff I 𝓘(ℝ) ∞ v) (hq : ContMDiff I 𝓘(ℝ) ∞ q)
    (hp : 0 < p) (hK : 0 < K) (hδ : 0 < δ) (hf : SmoothFrame δ F) :
    ∃ s : Largest.Spectrum (moving v F 0) (Fin (Module.finrank ℝ (TangentSpace I x))),
      s.e s.k = V ∧ 0 < s.l s.k ∧
      supports p K v q V
        (fun a => weight p (s.support (moving v F) a / K) (base (I:=I) q x a)) := by
  obtain ⟨hpos,hmax⟩ := h.unit_max hp hK
  have hm (Y : TangentSpace I x) (hY : ‖Y‖ = 1) :
      moving v F 0 Y Y ≤ moving v F 0 V V := by
    rw [moving_center hv hf.1,moving_center hv hf.1]
    exact hmax Y hY
  obtain ⟨s,hs⟩ := exists_spectrum_with_top (moving_symm hv F 0) h.unit hm
  have hs' : 0 < s.l s.k := by rw [← s.eval,hs,moving_center hv hf.1]; exact hpos
  refine ⟨s,hs,hs',?_⟩
  simpa only [hs] using weighted_support hv hq hK hδ hf s hs' p

end MAKH.AB
