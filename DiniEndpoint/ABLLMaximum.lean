module
public import DiniEndpoint.ABLLDiff

/-! Supports through prescribed scoring directions and the sign at global maxima. -/

@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology Manifold TauCeti.Manifold
open scoped ContDiff Manifold RealInnerProductSpace
namespace MAKH.AB
open MAKH.AH MAKH.Intrinsic Cov Largest OrbitCenter

set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 4096

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M] [CompactSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F f u w : M → ℝ} {x : M} {C t ε μ : ℝ} {ι : Type*} [Fintype ι]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀
local notation "NormalAt" => Normal (I:=I₀) x


variable {p : ℕ} {K : ℝ} {v q : M → ℝ} {X : TangentSpace 𝓘(ℝ,E) x} {s : TangentSpace 𝓘(ℝ,E) x → ℝ}

theorem score_spectrum (hv : ContMDiff I₀ 𝓘(ℝ) ∞ v) (hq : ContMDiff I₀ 𝓘(ℝ) ∞ q)
    (hp : 0 < p) (hK : 0 < K) (N : NormalAt)
    (hu : ‖X‖ = 1) (hh : 1/8 ≤ score p K v q x X)
    (hm : ∀ Y : Tx, ‖Y‖ = 1 → score p K v q x Y ≤ score p K v q x X) :
    ∃ d : Spectrum (moving v N.frame 0) (Fin (finrank ℝ Tx)),
      d.e d.k = X ∧ 0 < d.l d.k ∧
      supports p K v q X (fun a => weight p (d.support (moving v N.frame) a / K)
        (base (I:=I₀) q x a)) := by
  have hpos : 0 < H v x X X := lt_of_lt_of_le (by positivity)
    (score_lower (z:=H v x X X) (q:=q x) hp hK le_rfl hh)
  have hm' (Y : Tx) (hY : ‖Y‖ = 1) :
      moving v N.frame 0 Y Y ≤ moving v N.frame 0 X X := by
    rw [moving_center hv N.smooth.1,moving_center hv N.smooth.1]
    have h := hm Y hY
    by_contra! hlt
    have he := div_lt_div_of_pos_right hlt hK
    have ht := div_pos hpos hK
    rw [score,score,weight,weight,max_eq_left ht.le,max_eq_left (ht.trans he).le] at h
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ he ht.le hp.ne')
      (Real.exp_pos _))
  obtain ⟨d,hd⟩ := exists_spectrum_with_top (moving_symm hv N.frame 0) hu hm'
  have hl : 0 < d.l d.k := by rw [← d.eval,hd,moving_center hv N.smooth.1]; exact hpos
  refine ⟨d,hd,hl,?_⟩
  simpa only [hd] using weighted_support hv hq hK N.pos N.smooth d hl p

omit [IsRiemannianManifold I₀ M] [CompactSpace M] in
theorem DiagonalGauge.L_nonpos (Q : DiagonalGauge n J ωg v F x)
    (hs : supports p K v q X s)
    (hm : ∀ y (Y : TangentSpace I₀ y), ‖Y‖ = 1 → score p K v q y Y ≤ score p K v q x X) :
    Q.L s ≤ 0 := by
  have hx : IsLocalMax s 0 := by
    filter_upwards [hs.2.2] with a ha
    obtain ⟨Y,hY,he⟩ := ha
    exact he.trans ((hm _ Y hY).trans_eq hs.2.1.symm)
  have hz (T : Tx) : Jet.d2 s 0 T T ≤ 0 := by
    simpa only [Chart.realHessian,hx.fderiv_eq_zero,zero_apply,sub_zero,Jet.d2]
      using Chart.realHessian_nonpos 0 hs.1 hx T
  apply Finset.sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (Q.pos i).le)
  rw [DiagonalGauge.op,hx.fderiv_eq_zero,zero_apply,add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (add_nonpos (hz _) (hz _)) (by norm_num)

end MAKH.AB
