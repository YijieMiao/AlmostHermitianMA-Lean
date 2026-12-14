module

public import MAKH.PeriodicNormalization

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
namespace MAKH.Frozen

variable {d ι V : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

set_option maxHeartbeats 2400000 in
/-- A periodic estimate. The dilation is chosen once, before the
potential, to absorb the gradient bound from the fundamental domain.
Only ordinary Dini summability at the small scales is used. -/
theorem periodic_estimate (e : OrthonormalBasis d ℝ V) (W : Matrix d ι ℂ)
    (hw : (gram W).map Complex.ofReal ∈ window d (1/2))
    {A R T P : ℝ} {Ω : ℝ → ℝ} (_hA : 0 < A) (hr : 0 < R) (hT : 0 < T) (hP : 0 < P)
    (hm : MonotoneOn Ω (Icc 0 R)) (hz : Ω 0 = 0)
    (hi : IntegrableOn (fun t => Ω t / t) (Ioc 0 R)) :
    ∃ C : ℝ, ∀ (u F : V → ℝ) (b H : ℝ), ContDiff ℝ 2 u →
      (∃ x, IsLocalMin u x) → (∃ x, IsLocalMax u x) → (∀ x, |F x| ≤ A) →
      (∀ x y : V, ∀ t ∈ Icc 0 R, P*‖x-y‖ ≤ t → |F x - F y| ≤ Ω t) →
      (∀ x, let N := 1+project W (hessian e u x)
        N.PosDef ∧ N.det.re = Real.exp (F x+b) ∧ N.trace.re ≤ T) →
      IsGreatest (range (fun z => ‖Jet.d2 u z‖)) H →
      (∀ z, ‖fderiv ℝ u z‖ ≤ P*H) → H ≤ C := by
  obtain ⟨κ,hκ,hκ₁,hwin⟩ := uniform_ellipticity (ι:=ι) (Real.exp_pos (-(2*A))) hT
  have hκ' : κ ≤ κ⁻¹ := hκ₁.le.trans ((one_le_inv₀ hκ).mpr hκ₁.le)
  let l := κ * ((1/2)/2)
  have hl : 0 < l := by unfold l; positivity
  obtain ⟨hd,D,ν,hD,hν,hek⟩ := ViscIsometry.frozen_pde e l (κ⁻¹ * ((1/2)⁻¹/2)) hl
    (mul_le_mul hκ' (by norm_num) (by norm_num) (by positivity))
  obtain ⟨τ,ht,ht',hsmall⟩ := choose_ratio D hν
  let s := 8*D*P+1
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨μ,hsum,hμ⟩ := tail_scales (A:=A) (mul_pos hP hs) hr ht
    (ht'.trans (by norm_num)) hm hz hi
  let B := (2*A) / (Fintype.card d * l)
  let L := (2 * Fintype.card d * l)⁻¹
  refine ⟨2*(B+D*(B+2*(L/τ^2)*∑' i, μ i)),?_⟩
  intro u F b H hu hmin hmax hF hmod he hp hg
  have hb := periodic_balance e W hu hmin hmax hF (fun x => ⟨(he x).1,(he x).2.1⟩)
  obtain ⟨y,hy⟩ := hp.1
  let p := s⁻¹ • y
  have hpy : s • p = y := smul_inv_smul₀ hs.ne' y
  have hH : 0 ≤ H := (norm_nonneg (Jet.d2 u y)).trans_eq hy
  let v := fun z => u (s • z) / s^2
  have hv : ContDiff ℝ 2 v :=
    (hu.comp (contDiff_const.smul contDiff_id)).div_const _
  have hq (z) : hessian e v z = hessian e u (s • z) := by
    unfold hessian v
    rw [scaled_hessian hs]
  have hOp (z) : op κ 1 W (hessian e v z) = F (s • z) + b := by
    obtain ⟨hpos,hdet,htr⟩ := he (s • z)
    have hlow : -(2*A) ≤ F (s • z) + b := by
      linarith only [(abs_le.mp (hF (s • z))).1,(abs_le.mp hb).1]
    rw [hq,op_exact hκ hκ₁.le _ _ (hwin _ hpos
      (hdet ▸ Real.exp_le_exp.mpr hlow) htr),hdet,Real.log_exp]
  have herr (i : ℕ) (z) (hz : z ∈ ball p (1*τ^i)) :
      |op κ 1 W (hessian e v z) - (F y+b)| ≤ μ i := by
    rw [hOp,add_sub_add_right_eq_sub]
    apply hμ
    · exact (abs_sub _ _).trans ((add_le_add (hF _) (hF _)).trans_eq (two_mul A).symm)
    intro t ht hle
    apply hmod _ _ t ht
    have hzp : ‖z-p‖ < τ^i := by simpa [dist_eq_norm] using hz
    have hzp' : ‖s • z-y‖ = s*‖z-p‖ := by
      rw [← hpy,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    rw [hzp',← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hzp.le (by positivity)).trans hle
  have hf₀ : |F y + b| ≤ 2*A :=
    (abs_add_le _ _).trans ((add_le_add (hF _) hb).trans_eq (two_mul A).symm)
  have hB : (|F y+b| + Fintype.card ι * κ⁻¹ * ‖(1:Matrix ι ι ℂ)-1‖) /
      (Fintype.card d * l) ≤ B := by
    rw [sub_self,norm_zero,mul_zero,add_zero]
    exact div_le_div_of_nonneg_right hf₀ (by positivity)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,hbnd⟩ := hessian_chain_bound e hd hek 1 hκ hκ₁.le
    (by norm_num : (0:ℝ) < 1/2) hw v p (F y+b) zero_lt_one le_rfl ht ht' hν hsmall hB
    hv.continuous.continuousOn (fun _ _ => hv.contDiffAt)
    (fun z _ => period_gradient hs hg z) μ herr hD hsum
  have hH' : ‖Jet.d2 v p‖ = H := by
    unfold Jet.d2 v
    rw [scaled_hessian hs,hpy]
    exact hy
  rw [hH',div_one] at hbnd
  have he' : 4*D*(P*H/s) ≤ H/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hs]
    unfold s
    linarith only [hH]
  change H ≤ B + D * (2*(2*(P*H/s)+B/2) + 2*(L/τ^2)*∑' i, μ i) at hbnd
  linarith only [hbnd,he']

end MAKH.Frozen
