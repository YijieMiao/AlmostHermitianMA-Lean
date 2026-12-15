module
public import DiniEndpoint.ABDetHigh
public import DiniEndpoint.ABLLErrors

/-! Summing the two real diagonal errors and the drift in a unitary gauge. -/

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
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {F f u w : M → ℝ} {x : M} {C t ε μ : ℝ} {ι : Type*} [Fintype ι]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Tx" => TangentSpace I₀ x
local notation "H" => TauCeti.Manifold.hessian I₀
local notation "NormalAt" => Normal (I:=I₀) x
namespace DiagonalGauge

theorem smallError_of_controls (P : DiagonalGauge n J ωg u F x)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u) (N : NormalAt) (s : Spectrum (moving u N.frame 0) ι)
    (hl : 1 ≤ s.l s.k) (hC : 1 ≤ C) (hp : P.controls C)
    (hR : GeoPath.CurvatureBound I₀ M C) (hR' : CurvatureSlope I₀ M C)
    (hH : ∀ X Y, |H u x X Y| ≤ C*s.l s.k * ‖X‖ * ‖Y‖)
    (hdv : ∀ X, |mvfderiv I₀ u x X| ≤ C*s.l s.k * ‖X‖) :
    P.smallError hJ hu N (s.e s.k) C (s.l s.k) := by
  unfold smallError
  intro W g i
  have hv : ‖W.val x‖ ≤ 1 := by unfold W; rw [normal_center,s.e.orthonormal.1]
  have hx : ‖(P.fx i).val x‖ ≤ 1 := by
    change ‖P.X i x‖ ≤ 1
    rw [X_center,P.col_norm hd hJ hw hg]
  have hy : ‖(P.fy hJ i).val x‖ ≤ 1 := by
    change ‖J x (P.X i x)‖ ≤ 1
    rw [J_norm hJ hw hg,X_center,P.col_norm hd hJ hw hg]
  have h₁ := hp (P.fx i) ⟨.inl (.inl i),rfl⟩
  have h₂ := hp (P.fy hJ i) ⟨.inl (.inr i),rfl⟩
  have h₃ := hp (polar hJ (P.fx i) (P.fx i)) ⟨.inr (.inl i,.inl i),rfl⟩ W hv
  have h0 := mul_nonneg (zero_le_one.trans hC) (zero_le_one.trans hl)
  have ha := errSecond_le hC h0 hR hR' g hH hdv W (P.fx i) hv hx (normal_parallel N _)
    (h₁ W hv).2.1 (h₁ W hv).2.2 (h₁ _ hx).2.1
  have hb := errSecond_le hC h0 hR hR' g hH hdv W (P.fy hJ i) hv hy (normal_parallel N _)
    (h₂ W hv).2.1 (h₂ W hv).2.2 (h₂ _ hy).2.1
  have hc := errDrift_le hC h0 hR g hH hdv W (polar hJ (P.fx i) (P.fx i)) hv
    h₃.1 h₃.2.1 h₃.2.2
  exact (add_le_add (add_le_add ha hb) hc).trans_eq (by ring)

end DiagonalGauge
end MAKH.AB
