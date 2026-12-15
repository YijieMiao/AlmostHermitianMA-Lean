module
public import DiniEndpoint.ABLLMaximum
public import DiniEndpoint.ABLiftInterface

/-! The lifted graph and the real trace of the contact Hessian. -/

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

variable {P R B : ℝ} [DecidableEq ι]

variable {K L U : ℝ}
local notation "Idx" => Fin n ⊕ Fin n

private theorem graph_jets {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (T : V →L[ℝ] V) {f : V × V → ℝ} {z : V}
    (hf : ContDiffAt ℝ 2 f (0,z)) (h0 : fderiv ℝ f (0,z) = 0) :
    let g := fun a => f (a,z + T a)
    fderiv ℝ g 0 = 0 ∧ ∀ X, Jet.d2 g 0 X X = Jet.d2 f (0,z) (X,T X) (X,T X) := by
  intro g
  let G (a : V) := (a,z + T a)
  have he : G 0 = (0,z) := by simp [G]
  have hg : ContDiffAt ℝ 2 f (G 0) := by rwa [he]
  have hs : ContDiffAt ℝ 2 G 0 := contDiffAt_id.prodMk (contDiffAt_const.add T.contDiff.contDiffAt)
  constructor
  · have h := ((hg.differentiableAt (by simp)).hasFDerivAt.comp 0
      (hs.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [he,h0,ContinuousLinearMap.zero_comp] at h
    exact h
  · intro X
    have h := (directional_jet (hg.comp 0 hs) X).2
    have h' := Chart.deriv_deriv_line hf (X,T X)
    simp only [G,Function.comp_apply,Prod.smul_mk,Prod.mk_add_mk,zero_add,map_smul] at h h'
    exact h.symm.trans h'

theorem trace_horizontal (Q : DiagonalGauge n J ωg u F x)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J) (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = ⟪X,Y⟫)
    (T : Tx →L[ℝ] Tx) {l : Tx × Tx → ℝ} {z : Tx}
    (hl : ContDiffAt ℝ 2 l (0,z)) (h0 : fderiv ℝ l (0,z) = 0)
    (hpos : ∀ W, 0 ≤ negForm K (L/t) l (0,z) W W)
    (hL : 0 < L) (ht : 0 < t) (hK : 0 < K)
    (hcoef : ∀ i, 2*Q.g i ≤ U*K) (X : Tx) (hX : ‖X‖ = 1) :
    negForm K (L/t) l (0,z) (X,T X) (X,T X) ≤ U/L * (-(t*Q.lift T l z)) := by
  obtain ⟨b,hb,hb'⟩ := Q.adapted hd hJ hw hg
  let D := (ContinuousLinearMap.id ℝ Tx).prod T
  let c (i : Fin n) := (L*K/2)*(Q.g i)⁻¹
  have h1 : ∑ i, ⟪b i,X⟫ • D (b i) = (X,T X) := by
    simp only [← map_smul,← map_sum,b.sum_repr']
    rfl
  have h2 : ∑ i, ⟪b i,X⟫^2 = 1 := by
    have h := b.sum_inner_mul_inner X X
    rw [real_inner_self_eq_norm_sq,hX,one_pow] at h
    simpa only [real_inner_comm X,pow_two] using h
  have h3 (i : Fin n) : L ≤ U*c i := by
    rw [show U*c i = (U*(L*K/2))/Q.g i by unfold c; simp only [div_eq_mul_inv,mul_assoc]]
    rw [le_div_iff₀ (Q.pos i)]
    linarith only [mul_le_mul_of_nonneg_left (hcoef i) hL.le]
  apply horizontal_of_frame _ hpos (fun i => D (b i)) _ (Sum.elim c c) _ h1 h2 hL
    (by intro i; cases i <;> exact h3 _)
  obtain ⟨h4,h5⟩ := graph_jets T hl h0
  rw [Fintype.sum_sum_type,← Finset.sum_add_distrib,lift,DiagonalGauge.L,Finset.mul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [op,h4,h5,zero_apply,add_zero,Sum.elim_inl,Sum.elim_inr,hb',hb,c,D,
    ContinuousLinearMap.prod_apply,ContinuousLinearMap.id_apply,negForm_eval]
  field_simp
  ring

end DiagonalGauge
end MAKH.AB
