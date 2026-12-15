module
public import DiniEndpoint.ABLLSpectral
public import DiniEndpoint.ABDetEntries

/-!
# Real and complex decompositions of the top direction

The Hermitian form used for the stored matrix is linear in the second
argument. Consequently ν is conjugated and ζ has the opposite sign when
compared with the frame linear in the first argument. Their absolute
squares are unchanged.
-/

@[expose] public section
noncomputable section
open Matrix Module
open scoped RealInnerProductSpace ComplexConjugate
namespace MAKH.AB
open MAKH.Intrinsic Largest

set_option maxHeartbeats 1700000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {S : E →L[ℝ] E →L[ℝ] ℝ} {J : E →L[ℝ] E}

namespace Largest.Spectrum

variable (s : Spectrum S ι)

abbrev Other (s : Spectrum S ι) := ↥(Finset.univ.erase s.k)

def transverse (s : Spectrum S ι) (i : s.Other) := s.l i
def zeta (s : Spectrum S ι) (J : E →L[ℝ] E) (i : s.Other) := -⟪s.e i,J (s.e s.k)⟫

theorem sum_other {W : Type*} [AddCommMonoid W] (f : ι → W) :
    (∑ i : s.Other, f i) = ∑ i ∈ Finset.univ.erase s.k, f i :=
  (Finset.sum_subtype _ (fun _ => Iff.rfl) f).symm

theorem sum_top_zero {W : Type*} [AddCommMonoid W] (f : ι → W) (h : f s.k = 0) :
    (∑ i : s.Other, f i) = ∑ i, f i := by
  rw [s.sum_other,← Finset.sum_erase_add _ _ (Finset.mem_univ s.k),h,add_zero]

theorem zeta_norm (hj : ∀ X, J (J X) = -X) (ho : ∀ X, ‖J X‖ = ‖X‖) :
    ∑ i, s.zeta J i ^ 2 = 1 := by
  let V := s.e s.k
  have h : ⟪V,J V⟫ = 0 := by
    have h' := inner_J_skew J hj ho V V
    rw [real_inner_comm] at h'
    linarith only [h']
  change ⟪s.e s.k,J V⟫ = 0 at h
  simp only [zeta,neg_sq]
  rw [s.sum_top_zero (fun i => ⟪s.e i,J V⟫^2) (by simp [h])]
  have hh := s.e.sum_inner_mul_inner (J V) (J V)
  rw [real_inner_self_eq_norm_sq,ho,show ‖V‖ = 1 from s.e.orthonormal.1 _,one_pow] at hh
  simp only [← real_inner_comm (J V)] at hh
  simpa only [pow_two] using hh

theorem zeta_eval (hj : ∀ X, J (J X) = -X) (ho : ∀ X, ‖J X‖ = ‖X‖) :
    S (J (s.e s.k)) (J (s.e s.k)) = ∑ i, s.transverse i * s.zeta J i ^ 2 := by
  let V := s.e s.k
  have h : ⟪V,J V⟫ = 0 := by
    have h' := inner_J_skew J hj ho V V
    rw [real_inner_comm] at h'
    linarith only [h']
  change ⟪s.e s.k,J V⟫ = 0 at h
  simp only [zeta,transverse,neg_sq]
  rw [s.sum_top_zero (fun i => s.l i * ⟪s.e i,J V⟫^2) (by simp [h])]
  calc
    _ = S (∑ i, ⟪s.e i,J V⟫ • s.e i) (J V) := by rw [s.e.sum_repr']
    _ = _ := by
      rw [map_sum,_root_.sum_apply]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,_root_.smul_apply,smul_eq_mul,s.eigen]
      ring

theorem zeta_lin (hj : ∀ X, J (J X) = -X) (ho : ∀ X, ‖J X‖ = ‖X‖) (L : E →L[ℝ] ℂ) :
    ∑ i, (s.zeta J i : ℂ) * L (s.e i) = -L (J (s.e s.k)) := by
  let V := s.e s.k
  have h : ⟪V,J V⟫ = 0 := by
    have h' := inner_J_skew J hj ho V V
    rw [real_inner_comm] at h'
    linarith only [h']
  change ⟪s.e s.k,J V⟫ = 0 at h
  simp only [zeta,Complex.ofReal_neg,neg_mul,Finset.sum_neg_distrib]
  rw [s.sum_top_zero (fun i => (⟪s.e i,J V⟫ : ℂ) * L (s.e i)) (by simp [h])]
  have hh := congrArg L (s.e.sum_repr' (J V))
  simp only [map_sum,map_smul,Complex.real_smul] at hh
  exact congrArg Neg.neg hh

end Largest.Spectrum

variable (b : OrthonormalBasis (Fin n ⊕ Fin n) ℝ E)

/-- Coefficients with the matrix convention of Frozen.entries. -/
def nu (V : E) (i : Fin n) : ℂ := conj (coordinates b V i)

theorem nu_norm (V : E) : ∑ i, ‖nu b V i‖^2 = ‖V‖^2 := by
  have h := b.sum_inner_mul_inner V V
  rw [Fintype.sum_sum_type,real_inner_self_eq_norm_sq] at h
  simp only [nu,Complex.norm_conj,Complex.sq_norm,Complex.normSq_apply,coordinates,dx,dy,
    dual_inner,Finset.sum_add_distrib,real_inner_comm V] at h ⊢
  exact h

def mixedRow (L : E →L[ℝ] ℂ) (i : Fin n) : ℂ :=
  (L (b (.inl i)) - Complex.I * L (b (.inr i))) / (Real.sqrt 2 : ℂ)

theorem mixedRow_eval (hj : ∀ X, J (J X) = -X) (hb : ∀ i, b (.inr i) = J (b (.inl i)))
    (V : E) (L : E →L[ℝ] ℂ) :
    (Real.sqrt 2 : ℂ) * (∑ i, conj (nu b V i) * mixedRow b L i) =
      L V - Complex.I * L (J V) := by
  have h₁ := congrArg L (b.sum_repr' V)
  have h₂ := congrArg L (congrArg J (b.sum_repr' V))
  rw [Fintype.sum_sum_type,map_add] at h₁
  rw [Fintype.sum_sum_type,map_add,map_add] at h₂
  simp only [map_sum,map_smul,Complex.real_smul,hb,hj,map_neg] at h₁ h₂
  rw [← h₁,← h₂,Finset.mul_sum,mul_add,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [nu,starRingEnd_apply,star_star,mixedRow,coordinates,dx,dy,dual_inner,hb]
  rw [← Complex.re_add_im (⟨_,_⟩ : ℂ)]
  dsimp only
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

end MAKH.AB
