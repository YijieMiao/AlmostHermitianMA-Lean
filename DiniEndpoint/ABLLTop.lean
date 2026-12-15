module

public import DiniEndpoint.ABLLSpectral
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Choosing an orthonormal eigenbasis through a prescribed maximizing direction. -/

@[expose] public section
noncomputable section
open scoped InnerProductSpace
namespace MAKH.AB.Largest

set_option maxHeartbeats 1000000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {S : E →L[ℝ] E →L[ℝ] ℝ}
  {V : E}

omit [FiniteDimensional ℝ E] in
theorem Spectrum.maximal_eigen (s : Spectrum S ι) (hs : ∀ Y Z, S Y Z = S Z Y)
    (hv : ‖V‖ = 1) (hm : ∀ Y, ‖Y‖ = 1 → S Y Y ≤ S V V) (Y : E) :
    S V Y = s.l s.k * inner ℝ V Y := by
  have hu := s.upper V
  rw [hv,one_pow,mul_one] at hu
  have he := hm (s.e s.k) (s.e.orthonormal.1 _)
  rw [s.eval] at he
  have heq := le_antisymm hu he
  let c := 2 * (S V Y - s.l s.k * inner ℝ V Y)
  have h (t : ℝ) : c*t ≤ s.l s.k * ‖Y‖^2 - S Y Y := by
    have hh := s.upper (t • V + Y)
    simp only [map_add,add_apply,map_smul,smul_apply,smul_eq_mul,norm_add_sq_real,
      norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hv,real_inner_smul_left,heq,hs Y V] at hh
    unfold c
    linarith only [hh]
  by_cases h0 : c = 0
  · unfold c at h0
    linarith only [h0]
  · have hi := h ((s.l s.k * ‖Y‖^2 - S Y Y + 1)/c)
    rw [mul_div_cancel₀ _ h0] at hi
    linarith only [hi]

omit [FiniteDimensional ℝ E] in
/-- Rotate only the top eigenspace, including the case of a multiple top
eigenvalue. The orthogonal reflection also works when its normal vanishes. -/
theorem Spectrum.with_top (s : Spectrum S ι) (hs : ∀ Y Z, S Y Z = S Z Y)
    (hv : ‖V‖ = 1) (hm : ∀ Y, ‖Y‖ = 1 → S Y Y ≤ S V V) :
    ∃ d : Spectrum S ι, d.e d.k = V := by
  let W := s.e s.k - V
  let f := (ℝ ∙ W)ᗮ.reflection
  have hW (Y : E) : S W Y = s.l s.k * inner ℝ W Y := by
    rw [show W = s.e s.k - V from rfl,map_sub,sub_apply,s.eigen,
      s.maximal_eigen hs hv hm,inner_sub_left]
    ring
  have h (i : ι) (Y : E) : S (f (s.e i)) Y = s.l i * inner ℝ (f (s.e i)) Y := by
    by_cases hi : s.l i = s.l s.k
    · unfold f
      rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply]
      simp only [two_smul,map_neg,map_sub,map_add,map_smul,neg_apply,sub_apply,add_apply,
        smul_apply,smul_eq_mul,inner_neg_left,inner_sub_left,inner_add_left,real_inner_smul_left,
        hW,s.eigen,hi]
      ring
    · have hz : inner ℝ W (s.e i) = 0 := by
        have hl := hs (s.e i) W
        rw [s.eigen,hW,real_inner_comm W] at hl
        exact (mul_eq_zero.mp (show (s.l i - s.l s.k) * inner ℝ W (s.e i) = 0 by
          rw [sub_mul,hl,sub_self])).resolve_left (sub_ne_zero.mpr hi)
      have he : f (s.e i) = s.e i :=
        Submodule.reflection_mem_subspace_eq_self
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hz)
      rw [he,s.eigen]
  refine ⟨⟨s.e.map f,s.l,s.k,s.top,h⟩,?_⟩
  exact Submodule.reflection_sub ((s.e.orthonormal.1 _).trans hv.symm)

theorem exists_spectrum_with_top (hs : ∀ Y Z, S Y Z = S Z Y)
    (hv : ‖V‖ = 1) (hm : ∀ Y, ‖Y‖ = 1 → S Y Y ≤ S V V) :
    ∃ d : Spectrum S (Fin (Module.finrank ℝ E)), d.e d.k = V := by
  have hV : V ≠ 0 := by intro h; simp [h] at hv
  have : Nontrivial E := ⟨V,0,hV⟩
  obtain ⟨s⟩ := exists_spectrum hs rfl (Module.finrank_pos (R:=ℝ) (M:=E))
  exact s.with_top hs hv hm

end MAKH.AB.Largest
