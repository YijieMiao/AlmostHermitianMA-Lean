module

public import MAKH.CTWSolveFredholm
public import MAKH.CTWSolveWeak

@[expose] public section

/-!
# Fredholm reduction of the energy equation

The mass correction factors through the compact embedding and the mean
correction through ℝ. Their difference is compact into the energy dual.
The coercive shifted equation supplies the required isomorphism.
-/

noncomputable section

open scoped InnerProductSpace

namespace MAKH.CTW

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- Bounded inverse on the whole dual space. Symmetry of the drift and
a priori smoothness of the weak solution are not assumed. -/
theorem weak_unshift_equiv (a b : H →L[ℝ] K) (e : K) (m : H →L[ℝ] ℝ)
    (ha : IsCompactOperator a)
    (h0 : ∀ u, (∀ v, shiftForm a b 0 u v + m u * ⟪e,a v⟫_ℝ = 0) → u = 0) :
    ∃ U : H ≃L[ℝ] (H →L[ℝ] ℝ), ∀ u v, U u v = shiftForm a b 0 u v + m u * ⟪e,a v⟫_ℝ := by
  let s := 1 + ‖b‖^2
  let Q : K →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).bilinearComp (.id ℝ K) a
  let L := m.smulRight (Q e)
  let N := shiftForm a b 0 + L
  let P := L - s • (Q.comp a)
  have hp : IsCompactOperator P :=
    ((isCompactOperator_of_locallyCompactSpace_rng
      (ContinuousLinearMap.toSpanSingleton ℝ (Q e))).comp_clm m).sub ((ha.clm_comp Q).smul s)
  have heq : N - P = shiftForm a b s := by
    ext u v
    change shiftForm a b 0 u v + L u v - (L u v - s * ⟪a u,a v⟫_ℝ) = shiftForm a b s u v
    rw [shiftForm_apply, shiftForm_apply]
    ring
  have hs : Function.Bijective (N-P : H →L[ℝ] H →L[ℝ] ℝ) := by
    rw [heq]
    constructor
    · intro u w h
      exact (weak_shift a b (s:=s) le_rfl (shiftForm a b s w)).unique
        (fun v => DFunLike.congr_fun h v) (fun _ => rfl)
    · intro ℓ
      obtain ⟨u,hu⟩ := (weak_shift a b (s:=s) le_rfl ℓ).exists
      exact ⟨u,ContinuousLinearMap.ext hu⟩
  have hn (u : H) (h : N u = 0) : u = 0 := h0 u (fun v => DFunLike.congr_fun h v)
  obtain ⟨U,hU⟩ := compact_correction N P hp hs hn
  exact ⟨U,fun u v => DFunLike.congr_fun (hU u) v⟩

/-- A unique weak solution for any forcing in the target space of the
compact embedding, with the mean fixing the constant direction. -/
theorem weak_unshift (a b : H →L[ℝ] K) (e : K) (m : H →L[ℝ] ℝ)
    (ha : IsCompactOperator a)
    (h0 : ∀ u, (∀ v, shiftForm a b 0 u v + m u * ⟪e,a v⟫_ℝ = 0) → u = 0) (f : K) :
    ∃! u, ∀ v, shiftForm a b 0 u v + m u * ⟪e,a v⟫_ℝ = ⟪f,a v⟫_ℝ := by
  obtain ⟨U,hU⟩ := weak_unshift_equiv a b e m ha h0
  let ℓ : H →L[ℝ] ℝ := (innerSL ℝ f).comp a
  refine ⟨U.symm ℓ,fun v => ?_,?_⟩
  · rw [← hU,U.apply_symm_apply]
    rfl
  · intro w hw
    apply U.injective
    rw [U.apply_symm_apply]
    exact ContinuousLinearMap.ext fun v => (hU w v).trans (hw v)

end MAKH.CTW
