module

public import MAKH.MainHolder

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.TwoPoint Bundle Set Filter Topology Metric
open scoped NNReal Manifold ContDiff
namespace MAKH.PaperOne

variable {m n : ℕ}
local notation "d" => Fin (m+1)
local notation "V" => EuclideanSpace ℝ (Fin (m+1))
local notation "I₀" => 𝓘(ℝ,V)

variable {M : Type*} [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (m+1))) M]
  [CompactSpace M] [ConnectedSpace M] [IsManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) ∞ (EuclideanSpace ℝ (Fin (m+1))) (fun x : M ↦ TangentSpace 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) x)]
  [IsRiemannianManifold 𝓘(ℝ,EuclideanSpace ℝ (Fin (m+1))) M]
  {J : EndField (EuclideanSpace ℝ (Fin (m+1))) M}
  {ωg χ : TwoField (EuclideanSpace ℝ (Fin (m+1))) M}

set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 210000



section Data
variable {X : Type*} [MetricSpace X] {F : X → ℝ} {α K_F : ℝ}

/-- Include zero to allow constant functions and empty sets of pairs. -/
def holderValues (F : X → ℝ) (α : ℝ) : Set ℝ :=
  insert 0 {q | ∃ x y : X, x ≠ y ∧ q = |F x - F y| / dist x y ^ α}

/-- The sum norm in MA Theorem 1.1. The two boundedness clauses prevent
the real supremum convention for unbounded sets from giving a false bound. -/
def DataBound (F : X → ℝ) (α K_F : ℝ) : Prop :=
  BddAbove (insert 0 (Set.range fun x ↦ |F x|)) ∧ BddAbove (holderValues F α) ∧
  sSup (insert 0 (Set.range fun x ↦ |F x|)) + sSup (holderValues F α) ≤ K_F

theorem dataBound_iff : DataBound F α K_F ↔
    ∃ A H : ℝ, 0 ≤ A ∧ 0 ≤ H ∧ A + H ≤ K_F ∧ (∀ x, |F x| ≤ A) ∧
      ∀ x y, |F x - F y| ≤ H * dist x y ^ α := by
  constructor
  · rintro ⟨ha,hh,hk⟩
    refine ⟨_,_,le_csSup ha (Or.inl rfl),le_csSup hh (Or.inl rfl),hk,
      fun x ↦ le_csSup ha (Or.inr ⟨x,rfl⟩),fun x y ↦ ?_⟩
    by_cases h : x = y
    · rw [h,sub_self,abs_zero]
      exact mul_nonneg (le_csSup hh (Or.inl rfl)) (Real.rpow_nonneg dist_nonneg _)
    apply (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr h) _)).mp
    exact le_csSup hh (Or.inr ⟨x,y,h,rfl⟩)
  · rintro ⟨A,H,ha,hh,hk,hf,hd⟩
    have h₁ : A ∈ upperBounds (insert 0 (Set.range fun x ↦ |F x|)) := by
      rintro _ (rfl | ⟨x,rfl⟩)
      · exact ha
      exact hf x
    have h₂ : H ∈ upperBounds (holderValues F α) := by
      rintro _ (rfl | ⟨x,y,h,rfl⟩)
      · exact hh
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr h) _)).mpr (hd x y)
    exact ⟨⟨A,h₁⟩,⟨H,h₂⟩,(add_le_add (csSup_le (insert_nonempty _ _) h₁)
      (csSup_le (insert_nonempty _ _) h₂)).trans hk⟩
end Data

/-- MA Theorem 1.1, using the sum norm of the prescribed data and
the original dimension restriction. The same bound applies in §4.4. -/
theorem theorem_1_1 (hd : Module.finrank ℝ V = 2*n) (hn : 2 ≤ n)
    (hJ : IsComplexField J) (hw : IsPositiveForm J ωg) (hχ : IsPositiveForm J χ)
    (hg : ∀ x (X Y : TangentSpace I₀ x), ωg x X (J x Y) = inner ℝ X Y) :
    ∃ (s : Finset M) (r : M → ℝ), (∀ x, 0 < r x) ∧
    let p := fun a : s ↦ a.val
    let K := fun a : s ↦ closedBall (chartAt V a.val a.val) (r a.val / 2)
    let e := EuclideanSpace.basisFun d ℝ
    CoordinateCover p K ∧
    ∀ α K_F : ℝ, 0 < α → α < 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ F : M → ℝ, DataBound F α K_F →
      (∃! w : (M → ℝ) × ℝ, solution n hw hχ w.1 F w.2) ∧
      ∀ (u : M → ℝ) (b : ℝ), solution n hw hχ u F b ∨ viscosity n hw hχ u F b →
        solution n hw hχ u F b ∧ |b| + chartHolder p K e α u ≤ C ∧
        ReferenceBounds J ωg χ C u ∧
        (∀ a, ∀ x ∈ interior (K a), JetBound C (localPotential V u (p a)) x) ∧
        ∀ a j k, ∀ x ∈ interior (K a), ∀ y ∈ interior (K a), x ≠ y →
          partialHolderQuotient α (localPotential V u (p a)) (e j) (e k) x y ≤ C := by
  obtain ⟨s,r,hr,hK,h⟩ := holder hd (by omega) hJ hw hχ hg
  refine ⟨s,r,hr,hK,fun α K_F hα hα' ↦ ?_⟩
  obtain ⟨C,hC,hest⟩ := h (max K_F 0) (max K_F 0) α (le_max_right _ _)
    (le_max_right _ _) hα hα'
  refine ⟨C,hC,fun F hF ↦ ?_⟩
  obtain ⟨A,H,hA,hH,hK',hf,hh⟩ := dataBound_iff.mp hF
  have ha : A ≤ max K_F 0 := le_max_of_le_left (by linarith)
  have he : H ≤ max K_F 0 := le_max_of_le_left (by linarith)
  obtain ⟨u,b,hs,hu,hv,hb⟩ := hest F (fun x ↦ (hf x).trans ha)
    (fun x y ↦ (hh x y).trans (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg dist_nonneg _)))
  refine ⟨⟨⟨u,b⟩,hs,fun w hw' ↦ Prod.ext_iff.mpr (hu w.1 w.2 hw')⟩,?_⟩
  intro v c hvc
  obtain ⟨rfl,rfl⟩ := hvc.elim (hu v c) (hv v c)
  exact ⟨hs,hb⟩

end MAKH.PaperOne
