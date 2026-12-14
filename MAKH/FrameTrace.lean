module
public import MAKH.FrameBounds

@[expose] public section
open Matrix Set Metric Bundle MAKH.Intrinsic MAKH.Strong MAKH.AH
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Manifold ContDiff
noncomputable section
namespace MAKH.Frozen

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {n : ℕ}

/-- The trace in one B-unitary complex basis. The next result proves that
the choice of normalized basis is immaterial. -/
def TraceAtMost (n : ℕ) (j : V →L[ℝ] V) (A B : Tensor V) (T : ℝ) : Prop :=
  ∃ w : Fin n → V, entries j B w = 1 ∧ ∑ i, A (w i) (j (w i)) ≤ T

omit [FiniteDimensional ℝ V] in
theorem trace_entries (j : V →L[ℝ] V) (A : Tensor V) (v : Fin n → V) :
    (entries j A v).trace.re = ∑ i, A (v i) (j (v i)) := by
  simp [entries,trace,Complex.re_sum]

theorem unitary_trace (hd : Module.finrank ℝ V = 2*n)
    (j : V →L[ℝ] V) (hj : ∀ X, j (j X) = -X) (A B : Tensor V)
    (hta : ∀ X Y, A (j X) (j Y) = A X Y)
    (hs : ∀ X Y, B X Y = -B Y X) (ht : ∀ X Y, B (j X) (j Y) = B X Y)
    (hp : ∀ X, X ≠ 0 → 0 < B X (j X)) (T : ℝ) :
    TraceAtMost n j A B T ↔
    ∀ v : Fin n → V, entries j B v = 1 → (entries j A v).trace.re ≤ T := by
  obtain ⟨U,hU⟩ := exists_metric_frame j hj B hs ht hp
  have ho := frameJ_orthogonal j hj B hs U hU
  obtain ⟨b,hb⟩ := exists_adapted _ (frameJ_sq j hj U) ho hd
  have he : frameMatrix j B U b = 1 := by
    rw [frameMatrix,pull_metric j B ht U hU,fundamental_matrix _ ho b hb]
  have htr (v : Fin n → V) (hv : entries j B v = 1) :
      (entries j A v).trace = (frameMatrix j A U b).trace := by
    obtain ⟨R,hR⟩ := change_entries j hj U b hb v
    rw [hR B ht, he, mul_one] at hv
    have hri : R * Rᴴ = 1 := mul_eq_one_comm.mp hv
    rw [hR A hta, trace_mul_comm,← Matrix.mul_assoc,hri,one_mul]
  constructor
  · rintro ⟨w,hw,h⟩ v hv
    rw [htr v hv, ← htr w hw, trace_entries]
    exact h
  intro h
  obtain ⟨v,hv⟩ := normalized_columns hd j hj B hs ht hp
  exact ⟨v,hv,(trace_entries j A v).symm.le.trans (h v hv)⟩

/-- Transfer the invariant trace estimate to an arbitrary fixed chart list.
The reference trace is necessary if the list is not unitary. -/
theorem chart_trace (hd : Module.finrank ℝ V = 2*n)
    (j : V →L[ℝ] V) (hj : ∀ X, j (j X) = -X) (A B : Tensor V)
    (ha : ∀ X Y, A X Y = -A Y X) (hta : ∀ X Y, A (j X) (j Y) = A X Y)
    (hpa : ∀ X, X ≠ 0 → 0 < A X (j X))
    (hs : ∀ X Y, B X Y = -B Y X) (ht : ∀ X Y, B (j X) (j Y) = B X Y)
    (hp : ∀ X, X ≠ 0 → 0 < B X (j X))
    {T : ℝ} (htr : TraceAtMost n j A B T) (v : Fin n → V) :
    (entries j A v).trace.re ≤ T * (entries j B v).trace.re := by
  obtain ⟨U,hU⟩ := exists_metric_frame j hj B hs ht hp
  have ho := frameJ_orthogonal j hj B hs U hU
  obtain ⟨b,hb⟩ := exists_adapted _ (frameJ_sq j hj U) ho hd
  have he : frameMatrix j B U b = 1 := by
    rw [frameMatrix,pull_metric j B ht U hU,fundamental_matrix _ ho b hb]
  have hbound := (unitary_trace hd j hj A B hta hs ht hp T).mp htr (fun i => U (b (.inl i)))
    ((entries_eq_frame j B U b).trans he)
  rw [entries_eq_frame] at hbound
  have hpos := frameMatrix_posDef j hj A ha hta U b hb hpa
  have hmat := (matrix_sandwich (a:=0) (b:=T) hpos.isHermitian (fun i =>
    ⟨(hpos.eigenvalues_pos i).le, (eigenvalue_bounds hpos i).2.trans hbound⟩)).2
  obtain ⟨R,hR⟩ := change_entries j hj U b hb v
  have hq := ((Matrix.le_iff.mp hmat).conjTranspose_mul_mul_same R).trace_nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, trace_sub,
    trace_smul] at hq
  rw [hR A hta, hR B ht, he]
  simpa only [Complex.sub_re,Complex.smul_re,smul_eq_mul,Complex.zero_re,sub_nonneg]
    using (Complex.le_def.mp hq).1

end MAKH.Frozen
