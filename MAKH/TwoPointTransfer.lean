module

public import MAKH.TwoPointEstimates

@[expose] public section
noncomputable section
open MAKH.AH MAKH.Intrinsic Bundle Module Filter Topology Set
open scoped Manifold ContDiff ComplexOrder
namespace MAKH.TwoPoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {j : EndField E M} {ωg χ : TwoField E M} {n : ℕ}
open Manifold TauCeti.Manifold MAKH.GeoPath
variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [IsRiemannianManifold 𝓘(ℝ,E) M]
local notation "V" => EuclideanSpace ℂ (Fin n)
local notation "I₀" => 𝓘(ℝ,E)


/-- The genuine bilinear drift tensor expressed in the canonical chart. -/
def raw (j : EndField E M) (x : M) (X Y : TangentSpace I₀ x) : TangentSpace I₀ x :=
  Chart.driftMap (chartGamma E x) (inFrame j x) (chartAt E x x) X Y

omit [IsRiemannianManifold I₀ M] in
private theorem raw_shift (x : M) (j : EndField E M) (X Y : TangentSpace I₀ x) :
    raw j x Y Y - raw j x X X = raw j x (Y-X) Y + raw j x X (Y-X) := by
  let B := Chart.driftMap (chartGamma E x) (inFrame j x) (chartAt E x x)
  have aux (u v : E) : B v v - B u u = B (v-u) v + B u (v-u) := by
    rw [map_sub,sub_apply,map_sub]
    abel
  exact aux X Y

/-- Frame alignment is only needed for matched vectors. Smooth transport
of the bilinear drift is asked for separately and in ordinary tensor norm. -/
def AlignedFrames (j : EndField E M) (ωg : TwoField E M) (i : Fin n)
    (H R : ℝ) : Prop :=
  ∀ x y : M, 0 < dist x y → dist x y < R →
    ∀ (U : TangentSpace I₀ x ≃ₗᵢ[ℝ] TangentSpace I₀ y) (e : TangentSpace I₀ x), ‖e‖ = 1 →
      (∃ (r : ℝ) (P : ∀ t, TangentSpace I₀ x →ₗ[ℝ] TangentSpace I₀ (segment I₀ r x y t)),
        dist x y < r ∧ (∀ p : M, IsNormalDomain I₀ M p (Metric.ball 0 r)) ∧
        Transport (x:=x) (I:=I₀) (segment I₀ r x y) P ∧
        (∀ Z, P 0 Z = Z) ∧ (∀ Z, P 1 Z = U Z) ∧
        ∀ t ∈ Icc (0:ℝ) 1, P t (dist x y • e) = curveVelocity I₀ (segment I₀ r x y) t) →
    ∃ ex ey : Frame n E,
      ex.adapted j ωg x ∧ ey.adapted j ωg y ∧ ex.Γ = chartGamma E x ∧ ey.Γ = chartGamma E y ∧
      (∀ X : V, ‖atPoint x ex X‖ = ‖X‖ ∧ inner ℝ e (atPoint x ex X) = (X i).re) ∧
      (∀ Y : V, ‖atPoint y ey Y‖ = ‖Y‖ ∧ inner ℝ e (U.symm (atPoint y ey Y)) = (Y i).re) ∧
      (∀ X Y : V, ‖atPoint x ex Y - atPoint x ex X‖ = ‖Y-X‖) ∧
      (∀ Y : V, ‖Y‖ ≤ 1 → ‖U.symm (atPoint y ey Y) - atPoint x ex Y‖ ≤ H*dist x y) ∧
      (∀ X Y, ‖raw j x X Y‖ ≤ H*‖X‖*‖Y‖) ∧
      (∀ Y, ‖Y‖ ≤ 1 → ‖U.symm (raw j y Y Y) - raw j x (U.symm Y) (U.symm Y)‖ ≤ H*dist x y)

set_option maxHeartbeats 900000 in
omit [IsRiemannianManifold I₀ M] in
theorem paired_of_aligned {i : Fin n} {H R : ℝ} (hH : 0 ≤ H)
    (hs : AlignedFrames j ωg i H R) :
    PairedFrames j ωg i (3*H+2*H^2) R := by
  intro x y hr hR U e he ht
  obtain ⟨ex,ey,hx,hy,hgx,hgy,hx',hy',hd,hc,hraw,hshift⟩ := hs x y hr hR U e he ht
  have hclose (X Y : V) (hY : ‖Y‖ ≤ 1) :
      ‖U.symm (atPoint y ey Y) - atPoint x ex X‖ ≤ ‖Y-X‖ + H*dist x y := by
    apply (norm_sub_le_norm_sub_add_norm_sub _ (atPoint x ex Y) _).trans
    rw [hd,add_comm]
    exact add_le_add le_rfl (hc Y hY)
  refine ⟨ex,ey,hx,hy,hgx,hgy,hx',hy',?_,?_⟩
  · intro X Y _ hY
    exact (hclose X Y hY).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by nlinarith) hr.le))
  intro X Y hX hY
  let u := atPoint x ex X
  let v := atPoint y ey Y
  let z := U.symm v
  have hu : ‖u‖ ≤ 1 := (hx' X).1.le.trans hX
  have hv : ‖v‖ ≤ 1 := (hy' Y).1.le.trans hY
  have hz : ‖z‖ ≤ 1 := (U.symm.norm_map v).le.trans hv
  have he₁ : atPoint x ex (ex.Z j x X) = raw j x u u := by
    unfold atPoint
    rw [Frame.vec_Z,hgx]
    rfl
  have he₂ : atPoint y ey (ey.Z j y Y) = raw j y v v := by
    unfold atPoint
    rw [Frame.vec_Z,hgy]
    rfl
  rw [← (hy' (ey.Z j y Y)).2,← (hx' (ex.Z j x X)).2,he₁,he₂,← inner_sub_right]
  apply (le_abs_self _).trans
  apply (abs_real_inner_le_norm _ _).trans
  rw [he,one_mul]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (raw j x z z) _).trans
  rw [raw_shift]
  have h₁ : ‖raw j x (z-u) z‖ ≤ H*‖z-u‖ :=
    (hraw _ _).trans (mul_le_of_le_one_right (by positivity) hz)
  have h₂ : ‖raw j x u (z-u)‖ ≤ H*‖z-u‖ :=
    (hraw _ _).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hH hu) (norm_nonneg _))
  apply (add_le_add (hshift v hv) ((norm_add_le _ _).trans (add_le_add h₁ h₂))).trans
  have hh : ‖z-u‖ ≤ ‖Y-X‖ + H*dist x y := hclose X Y hY
  linarith only [mul_le_mul_of_nonneg_left hh hH,
    mul_nonneg hH hr.le,mul_nonneg hH (norm_nonneg (Y-X)),
    mul_nonneg (sq_nonneg H) (norm_nonneg (Y-X))]

variable [CompactSpace M] [ConnectedSpace M]

theorem estimates_of_aligned_frames (hd : finrank ℝ E = 2*n)
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    {i : Fin n} {D T R : ℝ} (hT : 0 < T) (hD : 0 ≤ D) (hframe : AlignedFrames j ωg i D T)
    (hR : 0 < R) (hR' : R ≤ 1)
    {Ω : ℝ → ℝ} (hm : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hΩ : Tendsto Ω (𝓝[>] 0) (𝓝 0)) (A : ℝ) :
    (∃ H : ℝ, 0 < H ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R → ∀ x y, |φ x - φ y| ≤ H * √(dist x y)) ∧
    (DiniAt Ω R 1 → ∃ G : ℝ, 0 < G ∧ ∀ (φ F : M → ℝ) (b : ℝ), solution n hw hχ φ F b →
      (∀ x, |F x| ≤ A) → IsDataModulus F Ω R →
        (∀ x y, |φ x - φ y| ≤ G * dist x y) ∧
        ∀ x, ‖mfderiv 𝓘(ℝ,E) 𝓘(ℝ) φ x‖ ≤ G) :=
  estimates_of_paired_frames hd hj hw hχ hT (paired_of_aligned hD hframe) hR hR' hm hn hΩ A

end MAKH.TwoPoint


