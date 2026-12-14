module

public import MAKH.TwoPointJets
public import MAKH.GeoPathContact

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

def atPoint (x : M) (e : Frame n E) (X : V) : TangentSpace I₀ x := e.vec X

/-- The remaining geometric task in Proposition 2.3 is independent
of φ, F, the equation, the modulus and the barrier. The two real
coordinate frames are adapted to ωg. The distance and inner products
must use its associated Riemannian metric. -/
def PairedFrames (j : EndField E M) (ωg : TwoField E M) (i : Fin n)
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
      (∀ X Y : V, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        ‖U.symm (atPoint y ey Y) - atPoint x ex X‖ ≤ ‖Y-X‖+H*dist x y) ∧
      (∀ X Y : V, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
        (ey.Z j y Y i).re - (ex.Z j x X i).re ≤ H*(dist x y+‖Y-X‖))

variable [CompactSpace M]

set_option maxHeartbeats 1500000 in
/-- Construct the two-point jet inequalities from the original wedge equation,
the metric and its Levi-Civita connection. The only extra hypothesis concerns
background frame estimates along the minimizing segments. -/
theorem provider_of_paired_frames
    (hj : IsComplexField j) (hw : IsPositiveForm j ωg) (hχ : IsPositiveForm j χ)
    {i : Fin n} {H R : ℝ} (hR : 0 < R) (hframe : PairedFrames j ωg i H R) :
    ∃ K R₀ : ℝ, 0 ≤ K ∧ 0 < R₀ ∧ ∀ r : ℝ, r ≤ R₀ → JetProvider hw hχ i K r := by
  obtain ⟨A,R₁,hA,hR₁,_,hu⟩ := uniform_contact (M:=M) (E:=E)
  let K := max (8*A) H
  have hK : 0 ≤ K := le_trans (by positivity : 0 ≤ 8*A) (le_max_left _ _)
  have hH : H ≤ K := le_max_right _ _
  refine ⟨K,min R R₁,hK,lt_min hR hR₁,?_⟩
  intro r hr φ F b hs f hf C hC S _ hS ψ hψ L hL x y hd hd' _ hmax
  have hρ := hd'.trans_le (hS.trans hr)
  obtain ⟨U,e,he,ht,hvar⟩ := hu x y hd (hρ.trans_le (min_le_right _ _))
  obtain ⟨ex,ey,hx,hy,hgx,hgy,hx',hy',hc,hz⟩ :=
    hframe x y hd (hρ.trans_le (min_le_left _ _)) U e he ht
  obtain ⟨hψ',hψp,hp,hp'⟩ := hψ _ ⟨hd,hd'⟩
  obtain ⟨hl,hl'⟩ := rate_bounds hK (hC x).1 (hC x).2
  let D := L * weight K φ x * ψ (dist x y)
  have hD : 0 < D := mul_pos (mul_pos hL (Real.exp_pos _)) hψp
  have hl₀ := (threshold_pos hK).trans_le hl
  have hZ (X Y : V) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
      (ey.Z j y Y i).re - (ex.Z j x X i).re ≤ K*(dist x y+‖Y-X‖) :=
    (hz X Y hX hY).trans (mul_le_mul_of_nonneg_right hH (by positivity))
  have step := contact_of_variation (b:=strength K) (q:=Q ψ (dist x y)) hj hs hf hx hy
    hd hD hl₀ hp hp' hA.le (le_max_left _ _) hZ
  suffices hh : ∃ U W : Matrix (Fin n) (Fin n) ℂ, U.PosDef ∧ W.PosDef ∧
      U.det.re = f x ∧ W.det.re = f y ∧
      Contact i U W K (dist x y) (P ψ (dist x y)) (Q ψ (dist x y))
        (1-(1+rate K (φ x)*D)⁻¹) (strength K) (rate K (φ x)) (1+rate K (φ x)*D)
        ((dist x y)^2/D) by
    obtain ⟨A,B,hA',hB',ha,hb,hc'⟩ := hh
    exact ⟨A,B,rate K (φ x),hA',hB',ha,hb,hl,hl',hc'⟩
  apply step
  intro X Y
  have hv := hvar φ (Φ K) ψ (b:=strength K) (l:=rate K (φ x)) (D:=D) (q:=Q ψ (dist x y))
    hs.1 hd' hL.le ((Φ_smooth K).contDiffAt.of_le (by simp)) hψ'
    (by rw [Φ_deriv]) (Φ_second K _) rfl rfl hp hψp rfl hmax
    (atPoint x ex X) (U.symm (atPoint y ey Y))
  dsimp only at hv ⊢
  rw [U.apply_symm_apply,(hx' X).2,(hy' Y).2,U.symm.norm_map,(hx' X).1,(hy' Y).1] at hv
  refine ⟨hv.1,?_⟩
  intro hX hY
  refine ⟨_,norm_nonneg _,(hc X Y hX hY).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hH hd.le)),?_⟩
  rw [Frame.H,Frame.H,hgx,hgy]
  exact hv.2

end MAKH.TwoPoint
