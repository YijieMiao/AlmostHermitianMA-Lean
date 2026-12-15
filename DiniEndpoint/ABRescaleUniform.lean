module

public import DiniEndpoint.ABRescaleProfiles
public import DiniEndpoint.ABUnitFields

/-! The geometric construction of all three matrix fields and their
uniform estimates. Constants are chosen before the modulus and radii. -/

@[expose] public section
noncomputable section
open Matrix Set Module Bundle Metric Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff Manifold
namespace MAKH.ABSharp
open MAKH.Frozen MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Strong MAKH.CTW
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

private theorem combine_previous {A V V₀ F F₀ G G₀ W B : Mat} {a b : ℝ}
    (h : A = V + (a • F + b • G)) (h₀ : V₀ + (a • F₀ + b • G₀) = B)
    (hw : W * B * W = 1) :
    W * A * W = 1 + W * (V - V₀ + (a • (F-F₀) + b • (G-G₀))) * W := by
  rw [← hw,← add_mul,← mul_add,← h₀,h,smul_sub,smul_sub]
  congr 2
  abel

private theorem combine_next {A A' P P₀ Q Q₀ W H : Mat} {a b : ℝ}
    (h : A' = A + (a • P + b • Q)) (hp : W * A * W = 1 + H) :
    W * A' * W = 1 + H + W * (a • P₀ + b • Q₀) * W +
      W * (a • (P-P₀) + b • (Q-Q₀)) * W := by
  rw [← hp,← add_mul,← add_mul,← mul_add,← mul_add,h,smul_sub,smul_sub]
  congr 2
  abel

variable [FiniteDimensional ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg χ : TwoField E M} {i₀ : Fin n}
  {hw : IsPositiveForm J ωg} {hχ : IsPositiveForm J χ}
  {o : M} {u F : M → ℝ} {b : ℝ}

theorem uniform_fields (d : chartDiagonal J ωg u o i₀) (hn : 2 ≤ n) (hJ : IsComplexField J)
    (hu : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ) ∞ u) (hs : solution n hw hχ u F b)
    {R₀ : ℝ} (hr : 0 < R₀) (hf : Fits E o R₀) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ Ω : ℝ → ℝ, ∀ R ε : ℝ, R ∈ Ioc 0 R₀ →
      (∀ i, ε * Ω (radius R i) ∈ Icc 0 1) → Nonempty (UnitFields d Ω R ε L) := by
  let V := baseAt d
  let X := act d d.firstPart
  let Y := act d d.lastPart
  let P := actCut d d.firstPart
  let Q := actCut d d.lastPart
  obtain ⟨c₁,h₁,_,hv⟩ := profile_bounds (f:=V) hr (base_smooth d hJ hu hs hf)
  obtain ⟨c₂,h₂,_,hx⟩ := profile_bounds (f:=X) hr (act_smooth d hJ hf d.first_smooth)
  obtain ⟨c₃,h₃,_,hy⟩ := profile_bounds (f:=Y) hr (act_smooth d hJ hf d.last_smooth)
  obtain ⟨c₄,h₄,hp₀,hp⟩ := profile_bounds (f:=P) hr (act_smooth d hJ hf
    ((unitBump E).contDiff.mul d.first_smooth))
  obtain ⟨c₅,h₅,hq₀,hq⟩ := profile_bounds (f:=Q) hr (act_smooth d hJ hf
    ((unitBump E).contDiff.mul d.last_smooth))
  let C := c₁+c₂+c₃+c₄+c₅
  have hc : 1 ≤ C := by unfold C; linarith
  refine ⟨10*C,by linarith,?_⟩
  intro Ω R ε hR hd
  have hfit : Fits E o R := (closedBall_subset_closedBall hR.2).trans hf
  let L := stretch n Ω R ε
  let T := shrink n Ω R ε
  let W := fun i => rescaling i₀ (mass Ω R ε i)
  let Δ := fun (G : ℝ × E → Mat) (i : ℕ) (y : E) => G (radius R i,y) - G (0,y)
  let H := fun (i : ℕ) (y : E) => W i *
    (Δ V i y + ((L i-L 0) • Δ X i y + (T i-T 0) • Δ Y i y)) * W i
  let D := fun (i : ℕ) (y : E) => W i *
    ((L (i+1)-L i) • P (0,y) + (T (i+1)-T i) • Q (0,y)) * W i
  let K := fun (i : ℕ) (y : E) => W i *
    ((L (i+1)-L i) • Δ P i y + (T (i+1)-T i) • Δ Q i y) * W i
  refine ⟨H,D,K,?_,?_,?_,?_⟩
  · intro i y hnorm Wi U z
    obtain ⟨ha,hb⟩ := pair_formula d hJ hu hR.1 hfit L T i hnorm
    have h₀ := frozen_base d hJ hw hu hR.1 hfit Ω ε i y
    have hmass := zero_lt_one.trans_le (mass_interval hd i).1
    have hw₀ : W i * stretched i₀ (mass Ω R ε i) (fun _ => 1) * W i = 1 :=
      (rescaling_cancel i₀ hmass _).trans diagonal_one
    have hprev : Wi * chartMatrix J ωg o d.v (U i) z * Wi = 1 + H i y :=
      combine_previous ha h₀ hw₀
    exact ⟨hprev,combine_next hb hprev⟩
  · intro i y hy' Wi
    have hstep := frozen_step d hJ hw hu hR.1 hfit Ω ε i hy'
    exact congrArg (fun B => Wi * B * Wi) hstep
  · intro i y hlarge _
    have hzero (s : ℝ) : P (s,y) = 0 ∧ Q (s,y) = 0 :=
      ⟨response_cut_zero _ _ _ _ s hlarge,response_cut_zero _ _ _ _ s hlarge⟩
    simp only [K,D,Δ,(hzero _).1,(hzero _).2,sub_zero,smul_zero,add_zero,mul_zero,zero_mul,
      and_self]
  · intro i
    have hr' : radius R i ∈ Icc 0 R₀ :=
      ⟨(radius_pos hR.1 i).le,(radius_mem hR.1 i).2.trans hR.2⟩
    have hmono {A : E → Mat} {a : ℝ} (h : UnitEst A (a*radius R i)) (ha : a ≤ C) :
        UnitEst A (C*radius R i) := h.mono (mul_le_mul_of_nonneg_right ha hr'.1)
    exact profile_matrix_bounds i₀ Ω R ε C hc hn hR.1 hd i
      (Δ V i) (Δ X i) (Δ Y i) (Δ P i) (Δ Q i) (fun y => P (0,y)) (fun y => Q (0,y))
      (hmono (hv _ hr') (by unfold C; linarith))
      (hmono (hx _ hr') (by unfold C; linarith))
      (hmono (hy _ hr') (by unfold C; linarith))
      (hmono (hp _ hr') (by unfold C; linarith))
      (hmono (hq _ hr') (by unfold C; linarith))
      (hp₀.mono (by unfold C; linarith)) (hq₀.mono (by unfold C; linarith))

end MAKH.ABSharp
