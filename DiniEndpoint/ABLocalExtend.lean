module

public import DiniEndpoint.ABUnitFields
public import DiniEndpoint.ABLocalLip

/-! Extension of the three scaled matrix fields to the whole manifold.
The old-background field is compared only on its own ball. The two
correction fields vanish in the outer quarter of that ball. -/

@[expose] public section

noncomputable section
open Bundle Module Filter Topology Set Metric
open scoped Manifold ContDiff Matrix.Norms.L2Operator

namespace MAKH.ABSharp
open MAKH.AH MAKH.Intrinsic MAKH.Chart MAKH.Mollify

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 170000

variable {E V : Type*} [NormedAddCommGroup E] [NormedAddCommGroup V]
  {C ρ R T : ℝ} {f : E → V}

def unitExtension (f : E → V) (y : E) := if ‖y‖ ≤ 1 then f y else 0

theorem UnitEst.extended_bound (h : UnitEst f C) (y : E) :
    ‖unitExtension f y‖ ≤ C := by
  unfold unitExtension
  split
  · exact h.size _ ‹_›
  · rw [norm_zero]
    exact h.nonneg

theorem UnitEst.extended_lip (h : UnitEst f C)
    (hz : ∀ y, 3/4 < ‖y‖ → ‖y‖ ≤ 1 → f y = 0) (x y : E) :
    ‖unitExtension f x - unitExtension f y‖ ≤ 4*C * ‖x-y‖ := by
  have hc := h.nonneg
  have cross (a b : E) (ha : ‖a‖ ≤ 1) (hb : ¬‖b‖ ≤ 1) :
      ‖f a‖ ≤ 4*C*‖a-b‖ := by
    by_cases he : 3/4 < ‖a‖
    · rw [hz a he ha,norm_zero]
      positivity
    have hdist : 1 ≤ 4 * ‖a-b‖ := by
      have e := norm_sub_norm_le b a
      rw [norm_sub_rev] at e
      linarith only [e,he,hb]
    exact (h.size a ha).trans (by linarith only [mul_le_mul_of_nonneg_left hdist hc])
  unfold unitExtension
  split_ifs with hx hy hy
  · exact (h.lip x hx y hy).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hc]) (norm_nonneg _))
  · rw [sub_zero]
    exact cross x y hx hy
  · rw [zero_sub,norm_neg,norm_sub_rev]
    exact cross y x hy hx
  · rw [sub_zero,norm_zero]
    positivity

variable [InnerProductSpace ℝ E] {M : Type*} [MetricSpace M] [ChartedSpace E M] {o : M}

def unitCoord (o : M) (ρ : ℝ) (p : M) : E :=
  ρ⁻¹ • (chartAt E o p - chartAt E o o)

def pullUnit (o : M) (ρ : ℝ) (f : E → V) (p : M) : V := by
  classical
  exact if p ∈ (chartAt E o).source then unitExtension f (unitCoord o ρ p) else 0

theorem unitCoord_norm (hρ : 0 < ρ) (o p : M) :
    ‖unitCoord (E:=E) o ρ p‖ = dist (chartAt E o p) (chartAt E o o) / ρ := by
  rw [unitCoord,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hρ,dist_eq_norm,div_eq_inv_mul]

theorem unitCoord_dist (hρ : 0 < ρ) (o p q : M) :
    ‖unitCoord (E:=E) o ρ p - unitCoord (E:=E) o ρ q‖ =
      dist (chartAt E o p) (chartAt E o q) / ρ := by
  rw [unitCoord,unitCoord,← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,
    abs_inv,abs_of_pos hρ,dist_eq_norm,div_eq_inv_mul]

theorem unitCoord_inner (hρ : 0 < ρ) (hR : ρ ≤ R) {p : M} (hp : chartRadius E o R p < ρ) :
    p ∈ (chartAt E o).source ∧ ‖unitCoord (E:=E) o ρ p‖ ≤ 1 := by
  by_cases hs : p ∈ (chartAt E o).source
  · rw [chartRadius,ite_eq_left hs] at hp
    exact ⟨hs,(unitCoord_norm hρ o p).le.trans ((div_le_one hρ).mpr hp.le)⟩
  · rw [chartRadius,ite_eq_right hs] at hp
    exact (hp.not_ge hR).elim

theorem pullUnit_inside {p : M} (hp : p ∈ (chartAt E o).source)
    (hy : ‖unitCoord (E:=E) o ρ p‖ ≤ 1) (f : E → V) :
    pullUnit o ρ f p = f (unitCoord o ρ p) := by
  rw [pullUnit,ite_eq_left hp,unitExtension,ite_eq_left hy]

theorem pullUnit_outside (hρ : 0 < ρ)
    (hz : ∀ y, 3/4 < ‖y‖ → ‖y‖ ≤ 1 → f y = 0)
    {p : M} (hp : ρ ≤ chartRadius E o R p) : pullUnit o ρ f p = 0 := by
  by_cases hs : p ∈ (chartAt E o).source
  · rw [chartRadius,ite_eq_left hs] at hp
    rw [pullUnit,ite_eq_left hs,unitExtension]
    split
    · apply hz _ _ ‹_›
      rw [unitCoord_norm hρ]
      exact (by norm_num : (3:ℝ)/4 < 1).trans_le ((one_le_div hρ).mpr hp)
    · rfl
  · rw [pullUnit,ite_eq_right hs]

theorem UnitEst.pull_bound (h : UnitEst f C) (o : M) (ρ : ℝ) (p : M) :
    ‖pullUnit o ρ f p‖ ≤ C := by
  unfold pullUnit
  split
  · exact h.extended_bound _
  · rw [norm_zero]
    exact h.nonneg

variable [FiniteDimensional ℝ E] [CompactSpace M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem pullUnit_lip (hd : ChartDistance E M) (hf : Fits E o T) (hT : T ≤ 1) :
    ∃ D : ℝ, 1 ≤ D ∧
     (∀ (ρ : ℝ), ρ ∈ Ioc 0 T → ∀ (f : E → V) C, UnitEst f C →
       (∀ y, 3/4 < ‖y‖ → ‖y‖ ≤ 1 → f y = 0) →
       ∀ x y, ‖pullUnit o ρ f x - pullUnit o ρ f y‖ ≤ (D*C) * (dist x y / ρ)) ∧
     (∀ (ρ : ℝ), ρ ∈ Ioc 0 T → ∀ (f : E → V) C, UnitEst f C →
       ∀ x y, chartRadius E o T x < ρ → chartRadius E o T y < ρ →
       ‖pullUnit o ρ f x - pullUnit o ρ f y‖ ≤ (D*C) * (dist x y / ρ)) := by
  obtain ⟨B,hB,he⟩ := extension_lip (V:=V) hd hf
  let S := (chartAt E o).symm '' closedBall (chartAt E o o) T
  have hs : IsCompact S := (isCompact_closedBall _ _).image_of_continuousOn
    ((chartAt E o).continuousOn_symm.mono hf)
  have hs' : S ⊆ (chartAt E o).source := by
    rintro _ ⟨z,hz,rfl⟩
    exact (chartAt E o).map_target (hf hz)
  obtain ⟨A,_,ha⟩ := compact_chart_lip hd hs hs'
  let D := max 1 (max A (4*B))
  have hA : A ≤ D := le_max_of_le_right (le_max_left _ _)
  have hB' : 4*B ≤ D := le_max_of_le_right (le_max_right _ _)
  refine ⟨D,le_max_left _ _,?_,?_⟩
  · intro ρ hρ f C hc hz x y
    have hr := hρ.1
    have hC := hc.nonneg
    have h : C ≤ 4*C/ρ := by
      rw [le_div_iff₀ hr]
      exact (mul_le_of_le_one_right hC (hρ.2.trans hT)).trans (by linarith only [hC])
    have hu (z : M) : ‖pullUnit o ρ f z‖ ≤ 4*C/ρ := (hc.pull_bound _ _ _).trans h
    have ht (z : M) (hz' : z ∉ S) : pullUnit o ρ f z = 0 := by
      apply pullUnit_outside (R:=T) hr hz
      by_contra! hh
      obtain ⟨hm,_⟩ := unitCoord_inner hr hρ.2 hh
      rw [chartRadius,ite_eq_left hm] at hh
      exact hz' ⟨_,mem_closedBall.mpr (hh.le.trans hρ.2),(chartAt E o).left_inv hm⟩
    have hloc (a : M) (ha : a ∈ (chartAt E o).source) (b : M) (hb : b ∈ (chartAt E o).source) :
        dist (pullUnit o ρ f a) (pullUnit o ρ f b) ≤
          4*C/ρ * dist (chartAt E o a) (chartAt E o b) := by
      rw [dist_eq_norm,pullUnit,pullUnit,ite_eq_left ha,ite_eq_left hb]
      exact (hc.extended_lip hz _ _).trans_eq (by rw [unitCoord_dist hr];ring)
    rw [← dist_eq_norm]
    refine (he _ _ (hC.trans h) hu ht hloc x y).trans ?_
    rw [show B * (4*C/ρ) * dist x y = 4*B*C*(dist x y/ρ) by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' hC) (by positivity)
  · intro ρ hρ f C hc x y hx hy
    have hr := hρ.1
    obtain ⟨hx',h1⟩ := unitCoord_inner hr hρ.2 hx
    obtain ⟨hy',h2⟩ := unitCoord_inner hr hρ.2 hy
    rw [chartRadius,ite_eq_left hx'] at hx
    rw [chartRadius,ite_eq_left hy'] at hy
    have hxs : x ∈ S := ⟨_,mem_closedBall.mpr (hx.le.trans hρ.2),(chartAt E o).left_inv hx'⟩
    have hys : y ∈ S := ⟨_,mem_closedBall.mpr (hy.le.trans hρ.2),(chartAt E o).left_inv hy'⟩
    rw [pullUnit_inside hx' h1,pullUnit_inside hy' h2]
    refine (hc.lip _ h1 _ h2).trans ?_
    rw [unitCoord_dist hr,show D*C*(dist x y/ρ) = C*(D*dist x y/ρ) by ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      ((ha _ hxs _ hys).trans (mul_le_mul_of_nonneg_right hA dist_nonneg)) hr.le) hc.nonneg


variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  {J : EndField E M} {ωg : TwoField E M} {n : ℕ} {i₀ : Fin n}
  {u : M → ℝ} {L : ℝ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ

theorem UnitFields.extend (d : chartDiagonal J ωg u o i₀) (Ω : ℝ → ℝ) (hL : 1 ≤ L)
    (hT : T ∈ Ioc 0 1) (hf : Fits E o T) (hd : ChartDistance E M) :
    ∃ L' : ℝ, 1 ≤ L' ∧ ∀ R ∈ Ioc 0 T, ∀ ε : ℝ,
      UnitFields d Ω R ε L → Nonempty (ChartErrors d Ω R ε L') := by
  obtain ⟨D,hD,hglobal,hlocal⟩ := pullUnit_lip (V:=Mat) hd hf hT.2
  refine ⟨D*L,one_le_mul_of_one_le_of_one_le hD hL,?_⟩
  intro R hR ε p
  have hr (i : ℕ) : radius R i ∈ Ioc 0 T :=
    ⟨radius_pos hR.1 i, (radius_mem hR.1 i).2.trans hR.2⟩
  have hu (i : ℕ) {x : M} (hx : chartRadius E o R x < radius R i) :
      chartRadius E o T x < radius R i := by
    obtain ⟨hs,_⟩ := unitCoord_inner (hr i).1 (radius_mem hR.1 i).2 hx
    rw [chartRadius,ite_eq_left hs] at hx ⊢ ; exact hx
  have hD' := zero_le_one.trans hD
  have hK (i : ℕ) : D * ((L * weight Ω R ε i)*(L*(ε*Ω (radius R i)))) ≤
      (D*L*weight Ω R ε i)*(D*L*(ε*Ω (radius R i))) := by
    rw [show D*L*weight Ω R ε i*(D*L*(ε*Ω (radius R i))) =
      D * (D * ((L * weight Ω R ε i)*(L*(ε*Ω (radius R i))))) by ring]
    exact le_mul_of_one_le_left (mul_nonneg hD' (p.size i).2.2.nonneg) hD
  refine ⟨{
    H := fun i => pullUnit o (radius R i) (p.H i)
    D := fun i => pullUnit o (radius R i) (p.D i)
    K := fun i => pullUnit o (radius R i) (p.K i)
    balls := ?_
    frozen := ?_
    outside := ?_
    size := ?_
    varying := ?_
    cutoff := ?_ }⟩
  · intro i z hz W U x
    have ht := hf (closedBall_subset_closedBall (hr i).2 hz)
    have hxs : x ∈ (chartAt E o).source := (chartAt E o).map_target ht
    have he : chartAt E o x = z := (chartAt E o).right_inv ht
    let y := unitCoord (E:=E) o (radius R i) x
    have hy : ‖y‖ ≤ 1 := by
      rw [show y = _ from rfl,unitCoord_norm (hr i).1,he]
      exact (div_le_one (hr i).1).mpr (mem_closedBall.mp hz)
    have he' : chartAt E o o + radius R i • y = z := by
      unfold y unitCoord
      rw [he,smul_inv_smul₀ (hr i).1.ne',add_sub_cancel]
    have hh := p.balls i y hy
    dsimp only at hh
    rw [he'] at hh
    rw [pullUnit_inside hxs hy,pullUnit_inside hxs hy,pullUnit_inside hxs hy]
    exact hh
  · intro i x hx W
    obtain ⟨hs,hy⟩ := unitCoord_inner (hr i).1 (radius_mem hR.1 i).2
      (hx.trans_lt (half_lt_self (hr i).1))
    rw [pullUnit_inside hs hy]
    apply p.frozen
    rw [unitCoord_norm (hr i).1,div_le_iff₀ (hr i).1]
    rw [chartRadius,ite_eq_left hs] at hx
    linarith only [hx]
  · intro i x hx
    exact ⟨pullUnit_outside (hr i).1 (fun y h hy => (p.outside i y h hy).1) hx,
      pullUnit_outside (hr i).1 (fun y h hy => (p.outside i y h hy).2) hx⟩
  · intro i x
    obtain ⟨a,b,c⟩ := p.size i
    refine ⟨(a.pull_bound _ _ _).trans ?_,(b.pull_bound _ _ _).trans ?_,
      (c.pull_bound _ _ _).trans ((le_mul_of_one_le_left c.nonneg hD).trans (hK i))⟩
    · rw [mul_assoc D]
      exact le_mul_of_one_le_left a.nonneg hD
    · rw [mul_assoc D]
      exact le_mul_of_one_le_left b.nonneg hD
  · intro i x y hx hy
    have h := hlocal _ (hr i) _ _ (p.size i).1 x y (hu i hx) (hu i hy)
    rw [mul_assoc D L]
    exact h
  · intro i x y
    have h := hglobal _ (hr i) _ _ (p.size i).2.1
      (fun z ha hb => (p.outside i z ha hb).1) x y
    have h' := hglobal _ (hr i) _ _ (p.size i).2.2
      (fun z ha hb => (p.outside i z ha hb).2) x y
    refine ⟨?_,h'.trans (mul_le_mul_of_nonneg_right (hK i)
      (div_nonneg dist_nonneg (hr i).1.le))⟩
    rw [mul_assoc D L]
    exact h

end MAKH.ABSharp
