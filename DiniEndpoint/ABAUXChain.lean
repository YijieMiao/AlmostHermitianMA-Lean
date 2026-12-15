module
public import DiniEndpoint.ABAUXSolve

/-!
# Dyadic resolvents for actual smooth data

The index j counts completed elliptic steps. At j=0 the potential is the
original solution. Only the scales indexed by 1 through N appear in the PDE.
-/
@[expose] public section
noncomputable section
open Bundle Set Module Filter Topology
open scoped Manifold ContDiff
namespace MAKH.AB.Auxiliary
open AH CTW Chart Intrinsic TwoPoint ABDyadic

def time (T : ℝ) (N j : ℕ) := T*(1/2:ℝ)^(N-j)

variable {T R C : ℝ} {N : ℕ} {Ω : ℝ → ℝ}

theorem time_pos (hT : 0 < T) (N j : ℕ) : 0 < time T N j := by unfold time; positivity

theorem time_le (hT : 0 < T) (N j : ℕ) : time T N j ≤ T :=
  mul_le_of_le_one_right hT.le (pow_le_one₀ (by norm_num) (by norm_num))

theorem time_double {j : ℕ} (hj : j < N) : time T N (j+1) = 2*time T N j := by
  unfold time
  rw [show N-j = N-(j+1)+1 by omega,pow_succ]
  ring

theorem time_first (T : ℝ) : Tendsto (fun N => time T N 1) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have hn : Tendsto (fun N : ℕ => N-1) atTop atTop := by
    exact tendsto_atTop.2 (fun b => (eventually_ge_atTop (b+1)).mono fun _ h => by omega)
  simpa [time,Function.comp_def] using (h.comp hn).const_mul T

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
  [CompactSpace M] [ConnectedSpace M]
  {n : ℕ} {J : EndField E M} {ωg : TwoField E M}
  {u F : M → ℝ} {f : ℝ → M → ℝ} {V : ℕ → M → ℝ}
local notation "I₀" => 𝓘(ℝ,E)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 170000

structure Chain (n : ℕ) (hw : IsPositiveForm J ωg) (u : M → ℝ)
    (f : ℝ → M → ℝ) (T : ℝ) (N : ℕ) (V : ℕ → M → ℝ) : Prop where
  initial : V 0 = u
  smooth : ∀ j, ContMDiff I₀ 𝓘(ℝ) ∞ (V j)
  step : ∀ j, j < N → LogVolume n hw (V (j+1))
    (fun x => f (time T N (j+1)) x+(V (j+1) x-V j x)/time T N (j+1))

variable {hw : IsPositiveForm J ωg}

theorem chain_exists [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) M]
    (hd : finrank ℝ E = 2*n) (hn : 0 < n) (hJ : IsComplexField J)
    (hw : IsPositiveForm J ωg)
    (hg : ∀ p (X Y : TangentSpace I₀ p), ωg p X (J p Y) = inner ℝ X Y)
    (hT : 0 < T) (hu : ContMDiff I₀ 𝓘(ℝ) ∞ u)
    (hf : ∀ t ∈ Ioc 0 T, ContMDiff I₀ 𝓘(ℝ) ∞ (f t)) (N : ℕ) :
    ∃ V, Chain n hw u f T N V := by
  have iter (j : ℕ) (w : C^∞⟮I₀,M; ℝ⟯) :
      ∃ v : C^∞⟮I₀,M; ℝ⟯, LogVolume n hw v
      (fun x => f (time T N (j+1)) x+(v x-w x)/time T N (j+1)) := by
    obtain ⟨v,hv⟩ := (resolvent hd hn hJ hw hg (time_pos hT N (j+1))
      (hf _ ⟨time_pos hT _ _,time_le hT _ _⟩) w.contMDiff).exists
    exact ⟨⟨v,hv.1⟩,hv⟩
  choose nextStep hnext using iter
  let U : ℕ → C^∞⟮I₀,M; ℝ⟯ := Nat.rec ⟨u,hu⟩ nextStep
  exact ⟨fun j => U j,rfl,fun j => (U j).contMDiff,fun j _ => hnext j (U j)⟩

theorem Chain.near (h : Chain n hw u f T N V)
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : LogVolume n hw u F) (hT : 0 < T) (hR : 0 < R) (hle : T ≤ R^2)
    (hm : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hC : 0 ≤ C) (hf : ∀ t ∈ Ioc 0 T, ∀ x, |f t x-F x| ≤ C*mu Ω t) :
    ∀ j ≤ N, ∀ x, |V j x-u x| ≤ 2*C*time T N j*mu Ω (time T N j) := by
  have hrs (j : ℕ) : time T N j ∈ Ioc 0 (R^2) :=
    ⟨time_pos hT _ _,(time_le hT _ _).trans hle⟩
  intro j
  induction j with
  | zero =>
    intro _ x
    rw [h.initial,sub_self,abs_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC) (hrs _).1.le)
      (mu_pos hR hn (hrs _)).le
  | succ j ih =>
    intro hj x
    have hlt : j < N := hj
    have hle' : time T N j ≤ time T N (j+1) := by
      rw [time_double hlt]
      linarith only [(hrs j).1]
    have hμ := mu_mono hR hm (hrs j) (hrs (j+1)) hle'
    have hp (y) : |V j y-u y| ≤ time T N (j+1)*(C*mu Ω (time T N (j+1))) := by
      refine (ih hlt.le y).trans ?_
      refine (mul_le_mul_of_nonneg_left hμ
        (mul_nonneg (mul_nonneg zero_le_two hC) (hrs j).1.le)).trans_eq ?_
      rw [time_double hlt]
      ring
    exact (one_step hd hJ (hrs (j+1)).1 (h.step j hlt) hu
      (hf _ ⟨time_pos hT _ _,time_le hT _ _⟩) hp x).trans_eq (by ring)

/-- Uniform convergence of the first corrected potential as the number
of scales increases, for a fixed smooth input solution. -/
theorem first_uniform {W : ℕ → ℕ → M → ℝ}
    (h : ∀ N, Chain n hw u f T N (W N))
    (hd : finrank ℝ E = 2*n) (hJ : IsComplexField J)
    (hu : LogVolume n hw u F) (hT : 0 < T) (hR : 0 < R) (hle : T ≤ R^2)
    (hm : MonotoneOn Ω (Ioc 0 R)) (hn : ∀ t ∈ Ioc 0 R, 0 ≤ Ω t)
    (hC : 0 ≤ C) (hf : ∀ t ∈ Ioc 0 T, ∀ x, |f t x-F x| ≤ C*mu Ω t) :
    TendstoUniformly (fun N => W N 1) u atTop := by
  have ht : Tendsto (fun N => 2*C*time T N 1*mu Ω T) atTop (𝓝 0) :=
    by simpa using ((time_first T).const_mul (2*C)).mul_const (mu Ω T)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_ge_atTop 1,ht.eventually (gt_mem_nhds hε)] with N hN he x
  rw [dist_comm,Real.dist_eq]
  exact (((h N).near hd hJ hu hT hR hle hm hn hC hf 1 hN x).trans
    (mul_le_mul_of_nonneg_left (mu_mono hR hm ⟨time_pos hT _ _,(time_le hT _ _).trans hle⟩
      ⟨hT,hle⟩ (time_le hT _ _)) (mul_nonneg (mul_nonneg zero_le_two hC)
        (time_pos hT _ _).le))).trans_lt he

end MAKH.AB.Auxiliary
