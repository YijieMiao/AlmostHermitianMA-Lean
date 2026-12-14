module

public import MAKH.MainTorusData
public import MAKH.TorusLevi
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

/-! Theorem 1.3(2) with the operator norm of the covariant real Hessian.
The columns below refer to the global orthonormal frame of the flat metric.
Each vector of this frame is a coordinate vector divided by √2. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Manifold ContDiff
namespace MAKH.Flat

variable {n : ℕ} {Ω : ℝ → ℝ} {r₀ K T : ℝ}
local notation "Iₙ" => Fin n × Bool
local notation "e₀" => EuclideanSpace.basisFun (Fin n × Bool) ℝ

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

/-- The metric Hessian in the orthonormal frame of the flat torus. -/
def torusHessianMatrix (u : Torus n → ℝ) (p : Torus n) : Matrix Iₙ Iₙ ℝ :=
  Matrix.of fun k l => Chart.realHessian (Chart.christoffel (fun _ => dot n) 0)
    (inChart u p) 0 (unitAxis k) (unitAxis l)

/-- Use the Euclidean operator norm on the frame coefficients. -/
def torusOperatorSize (u : Torus n → ℝ) (p : Torus n) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (torusHessianMatrix u p)‖

def torusOperatorSup (u : Torus n → ℝ) : ℝ :=
  sSup (range (torusOperatorSize u))

/-- Columnwise Cauchy--Schwarz and the bound on each unit column give
the two inequalities of Section 5.1, with the factor √(2n). -/
theorem torus_operator_pointwise (u : Torus n → ℝ) (p : Torus n) :
    torusOperatorSize u p ≤ hessSize (Hess (inChart u p) 0) ∧
    hessSize (Hess (inChart u p) 0) ≤ √(2 * (n : ℝ)) * torusOperatorSize u p := by
  let A := torusHessianMatrix u p
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hs : hessSize (Hess (inChart u p) 0) = √(∑ k, ‖L (e₀ k)‖ ^ 2) := by
    rw [hess_orthonormal, Finset.sum_comm]
    apply congrArg Real.sqrt
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    have he : (L (e₀ k)).ofLp = A.col k := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) A (e₀ k)).ofLp = A.col k
      rw [Matrix.ofLp_toEuclideanCLM, EuclideanSpace.basisFun_apply,
        PiLp.ofLp_single, Matrix.mulVec_single_one]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact congrArg (fun t : ℝ => t ^ 2) (congrFun he l).symm
  rw [hs]
  constructor
  · refine L.opNorm_le_bound (Real.sqrt_nonneg _) fun x => ?_
    have hx : ∑ k, x k • L (e₀ k) = L x := by
      simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr] using
        congrArg L ((e₀).sum_repr x)
    calc
      ‖L x‖ = ‖∑ k, x k • L (e₀ k)‖ := congrArg norm hx.symm
      _ ≤ ∑ k, ‖x k‖ * ‖L (e₀ k)‖ := by
        simpa only [norm_smul] using norm_sum_le Finset.univ (fun k => x k • L (e₀ k))
      _ ≤ √(∑ k, ‖x k‖ ^ 2) * √(∑ k, ‖L (e₀ k)‖ ^ 2) :=
        Real.sum_mul_le_sqrt_mul_sqrt _ (fun k => ‖x k‖) (fun k => ‖L (e₀ k)‖)
      _ = _ := by rw [← EuclideanSpace.norm_eq x, mul_comm]
  · calc
      √(∑ k, ‖L (e₀ k)‖ ^ 2) ≤ √(∑ _k : Iₙ, ‖L‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        refine Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
        simpa only [(e₀).norm_eq_one, mul_one] using L.le_opNorm (e₀ k)
      _ = √(2 * (n : ℝ)) * ‖L‖ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg L)]
        simp [Fintype.card_prod, mul_comm]

/-- Smoothness ensures that both real suprema are over bounded sets. -/
theorem torus_operator_bounds {u : Torus n → ℝ}
    (hu : ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ u) :
    torusOperatorSup u ≤ hessSup u ∧ hessSup u ≤ √(2 * (n : ℝ)) * torusOperatorSup u := by
  have h (p : Torus n) : torusOperatorSize u p ≤ hessSup u :=
    (torus_operator_pointwise u p).1.trans (le_csSup (hess_bdd hu) (mem_range_self p))
  have hb : BddAbove (range (torusOperatorSize u)) := by
    refine ⟨hessSup u, ?_⟩
    rintro _ ⟨p,rfl⟩
    exact h p
  unfold torusOperatorSup hessSup
  refine ⟨csSup_le (range_nonempty _) ?_,csSup_le (range_nonempty _) ?_⟩
  · rintro _ ⟨p,rfl⟩
    exact h p
  · rintro _ ⟨p,rfl⟩
    exact (torus_operator_pointwise u p).2.trans
      (mul_le_mul_of_nonneg_left (le_csSup hb (mem_range_self p)) (Real.sqrt_nonneg _))

/-- The criterion in Theorem 1.3(2) uses the same operator norm as part (1). -/
theorem prescribed_trace_operator_iff (hn : 2 ≤ n) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hk : 0 < K) (ht : (n : ℝ) < T) :
    (∃ C : ℝ, ∀ (φ F : Torus n → ℝ) (b : ℝ),
      ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ φ →
      sSup (range φ) = 0 →
      (∀ p, exterior (omega φ p) ^ n =
        Real.exp (F p + b) • (exterior (background (n := n))) ^ n) →
      (∀ p X, X ≠ 0 → 0 < omega φ p X (complexJ n X)) →
      (∀ p, |F p| ≤ K) → (∀ p q, flatDist p q ≤ r₀ → |F p - F q| ≤ Ω (flatDist p q)) →
      (∀ p, trace (omega φ p) ≤ T) → torusOperatorSup φ ≤ C) ↔
    IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀) := by
  rw [← prescribed_trace_no_data_smooth_iff hn hr hm hq hz hk ht]
  constructor
  · rintro ⟨C,hC⟩
    refine ⟨√(2 * (n : ℝ)) * C, ?_⟩
    intro φ F b hφ h0 he hp hf hΩ htr
    exact (torus_operator_bounds hφ).2.trans (mul_le_mul_of_nonneg_left
      (hC φ F b hφ h0 he hp hf hΩ htr) (Real.sqrt_nonneg _))
  · rintro ⟨C,hC⟩
    refine ⟨C, ?_⟩
    intro φ F b hφ h0 he hp hf hΩ htr
    exact (torus_operator_bounds hφ).1.trans (hC φ F b hφ h0 he hp hf hΩ htr)

/-- The same sequence retains all form, data, trace and gradient bounds. -/
theorem torus_controlled_operator (hn : 2 ≤ n) (hr : 0 < r₀)
    (hm : MonotoneOn Ω (Icc 0 r₀)) (hq : ConcaveOn ℝ (Icc 0 r₀) Ω) (hz : Ω 0 = 0)
    (hd : ¬ IntegrableOn (fun t => Ω t / t) (Ioc 0 r₀)) (hk : 0 < K) (ht : (n : ℝ) < T) :
    ∃ (φ F : ℕ → Torus n → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ N, ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (φ N) ∧
        ContMDiff 𝓘(ℝ, Cover n) 𝓘(ℝ, ℝ) ∞ (F N) ∧ sSup (range (φ N)) = 0 ∧
        ∀ p, exterior (omega (φ N) p) ^ n =
          Real.exp (F N p + 0) • (exterior (background (n := n))) ^ n ∧
          (∀ X Y, wedgeEval ![X,Y] (exterior (omega (φ N) p)) = omega (φ N) p X Y) ∧
          (∀ X : Cover n, X ≠ 0 → 0 < omega (φ N) p X (complexJ n X)) ∧
          (∀ X : Cover n, (1/2:ℝ) * background X (complexJ n X) ≤ omega (φ N) p X (complexJ n X) ∧
            omega (φ N) p X (complexJ n X) ≤ (3/2:ℝ) * background X (complexJ n X)) ∧
          (∀ q, flatDist p q ≤ r₀ → |F N p - F N q| ≤ Ω (flatDist p q)) ∧
          |F N p| ≤ K ∧ trace (omega (φ N) p) ≤ T ∧
          |φ N p| ≤ C ∧ gradSize (φ N) p ≤ √((n : ℝ) * C ^ 2)) ∧
      Tendsto (fun N => torusOperatorSup (φ N)) atTop atTop := by
  obtain ⟨φ,F,C,hC,hφ,hdiv⟩ := torus_controlled hn hr hm hq hz hd hk ht
  refine ⟨φ,F,C,hC,hφ,Filter.tendsto_atTop.2 ?_⟩
  intro b
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < √(2 * (n : ℝ)) := by positivity
  filter_upwards [(Filter.tendsto_atTop.1 hdiv) (√(2 * (n : ℝ)) * b)] with N hN
  exact le_of_mul_le_mul_left (hN.trans (torus_operator_bounds (hφ N).1).2) hpos

end MAKH.Flat
