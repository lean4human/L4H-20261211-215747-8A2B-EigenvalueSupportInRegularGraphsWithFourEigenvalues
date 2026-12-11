import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let A := G.adjMatrix ℝ
    let P : Matrix (Fin n) (Fin n) ℝ := (k : ℝ)⁻¹ • A
    let isEigenvector (M : Matrix (Fin n) (Fin n) ℝ)
        (eigenvalue : ℝ) (vector : Fin n → ℝ) : Prop :=
      vector ≠ 0 ∧ M.mulVec vector = eigenvalue • vector
    let eigenvalues (M : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
      {eigenvalue | ∃ vector : Fin n → ℝ, isEigenvector M eigenvalue vector}
    0 < k → G.IsRegularOfDegree k → (eigenvalues A).ncard = 4 →
      ∀ x : Fin n,
        {eigenvalue : ℝ | ∃ vector : Fin n → ℝ,
          isEigenvector P eigenvalue vector ∧ vector x ≠ 0} = eigenvalues P
