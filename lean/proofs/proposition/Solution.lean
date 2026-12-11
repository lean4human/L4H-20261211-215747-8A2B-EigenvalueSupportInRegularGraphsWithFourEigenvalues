import Target

def SpectralExample.adj : Fin 7 → Fin 7 → Bool :=
  ![![false, true, true, false, false, false, false],
    ![true, false, true, false, false, false, false],
    ![true, true, false, false, false, false, false],
    ![false, false, false, false, true, false, true],
    ![false, false, false, true, false, true, false],
    ![false, false, false, false, true, false, true],
    ![false, false, false, true, false, true, false]]

def SpectralExample.graph : SimpleGraph (Fin 7) where
  Adj i j := SpectralExample.adj i j = true
  symm := ⟨by intro i j; fin_cases i <;> fin_cases j <;> decide⟩
  loopless := ⟨by intro i; fin_cases i <;> decide⟩

instance SpectralExample.graphDecidable : DecidableRel SpectralExample.graph.Adj :=
  fun i j => inferInstanceAs (Decidable (SpectralExample.adj i j = true))

theorem SpectralExample.regular : SpectralExample.graph.IsRegularOfDegree 2 := by
  intro i
  fin_cases i <;> decide

def SpectralExample.A : Matrix (Fin 7) (Fin 7) ℝ := SpectralExample.graph.adjMatrix ℝ

theorem SpectralExample.mulVec (v : Fin 7 → ℝ) :
    SpectralExample.A.mulVec v =
      ![v 1 + v 2, v 0 + v 2, v 0 + v 1, v 4 + v 6, v 3 + v 5, v 4 + v 6, v 3 + v 5] := by
  ext i
  fin_cases i <;>
    norm_num [SpectralExample.A, SpectralExample.graph, SpectralExample.adj,
      SimpleGraph.adjMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

def SpectralExample.eigenvalues (M : Matrix (Fin 7) (Fin 7) ℝ) : Set ℝ :=
  {a | ∃ v : Fin 7 → ℝ, v ≠ 0 ∧ M.mulVec v = a • v}

theorem SpectralExample.coordinates {a : ℝ} {v : Fin 7 → ℝ}
    (h : SpectralExample.A.mulVec v = a • v) :
    v 1 + v 2 = a * v 0 ∧ v 0 + v 2 = a * v 1 ∧ v 0 + v 1 = a * v 2 ∧
    v 4 + v 6 = a * v 3 ∧ v 3 + v 5 = a * v 4 ∧
    v 4 + v 6 = a * v 5 ∧ v 3 + v 5 = a * v 6 := by
  rw [SpectralExample.mulVec] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using congrFun h (0 : Fin 7)
  · simpa using congrFun h (1 : Fin 7)
  · simpa using congrFun h (2 : Fin 7)
  · simpa using congrFun h (3 : Fin 7)
  · simpa using congrFun h (4 : Fin 7)
  · simpa using congrFun h (5 : Fin 7)
  · simpa using congrFun h (6 : Fin 7)

theorem SpectralExample.eigenvalueList :
    SpectralExample.eigenvalues SpectralExample.A = ({2, -1, -2, 0} : Set ℝ) := by
  ext a
  change (∃ v : Fin 7 → ℝ, v ≠ 0 ∧ SpectralExample.A.mulVec v = a • v) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨v, nonzero, equation⟩
    by_cases two : a = 2
    · exact Or.inl two
    by_cases negOne : a = -1
    · exact Or.inr (Or.inl negOne)
    by_cases negTwo : a = -2
    · exact Or.inr (Or.inr (Or.inl negTwo))
    by_cases zero : a = 0
    · exact Or.inr (Or.inr (Or.inr zero))
    exfalso
    obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := SpectralExample.coordinates equation
    have triFactor : a - 2 ≠ 0 := sub_ne_zero.mpr two
    have triSum : v 0 + v 1 + v 2 = 0 := by
      apply (mul_eq_zero.mp (show (a - 2) * (v 0 + v 1 + v 2) = 0 by
        linear_combination -e0 - e1 - e2)).resolve_left triFactor
    have triVertexFactor : a + 1 ≠ 0 := by
      intro h
      apply negOne
      linear_combination h
    have v0 : v 0 = 0 := (mul_eq_zero.mp (show (a + 1) * v 0 = 0 by
      linear_combination triSum - e0)).resolve_left triVertexFactor
    have v1 : v 1 = 0 := (mul_eq_zero.mp (show (a + 1) * v 1 = 0 by
      linear_combination triSum - e1)).resolve_left triVertexFactor
    have v2 : v 2 = 0 := (mul_eq_zero.mp (show (a + 1) * v 2 = 0 by
      linear_combination triSum - e2)).resolve_left triVertexFactor
    have squareFactor : a * a - 4 ≠ 0 := by
      intro h
      have prod : (a - 2) * (a + 2) = 0 := by linear_combination h
      have eq := (mul_eq_zero.mp prod).resolve_left triFactor
      apply negTwo
      linear_combination eq
    have leftSum : v 3 + v 5 = 0 :=
      (mul_eq_zero.mp (show (a * a - 4) * (v 3 + v 5) = 0 by
        linear_combination -a * e3 - a * e5 - 2 * e4 - 2 * e6)).resolve_left squareFactor
    have rightSum : v 4 + v 6 = 0 := by
      linear_combination (e3 + e5 + a * leftSum) / 2
    have v3 : v 3 = 0 := (mul_eq_zero.mp (show a * v 3 = 0 by
      linear_combination rightSum - e3)).resolve_left zero
    have v4 : v 4 = 0 := (mul_eq_zero.mp (show a * v 4 = 0 by
      linear_combination leftSum - e4)).resolve_left zero
    have v5 : v 5 = 0 := (mul_eq_zero.mp (show a * v 5 = 0 by
      linear_combination rightSum - e5)).resolve_left zero
    have v6 : v 6 = 0 := (mul_eq_zero.mp (show a * v 6 = 0 by
      linear_combination leftSum - e6)).resolve_left zero
    apply nonzero
    funext i
    fin_cases i <;> assumption
  · rintro (rfl | rfl | rfl | rfl)
    · refine ⟨![1, 1, 1, 0, 0, 0, 0], ?_, ?_⟩
      · intro h
        have := congrFun h (0 : Fin 7)
        norm_num at this
      · rw [SpectralExample.mulVec]
        funext i
        fin_cases i <;> norm_num
    · refine ⟨![1, -1, 0, 0, 0, 0, 0], ?_, ?_⟩
      · intro h
        have := congrFun h (0 : Fin 7)
        norm_num at this
      · rw [SpectralExample.mulVec]
        funext i
        fin_cases i <;> norm_num
    · refine ⟨![0, 0, 0, 1, -1, 1, -1], ?_, ?_⟩
      · intro h
        have := congrFun h (3 : Fin 7)
        norm_num at this
      · rw [SpectralExample.mulVec]
        funext i
        fin_cases i <;> norm_num
    · refine ⟨![0, 0, 0, 1, 0, -1, 0], ?_, ?_⟩
      · intro h
        have := congrFun h (3 : Fin 7)
        norm_num at this
      · rw [SpectralExample.mulVec]
        funext i
        fin_cases i <;> norm_num

theorem SpectralExample.eigenvalueCount :
    (SpectralExample.eigenvalues SpectralExample.A).ncard = 4 := by
  rw [SpectralExample.eigenvalueList]
  norm_num [Set.ncard_insert_of_notMem]

noncomputable def SpectralExample.P : Matrix (Fin 7) (Fin 7) ℝ :=
  (2 : ℝ)⁻¹ • SpectralExample.A

theorem SpectralExample.eigenvalueMinusOne : (-1 : ℝ) ∈ SpectralExample.eigenvalues
    SpectralExample.P := by
  have negativeTwo : (-2 : ℝ) ∈ SpectralExample.eigenvalues SpectralExample.A := by
    rw [SpectralExample.eigenvalueList]
    simp
  obtain ⟨v, nonzero, h⟩ := negativeTwo
  refine ⟨v, nonzero, ?_⟩
  rw [SpectralExample.P, Matrix.smul_mulVec, h, smul_smul]
  norm_num

theorem SpectralExample.zeroAtTriangleVertex {v : Fin 7 → ℝ}
    (h : SpectralExample.P.mulVec v = (-1 : ℝ) • v) : v 0 = 0 := by
  rw [SpectralExample.P, Matrix.smul_mulVec] at h
  have adjacencyEigenvector : SpectralExample.A.mulVec v = (-2 : ℝ) • v := by
    funext i
    have coordinate := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at coordinate ⊢
    linear_combination 2 * coordinate
  obtain ⟨e0, e1, e2, _, _, _, _⟩ := SpectralExample.coordinates adjacencyEigenvector
  linear_combination (3 * e0 - e1 - e2) / 4

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro universal
  have support := @universal 7 2 SpectralExample.graph SpectralExample.graphDecidable
    (by decide) SpectralExample.regular SpectralExample.eigenvalueCount 0
  change {a : ℝ | ∃ v : Fin 7 → ℝ, (v ≠ 0 ∧
    SpectralExample.P.mulVec v = a • v) ∧ v 0 ≠ 0} =
      SpectralExample.eigenvalues SpectralExample.P at support
  have present := SpectralExample.eigenvalueMinusOne
  rw [← support] at present
  obtain ⟨v, ⟨_, h⟩, nonzero⟩ := present
  exact nonzero (SpectralExample.zeroAtTriangleVertex h)
