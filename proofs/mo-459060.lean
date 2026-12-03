import OMAStatements.S_mo_459060

/-!
Proof of `mo-459060` (MathOverflow 459060):
* `Question1`: On `n = 3` vertices with a single unit-weight edge `(0, 1)` (and vertex `2` isolated),
  the Laplacian quadratic form satisfies `xᵀ L x = (x₀ - x₁)² ≤ 2 ‖x‖²` with equality at
  `(1, -1, 0)`, giving `eigenvalueBound w = 3 * 2 = 6`. Meanwhile every SDP-feasible matrix `X ⪰ 0`
  with unit diagonal satisfies `0 ≤ (1, 1, 0)ᵀ X (1, 1, 0) = 2 + X₀₁ + X₁₀`, attained by
  `v vᵀ` for `v = (1, -1, 1)`, giving `sdpBound w = 2 - (-2) = 4 ≠ 6`.
* `¬ Question2`: On the unweighted complete graph `K_{m+m}` (`m ≥ 1`), the Laplacian satisfies
  `(L u)_i = 2 m u_i - ∑_j u_j`, so its largest eigenvalue is `2 m` and
  `v = (2m - 1, -1, ..., -1)` is a zero-free dominant eigenvector. Rounding `v` by signs gives a cut
  of value `4(2m - 1) = 8m - 4`, whereas a balanced `m`-vs-`m` cut has value `4m²`. Choosing `m`
  with `α * m > 2` refutes any constant approximation ratio `α > 0`.
-/

-- Problem: Max-cut from Laplacian
-- Credit: @ohaventura

open Matrix OMA.S_mo_459060

namespace OMA.S_mo_459060_Proof

private def w1 : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0

private lemma w1_isWeightedGraph : IsWeightedGraph w1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [w1]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [w1]
  · intro i; fin_cases i <;> simp [w1]

private lemma w1_quad_eq (x : Fin 3 → ℝ) :
    x ⬝ᵥ (laplacian w1 *ᵥ x) = (x 0 - x 1) ^ 2 := by
  simp only [dotProduct, mulVec, laplacian, Matrix.sub_apply, Matrix.diagonal_apply,
    Fin.sum_univ_three, w1]
  simp
  ring

private lemma w1_dot_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hsum : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  rw [hsum]
  by_contra hle
  push Not at hle
  have h0 : x 0 = 0 := by nlinarith
  have h1 : x 1 = 0 := by nlinarith
  have h2 : x 2 = 0 := by nlinarith
  apply hx
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma w1_eigenvalueBound : eigenvalueBound w1 = 6 := by
  unfold eigenvalueBound
  have hsup :
      sSup ((fun x : Fin 3 → ℝ => (x ⬝ᵥ (laplacian w1 *ᵥ x)) / (x ⬝ᵥ x)) '' {x | x ≠ 0}) = 2 := by
    apply IsGreatest.csSup_eq
    refine ⟨?_, ?_⟩
    · let x0 : Fin 3 → ℝ := fun i => if i = 0 then 1 else if i = 1 then -1 else 0
      refine ⟨x0, ?_, ?_⟩
      · intro h
        have h0 := congrFun h 0
        simp [x0] at h0
      · dsimp only
        rw [w1_quad_eq]
        simp [dotProduct, Fin.sum_univ_three, x0]
        norm_num
    · rintro _ ⟨x, hx, rfl⟩
      have hpos : 0 < x ⬝ᵥ x := w1_dot_pos hx
      rw [div_le_iff₀ hpos, w1_quad_eq]
      have hdot : x ⬝ᵥ x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        simp only [dotProduct, Fin.sum_univ_three]
        ring
      rw [hdot]
      nlinarith [sq_nonneg (x 0 + x 1), sq_nonneg (x 2)]
  rw [hsup]
  norm_num

private lemma w1_sum : ∑ i : Fin 3, ∑ j : Fin 3, w1 i j = 2 := by
  simp only [Fin.sum_univ_three, w1]
  simp
  norm_num

private lemma w1_inner_eq (X : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3, w1 i j * X i j = X 0 1 + X 1 0 := by
  simp [Fin.sum_univ_three, w1]

private def v1 : Fin 3 → ℝ := fun i => if i = 1 then -1 else 1

private def X1 : Matrix (Fin 3) (Fin 3) ℝ := fun i j => v1 i * v1 j

private lemma X1_posSemidef : X1.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, X1]
    ring
  · intro x
    have hval : star x ⬝ᵥ (X1 *ᵥ x) = (x 0 - x 1 + x 2) ^ 2 := by
      simp [dotProduct, mulVec, X1, v1, Fin.sum_univ_three]
      ring
    rw [hval]
    exact sq_nonneg _

private lemma w1_sdpBound : sdpBound w1 = 4 := by
  unfold sdpBound
  rw [w1_sum]
  have hinf :
      sInf ((fun X : Matrix (Fin 3) (Fin 3) ℝ => ∑ i, ∑ j, w1 i j * X i j) ''
        {X | (∀ i, X i i = 1) ∧ X.PosSemidef}) = -2 := by
    apply IsLeast.csInf_eq
    refine ⟨?_, ?_⟩
    · refine ⟨X1, ⟨?_, X1_posSemidef⟩, ?_⟩
      · intro i
        fin_cases i <;> simp [X1, v1]
      · dsimp only
        rw [w1_inner_eq]
        simp [X1, v1]
        norm_num
    · rintro _ ⟨X, ⟨hdiag, hpsd⟩, rfl⟩
      dsimp only
      rw [w1_inner_eq]
      let u : Fin 3 → ℝ := fun i => if i = 2 then 0 else 1
      have hnonneg : 0 ≤ star u ⬝ᵥ (X *ᵥ u) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 u
      have hexp : star u ⬝ᵥ (X *ᵥ u) = X 0 0 + X 0 1 + X 1 0 + X 1 1 := by
        simp [dotProduct, mulVec, Fin.sum_univ_three, u]
        ring
      rw [hexp, hdiag 0, hdiag 1] at hnonneg
      linarith
  rw [hinf]
  norm_num

private lemma proof_question1 : Question1 := by
  refine ⟨3, w1, w1_isWeightedGraph, ?_⟩
  rw [w1_eigenvalueBound, w1_sdpBound]
  norm_num

private def completeW (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then 0 else 1

private lemma completeW_isWeightedGraph (n : ℕ) : IsWeightedGraph (completeW n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    simp only [completeW, eq_comm]
  · intro i j
    simp only [completeW]
    split_ifs <;> norm_num
  · intro i
    simp [completeW]

private lemma completeW_laplacian_mulVec {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    (laplacian (completeW n) *ᵥ u) i = (n : ℝ) * u i - ∑ j : Fin n, u j := by
  have hdeg : ∑ j : Fin n, completeW n i j = (n : ℝ) - 1 := by
    have h1 : ∀ j : Fin n, completeW n i j = 1 - (if j = i then (1 : ℝ) else 0) := by
      intro j
      simp only [completeW]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Finset.sum_ite_eq', if_pos (Finset.mem_univ i)]
  have hentry : ∀ j : Fin n,
      laplacian (completeW n) i j = (if j = i then (n : ℝ) else 0) - 1 := by
    intro j
    simp only [laplacian, Matrix.sub_apply, Matrix.diagonal_apply]
    rw [hdeg]
    simp only [completeW]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  simp only [mulVec, dotProduct]
  simp_rw [hentry, sub_mul, one_mul]
  rw [Finset.sum_sub_distrib]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma completeW_cutValue_sign {n : ℕ} {x : Fin n → ℝ} (hx : IsSignVector x) :
    cutValue (completeW n) x = (n : ℝ) ^ 2 - (∑ i : Fin n, x i) ^ 2 := by
  have hterm : ∀ i j : Fin n, completeW n i j * (1 - x i * x j) = 1 - x i * x j := by
    intro i j
    simp only [completeW]
    by_cases hij : i = j
    · subst hij
      rcases hx i with h | h <;> simp [h]
    · simp [hij]
  unfold cutValue
  simp_rw [hterm]
  have h1 : ∑ i : Fin n, ∑ j : Fin n, (1 - x i * x j) =
      (∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ)) - ∑ i : Fin n, ∑ j : Fin n, x i * x j := by
    simp_rw [Finset.sum_sub_distrib]
  rw [h1]
  have hconst : ∑ _i : Fin n, ∑ _j : Fin n, (1 : ℝ) = (n : ℝ) ^ 2 := by
    simp [Finset.sum_const, Fintype.card_fin, sq]
  have hprod : ∑ i : Fin n, ∑ j : Fin n, x i * x j = (∑ i : Fin n, x i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    congr 1
    ext i
    rw [Finset.mul_sum]
  rw [hconst, hprod]

private lemma completeW_dominant_eigenvector {m : ℕ} (hm : 1 ≤ m) :
    let n := m + m
    let v : Fin n → ℝ := fun i => if i.val = 0 then (n : ℝ) - 1 else -1
    IsDominantEigenvector (completeW n) v ∧ (∀ i, v i ≠ 0) := by
  intro n v
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn_pos⟩
  have hv_nz : ∀ i : Fin n, v i ≠ 0 := by
    intro i
    dsimp only [v]
    split_ifs with h
    · have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
      linarith
    · norm_num
  have hv_ne0 : v ≠ 0 := by
    intro h
    exact hv_nz i0 (congrFun h i0)
  have hv_sum : ∑ j : Fin n, v j = 0 := by
    have hsplit : ∀ j : Fin n, v j = (if j = i0 then (n : ℝ) else 0) - 1 := by
      intro j
      dsimp only [v]
      by_cases hj : j = i0
      · subst hj; simp [i0]
      · have hjv : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
        simp [hj, hjv]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i0),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_self]
  refine ⟨⟨hv_ne0, (n : ℝ), ?_, ?_⟩, hv_nz⟩
  · ext i
    rw [completeW_laplacian_mulVec, hv_sum, sub_zero]
    simp
  · intro ν u hu heig
    have hpt : ∀ i : Fin n, ((n : ℝ) - ν) * u i = ∑ j : Fin n, u j := by
      intro i
      have hi := congrFun heig i
      rw [completeW_laplacian_mulVec] at hi
      simp only [Pi.smul_apply, smul_eq_mul] at hi
      linarith
    have hsum_eq : ((n : ℝ) - ν) * (∑ i : Fin n, u i) = (n : ℝ) * (∑ j : Fin n, u j) := by
      calc
        ((n : ℝ) - ν) * (∑ i : Fin n, u i) = ∑ i : Fin n, ((n : ℝ) - ν) * u i := by
          rw [Finset.mul_sum]
        _ = ∑ _i : Fin n, ∑ j : Fin n, u j := by simp_rw [hpt]
        _ = (n : ℝ) * (∑ j : Fin n, u j) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hνS : ν * (∑ j : Fin n, u j) = 0 := by linarith
    by_cases hS : ∑ j : Fin n, u j = 0
    · have hex : ∃ i : Fin n, u i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hu (funext hall)
      rcases hex with ⟨i, hui⟩
      have h0 : ((n : ℝ) - ν) * u i = 0 := by rw [hpt i, hS]
      rcases mul_eq_zero.mp h0 with hsub | hcontra
      · linarith
      · exact absurd hcontra hui
    · rcases mul_eq_zero.mp hνS with hν0 | hcontra
      · rw [hν0]; exact Nat.cast_nonneg n
      · exact absurd hcontra hS

private lemma proof_not_question2 : ¬ Question2 := by
  rintro ⟨α, hα_pos, hQ⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / α)
  set m : ℕ := k + 1
  have hm_ge1 : 1 ≤ m := Nat.succ_pos k
  have hm_gt : 2 / α < (m : ℝ) := by
    have : (k : ℝ) < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    linarith
  have hαm : 2 < α * (m : ℝ) := by
    have := (div_lt_iff₀ hα_pos).mp hm_gt
    linarith
  set n : ℕ := m + m
  have hn_ge2 : 2 ≤ n := by omega
  have hn_pos : 0 < n := by omega
  let i0 : Fin n := ⟨0, hn_pos⟩
  let v : Fin n → ℝ := fun i => if i.val = 0 then (n : ℝ) - 1 else -1
  obtain ⟨hv_dom, hv_nz⟩ := completeW_dominant_eigenvector hm_ge1
  let y : Fin n → ℝ := fun i => if i.val < m then 1 else -1
  have hy_sign : IsSignVector y := by
    intro i; dsimp only [y]; split_ifs <;> simp
  have hsr_sign : IsSignVector (signRound v) := by
    intro i; unfold signRound; split_ifs <;> simp
  have hsr_eq : ∀ i : Fin n, signRound v i = (if i = i0 then (2 : ℝ) else 0) - 1 := by
    intro i
    unfold signRound
    dsimp only [v]
    by_cases hi : i = i0
    · subst hi
      have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
        linarith
      simp [i0, hpos]
      norm_num
    · have hiv : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [hi, hiv]
  have hsr_sum : ∑ i : Fin n, signRound v i = 2 - (n : ℝ) := by
    simp_rw [hsr_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ i0),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hy_sum : ∑ i : Fin n, y i = 0 := by
    change ∑ i : Fin (m + m), (if i.val < m then (1 : ℝ) else -1) = 0
    rw [Fin.sum_univ_add]
    have hleft : ∑ i : Fin m, (if (Fin.castAdd m i).val < m then (1 : ℝ) else -1) = (m : ℝ) := by
      have : ∀ i : Fin m, (if (Fin.castAdd m i).val < m then (1 : ℝ) else -1) = 1 := by
        intro i; simp [i.isLt]
      simp_rw [this]
      simp [Finset.sum_const, Fintype.card_fin]
    have hright : ∑ i : Fin m, (if (Fin.natAdd m i).val < m then (1 : ℝ) else -1) = -(m : ℝ) := by
      have : ∀ i : Fin m, (if (Fin.natAdd m i).val < m then (1 : ℝ) else -1) = -1 := by
        intro i
        simp
      simp_rw [this]
      simp [Finset.sum_const, Fintype.card_fin]
    rw [hleft, hright, add_neg_cancel]
  have hcut_sr : cutValue (completeW n) (signRound v) = 8 * (m : ℝ) - 4 := by
    rw [completeW_cutValue_sign hsr_sign, hsr_sum]
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) := by
      dsimp only [n]; push_cast; ring
    rw [hn_cast]
    ring
  have hcut_y : cutValue (completeW n) y = 4 * (m : ℝ) ^ 2 := by
    rw [completeW_cutValue_sign hy_sign, hy_sum]
    have hn_cast : (n : ℝ) = 2 * (m : ℝ) := by
      dsimp only [n]; push_cast; ring
    rw [hn_cast]
    ring
  have hineq := hQ n (completeW n) (completeW_isWeightedGraph n) v hv_dom hv_nz y hy_sign
  rw [hcut_y, hcut_sr] at hineq
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos k
  nlinarith

end OMA.S_mo_459060_Proof

theorem OMA.solution : type_of% @OMA.S_mo_459060.main :=
  ⟨OMA.S_mo_459060_Proof.proof_question1, OMA.S_mo_459060_Proof.proof_not_question2⟩
