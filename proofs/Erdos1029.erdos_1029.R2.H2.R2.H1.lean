import OMAReductions.R_Erdos1029_erdos_1029_R2_H2_R2

/-!
Proof of `Erdos1029.erdos_1029.R2.H2.R2.H1` (Summable Multiplicative Deficit Telescoping Theorem):
telescopes `f j ≤ Real.exp (ε j) * f (j + 1)` across `Finset.Ico k m` via `Real.exp_add`,
then bounds the partial sum over `Ico k m ⊆ Ico K m` by `S`.
-/

-- Step Erdos1029.erdos_1029.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R2.H2.R2
-- Credit: @ohaventura

private lemma telescope_exp_ico (f ε : ℕ → ℝ) (K : ℕ)
    (hstep : ∀ j : ℕ, K ≤ j → 0 ≤ f j ∧ 0 ≤ ε j ∧ f j ≤ Real.exp (ε j) * f (j + 1))
    {k m : ℕ} (hk : K ≤ k) (hkm : k ≤ m) :
    f k ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * f m := by
  induction hkm with
  | refl =>
    simp
  | @step m hkm ih =>
    have hKm : K ≤ m := le_trans hk hkm
    have hm := (hstep m hKm).2.2
    have hexp_nonneg : 0 ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) := (Real.exp_pos _).le
    calc
      f k ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * f m := ih
      _ ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * (Real.exp (ε m) * f (m + 1)) :=
        mul_le_mul_of_nonneg_left hm hexp_nonneg
      _ = (Real.exp (∑ j ∈ Finset.Ico k m, ε j) * Real.exp (ε m)) * f (m + 1) := by ring
      _ = Real.exp ((∑ j ∈ Finset.Ico k m, ε j) + ε m) * f (m + 1) := by
        rw [← Real.exp_add]
      _ = Real.exp (∑ j ∈ Finset.Ico k (m + 1), ε j) * f (m + 1) := by
        rw [Finset.sum_Ico_succ_top hkm]

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H2_R2.H1 := by
  intro f ε K S hstep hsum k m hk hkm
  have htel : f k ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * f m :=
    telescope_exp_ico f ε K hstep hk hkm
  have hsub : Finset.Ico k m ⊆ Finset.Ico K m :=
    Finset.Ico_subset_Ico_left hk
  have hle_sum : ∑ j ∈ Finset.Ico k m, ε j ≤ ∑ j ∈ Finset.Ico K m, ε j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro j hj _
    exact (hstep j (Finset.mem_Ico.mp hj).1).2.1
  have hle_S : ∑ j ∈ Finset.Ico k m, ε j ≤ S :=
    le_trans hle_sum (hsum m (le_trans hk hkm))
  have hexp_le : Real.exp (∑ j ∈ Finset.Ico k m, ε j) ≤ Real.exp S :=
    Real.exp_le_exp.mpr hle_S
  have hfm_nonneg : 0 ≤ f m := (hstep m (le_trans hk hkm)).1
  exact le_trans htel (mul_le_mul_of_nonneg_right hexp_le hfm_nonneg)
