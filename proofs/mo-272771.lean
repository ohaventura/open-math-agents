import OMAStatements.S_mo_272771

/-!
Proof of `mo-272771` (MathOverflow 272771): for every fixed `k : ℕ`, we construct an explicit
smooth globally convex lower bound on `[0, ∞)` of the form
`g(x) = c * 2 ^ (-x) * (x + 3 * k + 2) ^ k`.

* Global convexity on `[0, ∞)`: shifting `x` by `A = 3 * k + 2` keeps `x + A ≥ 3 * k + 2` for all
  `x ≥ 0`. Since `Real.log 2 > 2 / 3`, the second derivative of `x ↦ 2 ^ (-x) * (x + A) ^ k` is
  strictly positive on all of `[0, ∞)`, so `g` is convex on `Set.Ici 0`.
* Asymptotic lower bound: `(x + A) ^ k ≥ x ^ k` for all `x ≥ 0`, giving
  `c * (2 ^ (-x) * x ^ k) ≤ g x` for every `x ≥ 0`.
* Upper bound at every `n : ℕ`: the `2 ^ (-n)` factors cancel, leaving
  `c * (n + A) ^ k ≤ ∑ i ∈ Finset.range (k + 1), n.choose i`, which holds for `n < 2 * k` from
  the `i = 0` term `1` and for `n ≥ 2 * k` from `n.choose k ≥ (n / 2) ^ k / k!`.
-/

-- Problem: Convex lower bound for probability that a random subset of [n] has cardinality at most k
-- Credit: @ohaventura

private lemma two_rpow_neg_eq_exp (x : ℝ) :
    (2 : ℝ) ^ (-x) = Real.exp (-(Real.log 2) * x) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

private lemma shifted_pow_convex (k : ℕ) :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => (2 : ℝ) ^ (-x) * (x + (3 * k + 2 : ℝ)) ^ k) := by
  set L : ℝ := Real.log 2
  set A : ℝ := (3 * k + 2 : ℝ)
  have hL : (2 : ℝ) / 3 < L := by
    have := Real.log_two_gt_d9
    linarith
  have hfeq : (fun x : ℝ => (2 : ℝ) ^ (-x) * (x + A) ^ k) =
      (fun x : ℝ => Real.exp (-L * x) * (x + A) ^ k) := by
    funext x
    rw [two_rpow_neg_eq_exp]
  rw [hfeq]
  cases k with
  | zero =>
    simp only [pow_zero, mul_one]
    refine ⟨convex_Ici 0, ?_⟩
    intro x _ y _ a b ha hb hab
    have hcomb : -L * (a * x + b * y) = a * (-L * x) + b * (-L * y) := by ring
    simpa [smul_eq_mul, hcomb] using convexOn_exp.2 (Set.mem_univ (-L * x)) (Set.mem_univ (-L * y)) ha hb hab
  | succ k1 =>
    cases k1 with
    | zero =>
      -- k = 1
      let h : ℝ → ℝ := fun x => Real.exp (-L * x) * (x + A) ^ 1
      let h' : ℝ → ℝ := fun x => Real.exp (-L * x) * (1 - L * (x + A))
      let h'' : ℝ → ℝ := fun x => Real.exp (-L * x) * L * (L * (x + A) - 2)
      have hh' : ∀ x : ℝ, HasDerivAt h (h' x) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-L * t)) (Real.exp (-L * x) * (-L)) x := by
          simpa using ((hasDerivAt_id x).const_mul (-L)).exp
        have h2 : HasDerivAt (fun t : ℝ => (t + A) ^ 1) 1 x := by
          simpa using ((hasDerivAt_id x).add_const A).pow 1
        have hmul := h1.fun_mul h2
        rwa [show Real.exp (-L * x) * (-L) * (x + A) ^ 1 + Real.exp (-L * x) * 1 = h' x by
          dsimp only [h']; ring] at hmul
      have hh'' : ∀ x : ℝ, HasDerivAt h' (h'' x) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-L * t)) (Real.exp (-L * x) * (-L)) x := by
          simpa using ((hasDerivAt_id x).const_mul (-L)).exp
        have h2 : HasDerivAt (fun t : ℝ => 1 - L * (t + A)) (-L) x := by
          have := (((hasDerivAt_id x).add_const A).const_mul L).const_sub 1
          simpa using this
        have hmul := h1.fun_mul h2
        rwa [show Real.exp (-L * x) * (-L) * (1 - L * (x + A)) + Real.exp (-L * x) * (-L) = h'' x by
          dsimp only [h'']; ring] at hmul
      have hderiv_eq : deriv h = h' := by
        funext x; exact (hh' x).deriv
      have hderiv2_eq : deriv h' = h'' := by
        funext x; exact (hh'' x).deriv
      have hdiff_h : Differentiable ℝ h := fun x => (hh' x).differentiableAt
      have hdiff_h' : Differentiable ℝ h' := fun x => (hh'' x).differentiableAt
      refine convexOn_of_deriv2_nonneg (convex_Ici 0) hdiff_h.continuous.continuousOn
        hdiff_h.differentiableOn ?_ ?_
      · rw [hderiv_eq]; exact hdiff_h'.differentiableOn
      · intro x hx
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        rw [Function.iterate_succ_apply', Function.iterate_one, hderiv_eq, hderiv2_eq]
        simp only [h'']
        have hexp : 0 ≤ Real.exp (-L * x) := (Real.exp_pos _).le
        have hA : A = 5 := by simp [A]; norm_num
        have hpos : 0 ≤ L * (x + A) - 2 := by nlinarith
        exact mul_nonneg (mul_nonneg hexp (by linarith)) hpos
    | succ m =>
      -- k = m + 2
      let h : ℝ → ℝ := fun x => Real.exp (-L * x) * (x + A) ^ (m + 2)
      let h' : ℝ → ℝ := fun x =>
        Real.exp (-L * x) * (((m + 2 : ℝ) * (x + A) ^ (m + 1)) - L * (x + A) ^ (m + 2))
      let h'' : ℝ → ℝ := fun x =>
        Real.exp (-L * x) * (x + A) ^ m * ((L * (x + A) - (m + 2 : ℝ)) ^ 2 - (m + 2 : ℝ))
      have hh' : ∀ x : ℝ, HasDerivAt h (h' x) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-L * t)) (Real.exp (-L * x) * (-L)) x := by
          simpa using ((hasDerivAt_id x).const_mul (-L)).exp
        have h2 : HasDerivAt (fun t : ℝ => (t + A) ^ (m + 2))
            (((m + 2 : ℕ) : ℝ) * (x + A) ^ (m + 1)) x := by
          simpa using ((hasDerivAt_id x).add_const A).fun_pow (m + 2)
        have hmul := h1.fun_mul h2
        rwa [show Real.exp (-L * x) * (-L) * (x + A) ^ (m + 2) +
            Real.exp (-L * x) * (((m + 2 : ℕ) : ℝ) * (x + A) ^ (m + 1)) = h' x by
          dsimp only [h']; push_cast; ring] at hmul
      have hh'' : ∀ x : ℝ, HasDerivAt h' (h'' x) x := by
        intro x
        have h1 : HasDerivAt (fun t : ℝ => Real.exp (-L * t)) (Real.exp (-L * x) * (-L)) x := by
          simpa using ((hasDerivAt_id x).const_mul (-L)).exp
        have h2a : HasDerivAt (fun t : ℝ => (m + 2 : ℝ) * (t + A) ^ (m + 1))
            ((m + 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * (x + A) ^ m)) x := by
          simpa using (((hasDerivAt_id x).add_const A).fun_pow (m + 1)).const_mul (m + 2 : ℝ)
        have h2b : HasDerivAt (fun t : ℝ => L * (t + A) ^ (m + 2))
            (L * (((m + 2 : ℕ) : ℝ) * (x + A) ^ (m + 1))) x := by
          simpa using (((hasDerivAt_id x).add_const A).fun_pow (m + 2)).const_mul L
        have hmul := h1.fun_mul (h2a.fun_sub h2b)
        rwa [show Real.exp (-L * x) * (-L) * ((m + 2 : ℝ) * (x + A) ^ (m + 1) - L * (x + A) ^ (m + 2)) +
            Real.exp (-L * x) * ((m + 2 : ℝ) * (((m + 1 : ℕ) : ℝ) * (x + A) ^ m) -
              L * (((m + 2 : ℕ) : ℝ) * (x + A) ^ (m + 1))) = h'' x by
          dsimp only [h'']; push_cast; ring] at hmul
      have hderiv_eq : deriv h = h' := by
        funext x; exact (hh' x).deriv
      have hderiv2_eq : deriv h' = h'' := by
        funext x; exact (hh'' x).deriv
      have hdiff_h : Differentiable ℝ h := fun x => (hh' x).differentiableAt
      have hdiff_h' : Differentiable ℝ h' := fun x => (hh'' x).differentiableAt
      refine convexOn_of_deriv2_nonneg (convex_Ici 0) hdiff_h.continuous.continuousOn
        hdiff_h.differentiableOn ?_ ?_
      · rw [hderiv_eq]; exact hdiff_h'.differentiableOn
      · intro x hx
        have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        rw [Function.iterate_succ_apply', Function.iterate_one, hderiv_eq, hderiv2_eq]
        simp only [h'']
        have hexp : 0 ≤ Real.exp (-L * x) := (Real.exp_pos _).le
        have hA : A = 3 * (m : ℝ) + 8 := by
          simp only [A, Nat.cast_add]
          ring
        have hxa : 0 ≤ x + A := by linarith
        have hpow : 0 ≤ (x + A) ^ m := pow_nonneg hxa m
        have hdiff_lb : (m + 2 : ℝ) + 1 ≤ L * (x + A) - (m + 2 : ℝ) := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        have hquad : 0 ≤ (L * (x + A) - (m + 2 : ℝ)) ^ 2 - (m + 2 : ℝ) := by
          have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          nlinarith
        exact mul_nonneg (mul_nonneg hexp hpow) hquad

private lemma choose_lower_bound {n k : ℕ} (hn : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * (k.factorial * n.choose k) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  have h1 : ∏ i ∈ Finset.range k, n ≤ ∏ i ∈ Finset.range k, (2 * (n - i)) := by
    refine Finset.prod_le_prod' ?_
    intro i hi
    have hik : i < k := Finset.mem_range.mp hi
    omega
  rw [Finset.prod_const, Finset.card_range, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range] at h1
  exact h1

private lemma shifted_pow_le_choose_sum (k n : ℕ) :
    ((n : ℝ) + (3 * k + 2 : ℝ)) ^ k ≤
      ((5 * k + 2) ^ k * 8 ^ k * k.factorial : ℝ) *
        ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) := by
  have hM1 : (1 : ℝ) ≤ ((5 * k + 2) ^ k : ℝ) := by
    exact_mod_cast Nat.one_le_pow k (5 * k + 2) (by omega)
  have hM2 : (1 : ℝ) ≤ (8 ^ k * k.factorial : ℝ) := by
    exact_mod_cast Nat.mul_pos (Nat.pow_pos (by omega : 0 < 8)) (Nat.factorial_pos k)
  have hnat_eq : ((n : ℝ) + (3 * k + 2 : ℝ)) ^ k = ((n + (3 * k + 2)) ^ k : ℕ) := by
    push_cast; rfl
  rw [hnat_eq]
  by_cases hk0 : k = 0
  · subst hk0
    simp
  · by_cases hn : n < 2 * k
    · have hsum1 : (1 : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) := by
        have hmem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
        have hle := Finset.single_le_sum (f := fun i => (n.choose i : ℝ))
          (fun i _ => Nat.cast_nonneg _) hmem
        simpa using hle
      have hpow_le : (n + (3 * k + 2)) ^ k ≤ (5 * k + 2) ^ k :=
        Nat.pow_le_pow_left (by omega) k
      have hpow_le_r : (((n + (3 * k + 2)) ^ k : ℕ) : ℝ) ≤ ((5 * k + 2) ^ k : ℝ) := by
        exact_mod_cast hpow_le
      have h5k_nonneg : (0 : ℝ) ≤ ((5 * k + 2) ^ k : ℝ) := by positivity
      have h8fac_nonneg : (0 : ℝ) ≤ (8 ^ k * k.factorial : ℝ) := by positivity
      calc
        (((n + (3 * k + 2)) ^ k : ℕ) : ℝ) ≤ ((5 * k + 2) ^ k : ℝ) := hpow_le_r
        _ ≤ ((5 * k + 2) ^ k : ℝ) * (8 ^ k * k.factorial : ℝ) :=
          le_mul_of_one_le_right h5k_nonneg hM2
        _ ≤ (((5 * k + 2) ^ k : ℝ) * (8 ^ k * k.factorial : ℝ)) *
              ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) :=
          le_mul_of_one_le_right (mul_nonneg h5k_nonneg h8fac_nonneg) hsum1
        _ = ((5 * k + 2) ^ k * 8 ^ k * k.factorial : ℝ) *
              ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) := by ring
    · push Not at hn
      have hsumk : (n.choose k : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) := by
        have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
        exact Finset.single_le_sum (f := fun i => (n.choose i : ℝ))
          (fun i _ => Nat.cast_nonneg _) hmem
      have hlin : n + (3 * k + 2) ≤ 4 * n := by omega
      have hpow_nat : (n + (3 * k + 2)) ^ k ≤ 8 ^ k * k.factorial * n.choose k := by
        calc
          (n + (3 * k + 2)) ^ k ≤ (4 * n) ^ k := Nat.pow_le_pow_left hlin k
          _ = 4 ^ k * n ^ k := mul_pow 4 n k
          _ ≤ 4 ^ k * (2 ^ k * (k.factorial * n.choose k)) :=
            Nat.mul_le_mul_left (4 ^ k) (choose_lower_bound hn)
          _ = (4 ^ k * 2 ^ k) * k.factorial * n.choose k := by ring
          _ = 8 ^ k * k.factorial * n.choose k := by rw [← mul_pow]; norm_num
      have hpow_r : (((n + (3 * k + 2)) ^ k : ℕ) : ℝ) ≤
          (8 ^ k * k.factorial : ℝ) * (n.choose k : ℝ) := by
        exact_mod_cast hpow_nat
      have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) :=
        Finset.sum_nonneg (fun i _ => Nat.cast_nonneg _)
      have h8fac_nonneg : (0 : ℝ) ≤ (8 ^ k * k.factorial : ℝ) := by positivity
      calc
        (((n + (3 * k + 2)) ^ k : ℕ) : ℝ)
            ≤ (8 ^ k * k.factorial : ℝ) * (n.choose k : ℝ) := hpow_r
        _ ≤ (8 ^ k * k.factorial : ℝ) * ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) :=
          mul_le_mul_of_nonneg_left hsumk h8fac_nonneg
        _ ≤ ((5 * k + 2) ^ k : ℝ) *
              ((8 ^ k * k.factorial : ℝ) * ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) :=
          le_mul_of_one_le_left (mul_nonneg h8fac_nonneg hsum_nonneg) hM1
        _ = ((5 * k + 2) ^ k * 8 ^ k * k.factorial : ℝ) *
              ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_272771.main := by
  intro k
  set M : ℝ := ((5 * k + 2) ^ k * 8 ^ k * k.factorial : ℝ)
  have hMpos : 0 < M := by
    have h1 : (0 : ℝ) < (5 * k + 2 : ℝ) := by positivity
    have h2 : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    positivity
  set c : ℝ := M⁻¹
  have hcpos : 0 < c := inv_pos.mpr hMpos
  refine ⟨fun x => c * ((2 : ℝ) ^ (-x) * (x + (3 * k + 2 : ℝ)) ^ k), ?_, ?_, ?_⟩
  · simpa only [smul_eq_mul] using (shifted_pow_convex k).smul hcpos.le
  · intro n
    have h2pos : 0 ≤ (2 : ℝ) ^ (-(n : ℝ)) := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    have hbd := shifted_pow_le_choose_sum k n
    have hmul : c * ((n : ℝ) + (3 * k + 2 : ℝ)) ^ k ≤
        ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) := by
      have : c * ((n : ℝ) + (3 * k + 2 : ℝ)) ^ k ≤
          c * (M * ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ)) :=
        mul_le_mul_of_nonneg_left hbd hcpos.le
      rwa [← mul_assoc, inv_mul_cancel₀ hMpos.ne', one_mul] at this
    calc
      c * ((2 : ℝ) ^ (-(n : ℝ)) * ((n : ℝ) + (3 * k + 2 : ℝ)) ^ k)
          = (2 : ℝ) ^ (-(n : ℝ)) * (c * ((n : ℝ) + (3 * k + 2 : ℝ)) ^ k) := by ring
      _ ≤ (2 : ℝ) ^ (-(n : ℝ)) * ∑ i ∈ Finset.range (k + 1), (n.choose i : ℝ) :=
        mul_le_mul_of_nonneg_left hmul h2pos
  · refine ⟨c, hcpos, Filter.eventually_atTop.mpr ⟨0, ?_⟩⟩
    intro x hx
    have h2pos : 0 ≤ (2 : ℝ) ^ (-x) := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).le
    have hpow : x ^ k ≤ (x + (3 * k + 2 : ℝ)) ^ k :=
      pow_le_pow_left₀ hx (by linarith : x ≤ x + (3 * k + 2 : ℝ)) k
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow h2pos) hcpos.le
