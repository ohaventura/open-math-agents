import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

-- Credit: @ohaventura

/-!
# Proof of Sophie Germain's General Theorem (1823) for BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2.R1.H1

Given an odd prime `k` and coprime positive integers `a, b` with `k ∤ a * b` and `k ∤ a + b`,
if `a + b = s ^ k` and `(a ^ k + b ^ k) / (a + b) = t ^ k`, then `a ^ k + b ^ k = (s * t) ^ k`
is a Case I solution of Fermat's Last Theorem for exponent `k`.
When an auxiliary prime `q` exists such that no two nonzero `k`-th powers in `ZMod q` differ
by `1` and `k` is not a `k`-th power in `ZMod q`, Barlow–Abel coprime factorization in `ℤ`
combined with `ZMod q` arithmetic yields a contradiction.
-/

namespace OMA.SophieGermain

private lemma sum_pow_odd_factor (u v : ℤ) {k : ℕ} (hk : Odd k) :
    (∑ i ∈ Finset.range k, u ^ i * (-v) ^ (k - 1 - i)) * (u + v) = u ^ k + v ^ k := by
  have h := geom_sum₂_mul u (-v) k
  rw [sub_neg_eq_add, hk.neg_pow, sub_neg_eq_add] at h
  exact h

private lemma eval_phi_zmod {p k : ℕ} (hk : 0 < k) {u v : ℤ}
    (huv : ((u + v : ℤ) : ZMod p) = 0) :
    ((∑ i ∈ Finset.range k, u ^ i * (-v) ^ (k - 1 - i) : ℤ) : ZMod p) =
      (k : ZMod p) * (u : ZMod p) ^ (k - 1) := by
  have hneg : ((-v : ℤ) : ZMod p) = (u : ZMod p) := by
    push_cast at huv ⊢
    exact neg_eq_iff_add_eq_zero.mpr (by rw [add_comm]; exact huv)
  push_cast
  have hterm : ∀ i ∈ Finset.range k,
      (u : ZMod p) ^ i * (-(v : ZMod p)) ^ (k - 1 - i) = (u : ZMod p) ^ (k - 1) := by
    intro i hi
    have hik : i ≤ k - 1 := by
      have := Finset.mem_range.mp hi
      omega
    have hnv : -(v : ZMod p) = (u : ZMod p) := by
      simpa using hneg
    rw [hnv, ← pow_add, Nat.add_sub_of_le hik]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma coprime_of_add_pow_factor {u v w : ℤ} {k : ℕ} (hk : k.Prime) (hko : Odd k)
    (huv : u.natAbs.Coprime v.natAbs) (hkw : ¬ (k : ℤ) ∣ w)
    (heq : u ^ k + v ^ k = (-w) ^ k) :
    (u + v).natAbs.Coprime (∑ i ∈ Finset.range k, u ^ i * (-v) ^ (k - 1 - i)).natAbs := by
  apply Nat.coprime_of_dvd
  intro p hp hp1 hp2
  have : Fact p.Prime := ⟨hp⟩
  have hz1 : ((u + v : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hp1
  have hz2 : ((∑ i ∈ Finset.range k, u ^ i * (-v) ^ (k - 1 - i) : ℤ) : ZMod p) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.natCast_dvd.mpr hp2
  rw [eval_phi_zmod hk.pos hz1] at hz2
  rcases mul_eq_zero.mp hz2 with hpk | hpu
  · have hpk' : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hpk
    have hpeq : p = k := (Nat.prime_dvd_prime_iff_eq hp hk).mp hpk'
    subst p
    have hk_uv : (k : ℤ) ∣ u + v := Int.natCast_dvd.mpr hp1
    have hk_pow : (k : ℤ) ∣ (-w) ^ k := by
      rw [← heq, ← sum_pow_odd_factor u v hko]
      exact dvd_mul_of_dvd_right hk_uv _
    have hk_w_nat : k ∣ w.natAbs ^ k := by
      have h1 : k ∣ ((-w) ^ k).natAbs := Int.natCast_dvd.mp hk_pow
      simpa [Int.natAbs_pow, Int.natAbs_neg] using h1
    have hk_w : k ∣ w.natAbs := hk.dvd_of_dvd_pow hk_w_nat
    exact hkw (Int.natCast_dvd.mpr hk_w)
  · have hu0 : (u : ZMod p) = 0 := eq_zero_of_pow_eq_zero hpu
    have hv0 : (v : ZMod p) = 0 := by
      push_cast at hz1
      rw [hu0, zero_add] at hz1
      exact hz1
    have hpu_dvd : p ∣ u.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd u p).mp hu0)
    have hpv_dvd : p ∣ v.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd v p).mp hv0)
    exact hp.not_dvd_one (huv ▸ Nat.dvd_gcd hpu_dvd hpv_dvd)

private lemma nat_exists_pow_left_of_coprime_mul_eq_pow {a b c k : ℕ} (hk : 0 < k)
    (hab : a.Coprime b) (heq : a * b = c ^ k) : ∃ x : ℕ, a = x ^ k := by
  by_cases ha0 : a = 0
  · exact ⟨0, by rw [ha0, zero_pow hk.ne']⟩
  by_cases hb0 : b = 0
  · rw [hb0, Nat.coprime_zero_right] at hab
    exact ⟨1, by rw [hab, one_pow]⟩
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc, zero_pow hk.ne'] at heq
    exact mul_ne_zero ha0 hb0 heq
  have hdvd : ∀ p : ℕ, k ∣ a.factorization p := by
    intro p
    by_cases hpa : a.factorization p = 0
    · rw [hpa]; exact dvd_zero k
    · have hp_mem : p ∈ a.primeFactors := by
        rw [Nat.mem_primeFactors]
        exact ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hpa),
          Nat.dvd_of_factorization_pos hpa, ha0⟩
      have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have hpa_dvd : p ∣ a := Nat.dvd_of_mem_primeFactors hp_mem
      have hpb_ndvd : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa_dvd hpb)
      have hpb0 : b.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hpb_ndvd
      have hfac := congrArg (fun n => n.factorization p) heq
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, hpb0, add_zero,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at hfac
      exact ⟨c.factorization p, hfac⟩
  refine ⟨∏ p ∈ a.primeFactors, p ^ (a.factorization p / k), ?_⟩
  rw [← Finset.prod_pow]
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self ha0]
  rw [Finsupp.prod]
  apply Finset.prod_congr rfl
  intro p _
  rw [← pow_mul, Nat.div_mul_cancel (hdvd p)]

private lemma int_eq_pow_of_natAbs_eq_pow {n : ℤ} {m k : ℕ} (hk : Odd k)
    (h : n.natAbs = m ^ k) : ∃ r : ℤ, n = r ^ k := by
  rcases Int.natAbs_eq n with hn | hn
  · refine ⟨(m : ℤ), ?_⟩
    rw [hn, h]
    push_cast
    rfl
  · refine ⟨-(m : ℤ), ?_⟩
    rw [hk.neg_pow, hn, h]
    push_cast
    rfl

private lemma barlow_abel_factor {u v w : ℤ} {k : ℕ} (hk : k.Prime) (hko : Odd k)
    (huv : u.natAbs.Coprime v.natAbs) (hkw : ¬ (k : ℤ) ∣ w)
    (heq : u ^ k + v ^ k = (-w) ^ k) :
    ∃ S T : ℤ, u + v = S ^ k ∧
      (∑ i ∈ Finset.range k, u ^ i * (-v) ^ (k - 1 - i)) = T ^ k := by
  set Φ : ℤ := ∑ i ∈ Finset.range k, u ^ i * (-v) ^ (k - 1 - i)
  have hmul : (u + v) * Φ = (-w) ^ k := by
    rw [mul_comm, sum_pow_odd_factor u v hko, heq]
  have hcop : (u + v).natAbs.Coprime Φ.natAbs :=
    coprime_of_add_pow_factor hk hko huv hkw heq
  have hmul_nat : (u + v).natAbs * Φ.natAbs = w.natAbs ^ k := by
    have h1 := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg] using h1
  obtain ⟨α, hα⟩ := nat_exists_pow_left_of_coprime_mul_eq_pow hk.pos hcop hmul_nat
  obtain ⟨β, hβ⟩ := nat_exists_pow_left_of_coprime_mul_eq_pow hk.pos hcop.symm
    (by rw [mul_comm]; exact hmul_nat)
  obtain ⟨S, hS⟩ := int_eq_pow_of_natAbs_eq_pow hko hα
  obtain ⟨T, hT⟩ := int_eq_pow_of_natAbs_eq_pow hko hβ
  exact ⟨S, T, hS, hT⟩

private lemma sophie_germain_div_z {x y z : ℤ} {k q : ℕ} (hk : k.Prime) (hko : Odd k)
    (hq : q.Prime) (hxy : x.natAbs.Coprime y.natAbs) (hxz : x.natAbs.Coprime z.natAbs)
    (hyz : y.natAbs.Coprime z.natAbs) (hkx : ¬ (k : ℤ) ∣ x) (hky : ¬ (k : ℤ) ∣ y)
    (hkz : ¬ (k : ℤ) ∣ z) (heq : x ^ k + y ^ k + z ^ k = 0) (hqz : (q : ℤ) ∣ z)
    (hno : ∀ a b : ZMod q, a ^ k ≠ 0 → b ^ k ≠ 0 → a ^ k + 1 ≠ b ^ k)
    (hnk : ∀ a : ZMod q, a ^ k ≠ (k : ZMod q)) : False := by
  have : Fact q.Prime := ⟨hq⟩
  have hxy_eq : x ^ k + y ^ k = (-z) ^ k := by
    rw [hko.neg_pow]; linarith
  have hyz_eq : y ^ k + z ^ k = (-x) ^ k := by
    rw [hko.neg_pow]; linarith
  have hzx_eq : z ^ k + x ^ k = (-y) ^ k := by
    rw [hko.neg_pow]; linarith
  obtain ⟨S, T, hS, hT⟩ := barlow_abel_factor hk hko hxy hkz hxy_eq
  obtain ⟨U, _, hU, _⟩ := barlow_abel_factor hk hko hyz hkx hyz_eq
  obtain ⟨V, _, hV, _⟩ := barlow_abel_factor hk hko hxz.symm hky hzx_eq
  have hz0 : (z : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mpr hqz
  have hy_eq : (y : ZMod q) = (U : ZMod q) ^ k := by
    have h1 := congrArg (Int.cast (R := ZMod q)) hU
    push_cast at h1
    rw [hz0, add_zero] at h1
    exact h1
  have hx_eq : (x : ZMod q) = (V : ZMod q) ^ k := by
    have h1 := congrArg (Int.cast (R := ZMod q)) hV
    push_cast at h1
    rw [hz0, zero_add] at h1
    exact h1
  have hS_eq : (V : ZMod q) ^ k + (U : ZMod q) ^ k = (S : ZMod q) ^ k := by
    have h1 := congrArg (Int.cast (R := ZMod q)) hS
    push_cast at h1
    rw [hx_eq, hy_eq] at h1
    exact h1
  have hU_ne : (U : ZMod q) ≠ 0 := by
    intro hU0
    have hy0 : (y : ZMod q) = 0 := by rw [hy_eq, hU0, zero_pow hk.pos.ne']
    have hqy : (q : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hy0
    exact hq.not_dvd_one (hyz ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hqy) (Int.natCast_dvd.mp hqz))
  have hV_ne : (V : ZMod q) ≠ 0 := by
    intro hV0
    have hx0 : (x : ZMod q) = 0 := by rw [hx_eq, hV0, zero_pow hk.pos.ne']
    have hqx : (q : ℤ) ∣ x := (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hx0
    exact hq.not_dvd_one (hxz ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hqx) (Int.natCast_dvd.mp hqz))
  have hS0 : (S : ZMod q) = 0 := by
    by_contra hS_ne
    have hUk_ne : (U : ZMod q) ^ k ≠ 0 := pow_ne_zero k hU_ne
    have hVU_ne : ((V : ZMod q) * (U : ZMod q)⁻¹) ^ k ≠ 0 :=
      pow_ne_zero k (mul_ne_zero hV_ne (inv_ne_zero hU_ne))
    have hSU_ne : ((S : ZMod q) * (U : ZMod q)⁻¹) ^ k ≠ 0 :=
      pow_ne_zero k (mul_ne_zero hS_ne (inv_ne_zero hU_ne))
    apply hno ((V : ZMod q) * (U : ZMod q)⁻¹) ((S : ZMod q) * (U : ZMod q)⁻¹) hVU_ne hSU_ne
    rw [mul_pow, mul_pow, inv_pow]
    have h1 := congrArg (fun a => a * ((U : ZMod q) ^ k)⁻¹) hS_eq
    simpa [add_mul, mul_inv_cancel₀ hUk_ne] using h1
  have hxy0 : ((x + y : ℤ) : ZMod q) = 0 := by
    rw [hS]
    push_cast
    rw [hS0, zero_pow hk.pos.ne']
  have hT_zmod : (T : ZMod q) ^ k = (k : ZMod q) * ((V : ZMod q) ^ (k - 1)) ^ k := by
    have h1 := congrArg (Int.cast (R := ZMod q)) hT
    rw [eval_phi_zmod hk.pos hxy0] at h1
    push_cast at h1
    rw [hx_eq, ← pow_mul, mul_comm k (k - 1), pow_mul] at h1
    exact h1.symm
  have hVk_ne : (V : ZMod q) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) hV_ne
  apply hnk ((T : ZMod q) * ((V : ZMod q) ^ (k - 1))⁻¹)
  rw [mul_pow, hT_zmod, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hVk_ne), mul_one]

private lemma coprime_of_pow_add_pow_eq_pow {a b c k : ℕ} (hk : 0 < k) (hab : a.Coprime b)
    (heq : a ^ k + b ^ k = c ^ k) : a.Coprime c ∧ b.Coprime c := by
  constructor
  · apply Nat.coprime_of_dvd
    intro p hp hpa hpc
    have hpb_pow : p ∣ b ^ k := by
      have h1 : p ∣ a ^ k + b ^ k := by rw [heq]; exact dvd_pow hpc hk.ne'
      exact (Nat.dvd_add_right (dvd_pow hpa hk.ne')).mp h1
    exact hp.not_dvd_one (hab ▸ Nat.dvd_gcd hpa (hp.dvd_of_dvd_pow hpb_pow))
  · apply Nat.coprime_of_dvd
    intro p hp hpb hpc
    have hpa_pow : p ∣ a ^ k := by
      have h1 : p ∣ a ^ k + b ^ k := by rw [heq]; exact dvd_pow hpc hk.ne'
      exact (Nat.dvd_add_left (dvd_pow hpb hk.ne')).mp h1
    exact hp.not_dvd_one (hab ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hpa_pow) hpb)

end OMA.SophieGermain

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R1.H1 := by
  intro a b k r s t ha hb hab hk hko _ _ _ hkn hs hrk ht2 hkab ⟨q, hq, hno, hnk⟩ hdiv
  subst r
  have hdvd : a + b ∣ a ^ k + b ^ k := hko.nat_add_dvd_pow_add_pow a b
  have hflt : a ^ k + b ^ k = (s * t) ^ k := by
    calc
      a ^ k + b ^ k = (a + b) * ((a ^ k + b ^ k) / (a + b)) := (Nat.mul_div_cancel' hdvd).symm
      _ = s ^ k * t ^ k := by rw [hdiv, hs]
      _ = (s * t) ^ k := (Nat.mul_pow s t k).symm
  set c : ℕ := s * t
  obtain ⟨hac, hbc⟩ := OMA.SophieGermain.coprime_of_pow_add_pow_eq_pow hk.pos hab hflt
  have hka : ¬ k ∣ a := fun h => hkab (dvd_mul_of_dvd_left h b)
  have hkb : ¬ k ∣ b := fun h => hkab (dvd_mul_of_dvd_right h a)
  have hkc : ¬ k ∣ c := by
    intro hkc'
    have : Fact k.Prime := ⟨hk⟩
    have hmod := congrArg (Nat.cast (R := ZMod k)) hflt
    push_cast at hmod
    rw [ZMod.pow_card, ZMod.pow_card, ZMod.pow_card] at hmod
    have hc0 : (c : ZMod k) = 0 := (ZMod.natCast_eq_zero_iff c k).mpr hkc'
    rw [hc0] at hmod
    have hab0 : ((a + b : ℕ) : ZMod k) = 0 := by simpa using hmod
    exact hkn ((ZMod.natCast_eq_zero_iff (a + b) k).mp hab0)
  set x : ℤ := (a : ℤ)
  set y : ℤ := (b : ℤ)
  set z : ℤ := -(c : ℤ)
  have heq : x ^ k + y ^ k + z ^ k = 0 := by
    have hfltZ : (a : ℤ) ^ k + (b : ℤ) ^ k = (c : ℤ) ^ k := by exact_mod_cast hflt
    change (a : ℤ) ^ k + (b : ℤ) ^ k + (-(c : ℤ)) ^ k = 0
    rw [hko.neg_pow]
    linarith
  have hxy : x.natAbs.Coprime y.natAbs := by simpa [x, y] using hab
  have hxz : x.natAbs.Coprime z.natAbs := by simpa [x, z] using hac
  have hyz : y.natAbs.Coprime z.natAbs := by simpa [y, z] using hbc
  have hkxZ : ¬ (k : ℤ) ∣ x := by simpa [x, Int.natCast_dvd_natCast] using hka
  have hkyZ : ¬ (k : ℤ) ∣ y := by simpa [y, Int.natCast_dvd_natCast] using hkb
  have hkzZ : ¬ (k : ℤ) ∣ z := by
    intro h
    exact hkc (Int.natCast_dvd_natCast.mp (dvd_neg.mp h))
  have hq_div : (q : ℤ) ∣ x ∨ (q : ℤ) ∣ y ∨ (q : ℤ) ∣ z := by
    by_contra hnone
    push Not at hnone
    obtain ⟨hqx, hqy, hqz⟩ := hnone
    have : Fact q.Prime := ⟨hq⟩
    have hx0 : (x : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd x q).mp hqx
    have hy0 : (y : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd y q).mp hqy
    have hz0 : (z : ZMod q) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd z q).mp hqz
    have hzk : ((-z : ℤ) : ZMod q) ^ k = (x : ZMod q) ^ k + (y : ZMod q) ^ k := by
      have h1 : x ^ k + y ^ k = (-z) ^ k := by rw [hko.neg_pow]; linarith
      have h2 := congrArg (Int.cast (R := ZMod q)) h1
      push_cast at h2 ⊢
      exact h2.symm
    have hxk_ne : (x : ZMod q) ^ k ≠ 0 := pow_ne_zero k hx0
    have hyx_ne : ((y : ZMod q) * (x : ZMod q)⁻¹) ^ k ≠ 0 :=
      pow_ne_zero k (mul_ne_zero hy0 (inv_ne_zero hx0))
    have hzx_ne : (((-z : ℤ) : ZMod q) * (x : ZMod q)⁻¹) ^ k ≠ 0 := by
      apply pow_ne_zero k
      apply mul_ne_zero _ (inv_ne_zero hx0)
      push_cast
      exact neg_ne_zero.mpr hz0
    apply hno ((y : ZMod q) * (x : ZMod q)⁻¹) (((-z : ℤ) : ZMod q) * (x : ZMod q)⁻¹) hyx_ne hzx_ne
    rw [mul_pow, mul_pow, inv_pow]
    have h1 := congrArg (fun w => w * ((x : ZMod q) ^ k)⁻¹) hzk
    rw [add_mul, mul_inv_cancel₀ hxk_ne, add_comm] at h1
    exact h1.symm
  rcases hq_div with hqx | hqy | hqz
  · exact OMA.SophieGermain.sophie_germain_div_z hk hko hq hyz hxy.symm hxz.symm
      hkyZ hkzZ hkxZ (by linarith) hqx hno hnk
  · exact OMA.SophieGermain.sophie_germain_div_z hk hko hq hxz.symm hyz.symm hxy
      hkzZ hkxZ hkyZ (by linarith) hqy hno hnk
  · exact OMA.SophieGermain.sophie_germain_div_z hk hko hq hxy hxz hyz
      hkxZ hkyZ hkzZ heq hqz hno hnk
