import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2

/-!
Proof of `Erdos1029.erdos_1029.R2.H1.R2.H1` (Uniform Hypergeometric Vertex-Subsampling Theorem):
double-counts monochromatic `k`-cliques across all `m`-element vertex subsets `t ⊆ Fin M` using
`Finset.card_filter_powersetCard_subset` and `Nat.choose_mul`, then pulls the host graph `H` back
along the order embedding `Fin m ↪ Fin M` onto an `m`-subset attaining at most `B` cliques.
-/

-- Step Erdos1029.erdos_1029.R2.H1.R2.H1: hypothesis H1 of reduction Erdos1029.erdos_1029.R2.H1.R2
-- Credit: @ohaventura (incorporating teammate @PythonProgrammer77's desk notes #981459 and #981757)

open Finset

private lemma count_within {α : Type*} [DecidableEq α]
    (a : Finset (Finset α)) (t : Finset α) :
    (a.filter (· ⊆ t)).card = ∑ s ∈ a, if s ⊆ t then 1 else 0 := by
  rw [← Finset.sum_filter]
  simp

private lemma uniform_subsample {M m k B : ℕ} (a : Finset (Finset (Fin M)))
    (hk : k ≤ m) (hm : m ≤ M) (ha : ∀ s ∈ a, s.card = k)
    (hb : m.choose k * a.card ≤ B * M.choose k) :
    ∃ t ∈ (Finset.univ : Finset (Fin M)).powersetCard m, (a.filter (· ⊆ t)).card ≤ B := by
  classical
  let u := (Finset.univ : Finset (Fin M)).powersetCard m
  have hc : u.card = M.choose m := by simp [u]
  have hd : ∑ t ∈ u, (a.filter (· ⊆ t)).card = a.card * (M - k).choose (m - k) := by
    simp_rw [count_within]
    rw [Finset.sum_comm]
    have hcount (s : Finset (Fin M)) (hs : s ∈ a) :
        (∑ t ∈ u, if s ⊆ t then 1 else 0) = (M - k).choose (m - k) := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, smul_eq_mul, mul_one]
      rw [Finset.card_filter_powersetCard_subset s Finset.univ m (Finset.subset_univ s)
        ((ha s hs).trans_le hk)]
      simp [ha s hs]
    rw [Finset.sum_congr rfl hcount]
    simp
  have hp : 0 < m.choose k := Nat.choose_pos hk
  have hsum : ∑ t ∈ u, (a.filter (· ⊆ t)).card ≤ u.card * B := by
    rw [hd, hc]
    refine Nat.le_of_mul_le_mul_right ?_ hp
    calc
      a.card * (M - k).choose (m - k) * m.choose k
          = (m.choose k * a.card) * (M - k).choose (m - k) := by ring
      _ ≤ (B * M.choose k) * (M - k).choose (m - k) := Nat.mul_le_mul_right _ hb
      _ = M.choose m * B * m.choose k := by
        rw [show M.choose m * B * m.choose k = B * (M.choose m * m.choose k) by ring,
          Nat.choose_mul hk]
        ring
  by_contra bad
  push Not at bad
  have hu : u.Nonempty := Finset.card_pos.mp (hc ▸ Nat.choose_pos hm)
  have hlt := Finset.sum_lt_sum_of_nonempty hu (fun t ht => bad t ht)
  simp only [Finset.sum_const, smul_eq_mul] at hlt
  exact (not_lt_of_ge hsum) hlt

private lemma pullback_mono {m M : ℕ} (e : Fin m ↪ Fin M)
    (H : SimpleGraph (Fin M)) (S : Finset (Fin m))
    (h : (H.comap e).IsClique (S : Set (Fin m)) ∨
      (H.comap e)ᶜ.IsClique (S : Set (Fin m))) :
    H.IsClique (S.map e : Set (Fin M)) ∨ Hᶜ.IsClique (S.map e : Set (Fin M)) := by
  rw [Finset.coe_map]
  rcases h with hc | hc
  · left
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact hc ha hb (ne_of_apply_ne _ hne)
  · right
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hne
    exact ⟨hne, (hc ha hb (ne_of_apply_ne _ hne)).2⟩

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2.H1 := by
  classical
  intro M m k B H hk hm hb
  let a := ((Finset.univ : Finset (Fin M)).powersetCard k).filter
    (fun s : Finset (Fin M) => H.IsClique (s : Set (Fin M)) ∨ Hᶜ.IsClique (s : Set (Fin M)))
  have ha : ∀ s ∈ a, s.card = k := fun s hs => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs).1).2
  obtain ⟨t, ht, hcount⟩ := uniform_subsample a hk hm ha hb
  have ht' := (Finset.mem_powersetCard.mp ht).2
  let e : Fin m ↪ Fin M := (t.orderEmbOfFin ht').toEmbedding
  refine ⟨H.comap e, le_trans ?_ hcount⟩
  apply Finset.card_le_card_of_injOn (Finset.map e) _ (Finset.map_injective e).injOn
  intro S hS
  obtain ⟨hSk, hmono⟩ := Finset.mem_filter.mp hS
  refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _, (Finset.card_map _).trans (Finset.mem_powersetCard.mp hSk).2⟩,
    pullback_mono e H S hmono⟩, ?_⟩
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
  exact t.orderEmbOfFin_mem ht' y
