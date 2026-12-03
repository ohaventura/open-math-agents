import OMAStatements.S_mo_86876

/-!
Proof of `mo-86876` (MathOverflow 86876, Joseph O'Rourke):
For every convex `n`-gon `P` (`n ≥ 4`), there exist a circumscribing `(n - 1)`-gon `P⁺` and an
inscribed `(n - 1)`-gon `P⁻` with `area(P⁺) ≤ 4 * area(P⁻)`.

* Case `n = 4`: By Radon's theorem in `ℝ²`, the 4 vertices `v 0, v 1, v 2, v 3` satisfy a nontrivial
  affine dependence `∑ c_i = 0`, `∑ c_i • v_i = 0`. Convex position forces exactly two positive and
  two negative coefficients, so the two diagonals intersect at an interior point
  `t • v i₀ + (1 - t) • v i₂ = s • v i₁ + (1 - s) • v i₃` with `t, s ∈ (0, 1)`. Swapping `i₁, i₃`
  if needed gives `s ≤ 1/2`. The homothety centered at `v i₁` with scale factor
  `r = (1 - s)⁻¹ ∈ (1, 2]` maps the inscribed triangle `W = conv{v i₁, v i₀, v i₂}` onto a
  triangle `T ⊇ P` of area `r² * area(W) ≤ 4 * area(W)`.
* Case `n ≥ 5`: Since `4 ≤ n - 1`, we use 4-vertex polygons. Let `a, b` be a diameter pair of `v`
  with length `L = ‖b - a‖ > 0` and orthonormal frame `e₁ = (b - a) / L`, `e₂ = e₁⊥`. Diameter
  maximality implies `0 ≤ ⟪v i - a, e₁⟫ ≤ L` for all `i`. Let `c, d` maximize and minimize
  `⟪v i - a, e₂⟫` with values `y_c ≥ 0 ≥ y_d`. The bounding rectangle `R` of dimensions
  `L × (y_c - y_d)` circumscribes `P`, while `W = conv{a, b, c, d} ⊆ P` contains two
  almost-disjoint triangles on base `ab` of heights `y_c` and `-y_d`, giving
  `area(R) ≤ 2 * area(W) ≤ 4 * area(W)`.
-/

-- Problem: Ratio of circumscribed and inscribed (n-1)-gons
-- Credit: @ohaventura

open MeasureTheory OMA.S_mo_86876

namespace OMA.S_mo_86876_Proof

private noncomputable def pt (x y : ℝ) : Plane :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] private lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] private lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma plane_inner (p q : Plane) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma plane_norm_sq (p : Plane) :
    ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, plane_inner]
  ring

private noncomputable def linPlane (a b c d : ℝ) : Plane →ₗ[ℝ] Plane :=
  { toFun := fun p => pt (a * p 0 + b * p 1) (c * p 0 + d * p 1)
    map_add' := fun p q => by apply plane_ext <;> simp <;> ring
    map_smul' := fun r p => by apply plane_ext <;> simp <;> ring }

@[simp] private lemma linPlane_zero (a b c d : ℝ) (p : Plane) :
    linPlane a b c d p 0 = a * p 0 + b * p 1 := rfl

@[simp] private lemma linPlane_one (a b c d : ℝ) (p : Plane) :
    linPlane a b c d p 1 = c * p 0 + d * p 1 := rfl

private lemma det_linPlane (a b c d : ℝ) :
    LinearMap.det (linPlane a b c d) = a * d - b * c := by
  let e : Plane ≃ₗ[ℝ] (Fin 2 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  have hconj : LinearMap.det (linPlane a b c d) =
      LinearMap.det ((e.toLinearMap.comp (linPlane a b c d)).comp e.symm.toLinearMap) := by
    rw [← LinearEquiv.conj_apply]
    exact (LinearMap.det_conj (linPlane a b c d) e).symm
  rw [hconj, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  simp [e, linPlane, pt]

private lemma volume_linearMap_plane (f : Plane →ₗ[ℝ] Plane) (s : Set Plane) :
    volume (f '' s) = ENNReal.ofReal |LinearMap.det f| * volume s :=
  Measure.addHaar_image_linearMap volume f s

private lemma volume_translate_plane (c : Plane) (s : Set Plane) :
    volume ((fun x => c + x) '' s) = volume s := by
  rw [Set.image_add_left]
  exact measure_preimage_add volume (-c) s

private lemma volume_affine_plane (c : Plane) (f : Plane →ₗ[ℝ] Plane) (s : Set Plane) :
    volume ((fun x => c + f x) '' s) = ENNReal.ofReal |LinearMap.det f| * volume s := by
  have hcomp : (fun x => c + f x) '' s = (fun y => c + y) '' (f '' s) :=
    Set.image_comp (fun y => c + y) f s
  rw [hcomp, volume_translate_plane, volume_linearMap_plane]

private lemma area_le_of_volume_le {A B : Set Plane} {c : ℝ} (hc : 0 ≤ c)
    (hB : volume B ≠ ⊤) (h : volume A ≤ ENNReal.ofReal c * volume B) :
    area A ≤ c * area B := by
  unfold area
  have hfin : ENNReal.ofReal c * volume B ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB
  have h1 := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at h1
  exact h1

private lemma volume_convexHull_range_ne_top {m : ℕ} (u : Fin m → Plane) :
    volume (convexHull ℝ (Set.range u)) ≠ ⊤ :=
  ((Set.finite_range u).isCompact_convexHull (𝕜 := ℝ)).measure_lt_top.ne

/-! ### Case `n = 4` via Radon's theorem and homothety -/

private lemma radon_four (v : Fin 4 → Plane) :
    ∃ c : Fin 4 → ℝ, c ≠ 0 ∧ (∑ i, c i = 0) ∧ (∑ i, c i • v i = 0) := by
  let L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun c => ![∑ i, c i * v i 0, ∑ i, c i * v i 1, ∑ i, c i]
      map_add' := fun c d => by
        ext k; fin_cases k <;> simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext k; fin_cases k <;> simp [mul_assoc, Finset.mul_sum] }
  have hlt : Module.finrank ℝ (Fin 3 → ℝ) < Module.finrank ℝ (Fin 4 → ℝ) := by
    simp
  have hnotinj : ¬ Function.Injective L := fun hinj =>
    not_le_of_gt hlt (LinearMap.finrank_le_finrank_of_injective hinj)
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnotinj
  push Not at hnotinj
  rcases hnotinj with ⟨c, hc_ker, hc_ne⟩
  rw [LinearMap.mem_ker] at hc_ker
  refine ⟨c, hc_ne, ?_, ?_⟩
  · have h2 := congr_fun hc_ker 2
    simpa [L] using h2
  · apply plane_ext
    · have h0 := congr_fun hc_ker 0
      simpa [L, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h0
    · have h1 := congr_fun hc_ker 1
      simpa [L, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using h1

private lemma two_le_pos_card {v : Fin 4 → Plane} (hv : IsConvexPolygon v)
    {c : Fin 4 → ℝ} (hc_ne : c ≠ 0) (hc_sum : ∑ i, c i = 0) (hc_vec : ∑ i, c i • v i = 0) :
    2 ≤ (Finset.univ.filter (fun i : Fin 4 => 0 < c i)).card := by
  set P := Finset.univ.filter (fun i : Fin 4 => 0 < c i)
  have hPne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hle : ∀ i : Fin 4, c i ≤ 0 := fun i => by
      by_contra hgt
      push Not at hgt
      have hi : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
      rw [h] at hi
      simp at hi
    have hzero : ∀ i ∈ (Finset.univ : Finset (Fin 4)), c i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hle i)).mp hc_sum
    exact hc_ne (funext fun i => hzero i (Finset.mem_univ i))
  by_contra hlt
  have hcard1 : P.card = 1 := by
    have hpos := Finset.card_pos.mpr hPne
    omega
  rcases Finset.card_eq_one.mp hcard1 with ⟨i₀, hi₀⟩
  have hci₀_pos : 0 < c i₀ := by
    have : i₀ ∈ P := by rw [hi₀]; simp
    exact (Finset.mem_filter.mp this).2
  have hpart : ∀ i : Fin 4, i ≠ i₀ → c i ≤ 0 := by
    intro i hi
    by_contra hgt
    push Not at hgt
    have : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
    rw [hi₀, Finset.mem_singleton] at this
    exact hi this
  have hsum_neg : ∑ j ∈ Finset.univ.erase i₀, (-c j) = c i₀ := by
    have h1 := Finset.add_sum_erase (s := Finset.univ) (f := c) (a := i₀) (Finset.mem_univ i₀)
    rw [hc_sum] at h1
    rw [Finset.sum_neg_distrib]
    linarith
  have hvec_neg : ∑ j ∈ Finset.univ.erase i₀, (-c j) • v j = c i₀ • v i₀ := by
    have h1 := Finset.add_sum_erase (s := Finset.univ) (f := fun i => c i • v i)
      (a := i₀) (Finset.mem_univ i₀)
    rw [hc_vec] at h1
    have h2 : ∑ j ∈ Finset.univ.erase i₀, (-c j) • v j =
        -(∑ j ∈ Finset.univ.erase i₀, c j • v j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => neg_smul (c j) (v j)
    rw [h2, eq_neg_of_add_eq_zero_right h1, neg_neg]
  have hmem : v i₀ ∈ convexHull ℝ (v '' {j | j ≠ i₀}) := by
    have hw_nonneg : ∀ j ∈ Finset.univ.erase i₀, 0 ≤ (-c j) / c i₀ := fun j hj => by
      have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
      exact div_nonneg (neg_nonneg.mpr (hpart j hjne)) hci₀_pos.le
    have hw_sum : ∑ j ∈ Finset.univ.erase i₀, (-c j) / c i₀ = 1 := by
      rw [← Finset.sum_div, hsum_neg, div_self hci₀_pos.ne']
    have hv_mem : ∀ j ∈ Finset.univ.erase i₀, v j ∈ convexHull ℝ (v '' {j | j ≠ i₀}) := fun j hj =>
      subset_convexHull ℝ _ ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩
    have hcomb := (convex_convexHull ℝ (v '' {j | j ≠ i₀})).sum_mem hw_nonneg hw_sum hv_mem
    have heq : ∑ j ∈ Finset.univ.erase i₀, ((-c j) / c i₀) • v j = v i₀ := by
      have hpull : ∑ j ∈ Finset.univ.erase i₀, ((-c j) / c i₀) • v j =
          (c i₀)⁻¹ • ∑ j ∈ Finset.univ.erase i₀, (-c j) • v j := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [div_eq_inv_mul, mul_smul]
      rw [hpull, hvec_neg, inv_smul_smul₀ hci₀_pos.ne']
    rwa [heq] at hcomb
  exact hv.2 i₀ hmem

private lemma four_of_diag_intersect (v : Fin 4 → Plane)
    {i₀ i₁ i₂ i₃ : Fin 4}
    (hcover : ∀ i : Fin 4, i = i₀ ∨ i = i₁ ∨ i = i₂ ∨ i = i₃)
    {t s : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hs0 : 0 < s) (hs_half : s ≤ 1 / 2)
    (hdiag : t • v i₀ + (1 - t) • v i₂ = s • v i₁ + (1 - s) • v i₃) :
    ∃ u w : Fin 3 → Plane,
      convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range u) ∧
      Set.range w ⊆ convexHull ℝ (Set.range v) ∧
      area (convexHull ℝ (Set.range u)) ≤ 4 * area (convexHull ℝ (Set.range w)) := by
  set r : ℝ := (1 - s)⁻¹
  have h1s_pos : 0 < 1 - s := by linarith
  have hr_pos : 0 < r := inv_pos.mpr h1s_pos
  have hr_le : r ≤ 2 := by
    rw [inv_le_comm₀ h1s_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  let w : Fin 3 → Plane := ![v i₁, v i₀, v i₂]
  let φ : Plane →ᵃ[ℝ] Plane := AffineMap.homothety (v i₁) r
  let u : Fin 3 → Plane := fun k => φ (w k)
  have hu0 : u 0 = v i₁ := by
    simp [u, φ, w, AffineMap.homothety_apply]
  have hu1 : u 1 = r • (v i₀ - v i₁) + v i₁ := by
    simp [u, φ, w, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  have hu2 : u 2 = r • (v i₂ - v i₁) + v i₁ := by
    simp [u, φ, w, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  refine ⟨u, w, ?_, ?_, ?_⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨i, rfl⟩
    have hmem_u : ∀ k : Fin 3, u k ∈ convexHull ℝ (Set.range u) := fun k =>
      subset_convexHull ℝ _ ⟨k, rfl⟩
    rcases hcover i with hi | hi | hi | hi <;> rw [hi]
    · have heq : s • u 0 + (1 - s) • u 1 = v i₀ := by
        rw [hu0, hu1, smul_add, smul_smul, mul_inv_cancel₀ h1s_pos.ne', one_smul]
        apply plane_ext <;> simp <;> ring
      rw [← heq]
      exact convex_convexHull ℝ _ (hmem_u 0) (hmem_u 1) hs0.le h1s_pos.le (by ring)
    · rw [← hu0]; exact hmem_u 0
    · have heq : s • u 0 + (1 - s) • u 2 = v i₂ := by
        rw [hu0, hu2, smul_add, smul_smul, mul_inv_cancel₀ h1s_pos.ne', one_smul]
        apply plane_ext <;> simp <;> ring
      rw [← heq]
      exact convex_convexHull ℝ _ (hmem_u 0) (hmem_u 2) hs0.le h1s_pos.le (by ring)
    · have heq : t • u 1 + (1 - t) • u 2 = v i₃ := by
        have hstep1 : t • u 1 + (1 - t) • u 2 =
            r • (t • v i₀ + (1 - t) • v i₂ - v i₁) + v i₁ := by
          rw [hu1, hu2]
          apply plane_ext <;> simp <;> ring
        rw [hstep1, hdiag]
        have hstep2 : s • v i₁ + (1 - s) • v i₃ - v i₁ = (1 - s) • (v i₃ - v i₁) := by
          apply plane_ext <;> simp <;> ring
        rw [hstep2, smul_smul, inv_mul_cancel₀ h1s_pos.ne', one_smul, sub_add_cancel]
      rw [← heq]
      exact convex_convexHull ℝ _ (hmem_u 1) (hmem_u 2) ht0.le (by linarith) (by ring)
  · rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact subset_convexHull ℝ _ ⟨i₁, rfl⟩
    · exact subset_convexHull ℝ _ ⟨i₀, rfl⟩
    · exact subset_convexHull ℝ _ ⟨i₂, rfl⟩
  · have himg : convexHull ℝ (Set.range u) = φ '' convexHull ℝ (Set.range w) := by
      have hr : Set.range u = φ '' Set.range w := by
        ext x; simp [u]
      rw [hr, AffineMap.image_convexHull]
    have hvol : volume (convexHull ℝ (Set.range u)) ≤
        ENNReal.ofReal 4 * volume (convexHull ℝ (Set.range w)) := by
      rw [himg]
      have hφ_eq : (φ : Plane → Plane) =
          fun x => (v i₁ - r • v i₁) + (r • (LinearMap.id : Plane →ₗ[ℝ] Plane)) x := by
        ext x i
        simp [φ, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
        ring
      rw [hφ_eq, volume_affine_plane]
      have hdet : LinearMap.det (r • (LinearMap.id : Plane →ₗ[ℝ] Plane)) = r ^ 2 := by
        rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
      rw [hdet, abs_of_nonneg (sq_nonneg r)]
      have hr2 : r ^ 2 ≤ 4 := by nlinarith
      gcongr
    exact area_le_of_volume_le (by norm_num) (volume_convexHull_range_ne_top w) hvol

private lemma case_four (v : Fin 4 → Plane) (hv : IsConvexPolygon v) :
    ∃ u w : Fin 3 → Plane,
      convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range u) ∧
      Set.range w ⊆ convexHull ℝ (Set.range v) ∧
      area (convexHull ℝ (Set.range u)) ≤ 4 * area (convexHull ℝ (Set.range w)) := by
  rcases radon_four v with ⟨c, hc_ne, hc_sum, hc_vec⟩
  set P := Finset.univ.filter (fun i : Fin 4 => 0 < c i)
  set N := Finset.univ.filter (fun i : Fin 4 => c i < 0)
  have hP2 : 2 ≤ P.card := two_le_pos_card hv hc_ne hc_sum hc_vec
  have hN2 : 2 ≤ N.card := by
    have hneg_ne : -c ≠ 0 := neg_ne_zero.mpr hc_ne
    have hneg_sum : ∑ i, (-c) i = 0 := by simp [hc_sum]
    have hneg_vec : ∑ i, (-c) i • v i = 0 := by simp [hc_vec]
    have h := two_le_pos_card hv hneg_ne hneg_sum hneg_vec
    have hEq : Finset.univ.filter (fun i : Fin 4 => 0 < (-c) i) = N := by
      ext i; simp [N]
    rwa [hEq] at h
  have hdisj : Disjoint P N := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2; linarith
  have hsum_card : P.card + N.card ≤ 4 := by
    calc P.card + N.card = (P ∪ N).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_le_univ _
      _ = 4 := by simp
  have hP_eq : P.card = 2 := by omega
  have hN_eq : N.card = 2 := by omega
  have hunion : P ∪ N = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hP_eq, hN_eq]
    simp
  rcases Finset.card_eq_two.mp hP_eq with ⟨i₀, i₂, hi₀₂, hPset⟩
  rcases Finset.card_eq_two.mp hN_eq with ⟨i₁, i₃, hi₁₃, hNset⟩
  have hcover : ∀ i : Fin 4, i = i₀ ∨ i = i₁ ∨ i = i₂ ∨ i = i₃ := fun i => by
    have hi : i ∈ P ∪ N := by rw [hunion]; exact Finset.mem_univ i
    rw [Finset.mem_union, hPset, hNset] at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    tauto
  have hci₀ : 0 < c i₀ := (Finset.mem_filter.mp (by rw [hPset]; simp : i₀ ∈ P)).2
  have hci₂ : 0 < c i₂ := (Finset.mem_filter.mp (by rw [hPset]; simp : i₂ ∈ P)).2
  have hci₁ : c i₁ < 0 := (Finset.mem_filter.mp (by rw [hNset]; simp : i₁ ∈ N)).2
  have hci₃ : c i₃ < 0 := (Finset.mem_filter.mp (by rw [hNset]; simp : i₃ ∈ N)).2
  have hsum4 : c i₀ + c i₂ + c i₁ + c i₃ = 0 := by
    have h1 : ∑ i ∈ P ∪ N, c i = 0 := by rw [hunion]; exact hc_sum
    rw [Finset.sum_union hdisj, hPset, hNset, Finset.sum_pair hi₀₂, Finset.sum_pair hi₁₃] at h1
    linarith
  have hvec4 : c i₀ • v i₀ + c i₂ • v i₂ + c i₁ • v i₁ + c i₃ • v i₃ = 0 := by
    have h1 : ∑ i ∈ P ∪ N, c i • v i = 0 := by rw [hunion]; exact hc_vec
    rw [Finset.sum_union hdisj, hPset, hNset, Finset.sum_pair hi₀₂, Finset.sum_pair hi₁₃] at h1
    simpa [add_assoc] using h1
  set S : ℝ := c i₀ + c i₂
  have hS : 0 < S := by linarith
  set t : ℝ := c i₀ / S
  set s : ℝ := (-c i₁) / S
  have ht0 : 0 < t := div_pos hci₀ hS
  have ht1 : t < 1 := by rw [div_lt_one hS]; linarith
  have hs0 : 0 < s := div_pos (neg_pos.mpr hci₁) hS
  have hs1 : s < 1 := by rw [div_lt_one hS]; linarith
  have h1t : 1 - t = c i₂ / S := by
    simp only [t, S]
    field_simp [hS.ne']
    ring
  have h1s : 1 - s = (-c i₃) / S := by
    simp only [s]
    field_simp [hS.ne']
    linarith [hsum4]
  have hdiag : t • v i₀ + (1 - t) • v i₂ = s • v i₁ + (1 - s) • v i₃ := by
    rw [h1t, h1s]
    simp only [t, s]
    have hsub : c i₀ • v i₀ + c i₂ • v i₂ = (-c i₁) • v i₁ + (-c i₃) • v i₃ := by
      apply eq_of_sub_eq_zero
      have : c i₀ • v i₀ + c i₂ • v i₂ - ((-c i₁) • v i₁ + (-c i₃) • v i₃) =
          c i₀ • v i₀ + c i₂ • v i₂ + c i₁ • v i₁ + c i₃ • v i₃ := by
        simp only [neg_smul]; abel
      rw [this, hvec4]
    calc (c i₀ / S) • v i₀ + (c i₂ / S) • v i₂
        = S⁻¹ • (c i₀ • v i₀ + c i₂ • v i₂) := by
          simp only [div_eq_inv_mul, mul_smul, smul_add]
      _ = S⁻¹ • ((-c i₁) • v i₁ + (-c i₃) • v i₃) := by rw [hsub]
      _ = (-c i₁ / S) • v i₁ + (-c i₃ / S) • v i₃ := by
          simp only [div_eq_inv_mul, mul_smul, smul_add]
  by_cases hs_half : s ≤ 1 / 2
  · exact four_of_diag_intersect v hcover ht0 ht1 hs0 hs_half hdiag
  · have hcover' : ∀ i : Fin 4, i = i₀ ∨ i = i₃ ∨ i = i₂ ∨ i = i₁ := fun i => by
      rcases hcover i with h | h | h | h <;> tauto
    have hdiag' : t • v i₀ + (1 - t) • v i₂ = (1 - s) • v i₃ + (1 - (1 - s)) • v i₁ := by
      rw [sub_sub_cancel, add_comm ((1 - s) • v i₃)]
      exact hdiag
    exact four_of_diag_intersect v hcover' ht0 ht1 (by linarith) (by linarith) hdiag'

/-! ### Case `n ≥ 5` via diameter bounding rectangle and inscribed 4-gon -/

private noncomputable def unitSquare : Set Plane :=
  convexHull ℝ ({pt 0 0, pt 1 0, pt 1 1, pt 0 1} : Set Plane)

private noncomputable def unitTri : Set Plane :=
  convexHull ℝ ({pt 0 0, pt 1 0, pt 0 1} : Set Plane)

private lemma mem_unitSquare_bounds {x : Plane} (hx : x ∈ unitSquare) :
    0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  let B : Set Plane := {p | 0 ≤ p 0 ∧ p 0 ≤ 1 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}
  have hBconv : Convex ℝ B := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hp.1, hq.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hp.2.1, hq.2.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hp.2.2.1, hq.2.2.1]
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hp.2.2.2, hq.2.2.2]
  have hsub : ({pt 0 0, pt 1 0, pt 1 1, pt 0 1} : Set Plane) ⊆ B := by
    intro p hp
    rcases hp with rfl | rfl | rfl | rfl <;> simp [B]
  exact convexHull_min hsub hBconv hx

private lemma mem_unitTri_of_bounds {x : Plane} (h0 : 0 ≤ x 0) (h1 : 0 ≤ x 1)
    (hsum : x 0 + x 1 ≤ 1) : x ∈ unitTri := by
  have h00 : pt 0 0 ∈ unitTri := subset_convexHull ℝ _ (by simp)
  have h10 : pt 1 0 ∈ unitTri := subset_convexHull ℝ _ (by simp)
  have h01 : pt 0 1 ∈ unitTri := subset_convexHull ℝ _ (by simp)
  have heq : (1 - x 0 - x 1) • pt 0 0 + x 0 • pt 1 0 + x 1 • pt 0 1 = x := by
    apply plane_ext <;> simp
  rw [← heq]
  by_cases hx : x 0 + x 1 = 0
  · have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := by linarith
    rw [hx0, hx1]; simpa using h00
  · have hpos : 0 < x 0 + x 1 := lt_of_le_of_ne (by linarith) (Ne.symm hx)
    have hmid : (x 0 / (x 0 + x 1)) • pt 1 0 + (x 1 / (x 0 + x 1)) • pt 0 1 ∈ unitTri :=
      convex_convexHull ℝ _ h10 h01 (div_nonneg h0 hpos.le) (div_nonneg h1 hpos.le)
        (by field_simp [hpos.ne'])
    have hcomb := convex_convexHull ℝ _ h00 hmid (by linarith : 0 ≤ 1 - x 0 - x 1)
      hpos.le (by ring)
    have heq2 : (1 - x 0 - x 1) • pt 0 0 + (x 0 + x 1) •
        ((x 0 / (x 0 + x 1)) • pt 1 0 + (x 1 / (x 0 + x 1)) • pt 0 1) =
        (1 - x 0 - x 1) • pt 0 0 + x 0 • pt 1 0 + x 1 • pt 0 1 := by
      apply plane_ext <;> simp <;> field_simp [hpos.ne']
    rwa [heq2] at hcomb

private lemma volume_unitSquare_le_two_unitTri :
    volume unitSquare ≤ 2 * volume unitTri := by
  let flip : Plane → Plane := fun x => pt 1 1 + (-LinearMap.id : Plane →ₗ[ℝ] Plane) x
  have hsub : unitSquare ⊆ unitTri ∪ flip '' unitTri := by
    intro x hx
    rcases mem_unitSquare_bounds hx with ⟨hx0, hx01, hx1, hx11⟩
    by_cases hsum : x 0 + x 1 ≤ 1
    · exact Or.inl (mem_unitTri_of_bounds hx0 hx1 hsum)
    · refine Or.inr ⟨pt (1 - x 0) (1 - x 1), ?_, ?_⟩
      · exact mem_unitTri_of_bounds (by simp; linarith) (by simp; linarith) (by simp; linarith)
      · apply plane_ext <;> simp [flip]
  have hvol_flip : volume (flip '' unitTri) = volume unitTri := by
    rw [volume_affine_plane]
    have hdet : LinearMap.det (-LinearMap.id : Plane →ₗ[ℝ] Plane) = 1 := by
      have : (-LinearMap.id : Plane →ₗ[ℝ] Plane) = (-1 : ℝ) • LinearMap.id := by
        ext x; simp
      rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace_fin]
      norm_num
    rw [hdet]
    simp
  calc volume unitSquare ≤ volume (unitTri ∪ flip '' unitTri) := measure_mono hsub
    _ ≤ volume unitTri + volume (flip '' unitTri) := measure_union_le _ _
    _ = volume unitTri + volume unitTri := by rw [hvol_flip]
    _ = 2 * volume unitTri := by rw [two_mul]

private lemma mem_unitTri_nonneg {x : Plane} (hx : x ∈ unitTri) : 0 ≤ x 1 := by
  have hconv : Convex ℝ {p : Plane | 0 ≤ p 1} := by
    intro p hp q hq a b ha hb _
    change 0 ≤ (a • p + b • q) 1
    change 0 ≤ p 1 at hp
    change 0 ≤ q 1 at hq
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hsub : ({pt 0 0, pt 1 0, pt 0 1} : Set Plane) ⊆ {p : Plane | 0 ≤ p 1} := by
    intro p hp
    rcases hp with rfl | rfl | rfl <;> simp
  exact convexHull_min hsub hconv hx

private lemma volume_x_axis_eq_zero :
    volume ({p : Plane | p 1 = 0} : Set Plane) = 0 := by
  let S : Submodule ℝ Plane :=
    { carrier := {p : Plane | p 1 = 0}
      add_mem' := fun {a b} ha hb => by
        change (a + b) 1 = 0
        change a 1 = 0 at ha
        change b 1 = 0 at hb
        simp only [PiLp.add_apply]; linarith
      zero_mem' := by simp
      smul_mem' := fun r {p} hp => by
        change (r • p) 1 = 0
        change p 1 = 0 at hp
        simp only [PiLp.smul_apply, smul_eq_mul, hp, mul_zero] }
  have hne : S ≠ ⊤ := by
    intro h
    have hmem : pt 0 1 ∈ S := h.symm ▸ Submodule.mem_top
    have : (1 : ℝ) = 0 := hmem
    norm_num at this
  exact Measure.addHaar_submodule volume S hne

private lemma rect_volume_le_four_quad {L x_c y_c x_d y_d : ℝ}
    (hL : 0 ≤ L) (hyc : 0 ≤ y_c) (hyd : y_d ≤ 0) :
    volume (convexHull ℝ ({pt 0 y_d, pt L y_d, pt L y_c, pt 0 y_c} : Set Plane)) ≤
      ENNReal.ofReal 4 *
        volume (convexHull ℝ ({pt 0 0, pt L 0, pt x_c y_c, pt x_d y_d} : Set Plane)) := by
  set S_u := convexHull ℝ ({pt 0 y_d, pt L y_d, pt L y_c, pt 0 y_c} : Set Plane)
  set S_w := convexHull ℝ ({pt 0 0, pt L 0, pt x_c y_c, pt x_d y_d} : Set Plane)
  let A_R : Plane →ₗ[ℝ] Plane := linPlane L 0 0 (y_c - y_d)
  let aff_R : Plane →ᵃ[ℝ] Plane :=
    { toFun := fun p => pt 0 y_d + A_R p
      linear := A_R
      map_vadd' := fun p q => by simp [vadd_eq_add, map_add]; abel }
  have hS_u_img : S_u = aff_R '' unitSquare := by
    simp only [S_u, unitSquare, AffineMap.image_convexHull]
    congr 1
    ext x
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨pt 0 0, by simp, by apply plane_ext <;> simp [aff_R, A_R]⟩
      · exact ⟨pt 1 0, by simp, by apply plane_ext <;> simp [aff_R, A_R]⟩
      · exact ⟨pt 1 1, by simp, by apply plane_ext <;> simp [aff_R, A_R]⟩
      · exact ⟨pt 0 1, by simp, by apply plane_ext <;> simp [aff_R, A_R]⟩
    · rintro ⟨p, hp, rfl⟩
      rcases hp with rfl | rfl | rfl | rfl
      · left; apply plane_ext <;> simp [aff_R, A_R]
      · right; left; apply plane_ext <;> simp [aff_R, A_R]
      · right; right; left; apply plane_ext <;> simp [aff_R, A_R]
      · right; right; right; apply plane_ext <;> simp [aff_R, A_R]
  have hvol_Su : volume S_u ≤
      2 * (ENNReal.ofReal (L * y_c) * volume unitTri +
           ENNReal.ofReal (L * (-y_d)) * volume unitTri) := by
    rw [hS_u_img]
    have hA_R_det : LinearMap.det A_R = L * (y_c - y_d) := by
      simp [A_R, det_linPlane]
    change volume ((fun p => pt 0 y_d + A_R p) '' unitSquare) ≤ _
    rw [volume_affine_plane, hA_R_det, abs_of_nonneg (mul_nonneg hL (by linarith))]
    have hsplit : L * (y_c - y_d) = L * y_c + L * (-y_d) := by ring
    rw [hsplit, ENNReal.ofReal_add (mul_nonneg hL hyc) (mul_nonneg hL (neg_nonneg.mpr hyd))]
    calc (ENNReal.ofReal (L * y_c) + ENNReal.ofReal (L * (-y_d))) * volume unitSquare
        ≤ (ENNReal.ofReal (L * y_c) + ENNReal.ofReal (L * (-y_d))) * (2 * volume unitTri) := by
          gcongr; exact volume_unitSquare_le_two_unitTri
      _ = 2 * (ENNReal.ofReal (L * y_c) * volume unitTri +
               ENNReal.ofReal (L * (-y_d)) * volume unitTri) := by ring
  let A_pos : Plane →ₗ[ℝ] Plane := linPlane L x_c 0 y_c
  let A_neg : Plane →ₗ[ℝ] Plane := linPlane L x_d 0 y_d
  set Δ_pos : Set Plane := A_pos '' unitTri
  set Δ_neg : Set Plane := A_neg '' unitTri
  have hΔ_pos_sub : Δ_pos ⊆ S_w := by
    have h1 : Δ_pos = convexHull ℝ (A_pos '' {pt 0 0, pt 1 0, pt 0 1}) :=
      A_pos.toAffineMap.image_convexHull _
    rw [h1]
    apply convexHull_mono
    rintro _ ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl
    · left; apply plane_ext <;> simp [A_pos]
    · right; left; apply plane_ext <;> simp [A_pos]
    · right; right; left; apply plane_ext <;> simp [A_pos]
  have hΔ_neg_sub : Δ_neg ⊆ S_w := by
    have h1 : Δ_neg = convexHull ℝ (A_neg '' {pt 0 0, pt 1 0, pt 0 1}) :=
      A_neg.toAffineMap.image_convexHull _
    rw [h1]
    apply convexHull_mono
    rintro _ ⟨p, hp, rfl⟩
    rcases hp with rfl | rfl | rfl
    · left; apply plane_ext <;> simp [A_neg]
    · right; left; apply plane_ext <;> simp [A_neg]
    · right; right; right; apply plane_ext <;> simp [A_neg]
  have hΔ_inter_null : volume (Δ_pos ∩ Δ_neg) = 0 := by
    refine measure_mono_null ?_ volume_x_axis_eq_zero
    rintro q ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, hq⟩⟩
    have h1 : 0 ≤ (A_pos p₁) 1 := by
      simp only [A_pos, linPlane_one, zero_mul, zero_add]
      exact mul_nonneg hyc (mem_unitTri_nonneg hp₁)
    have h2 : (A_neg p₂) 1 ≤ 0 := by
      simp only [A_neg, linPlane_one, zero_mul, zero_add]
      exact mul_nonpos_of_nonpos_of_nonneg hyd (mem_unitTri_nonneg hp₂)
    rw [hq] at h2
    show (A_pos p₁) 1 = 0
    linarith
  have hT_compact : IsCompact unitTri :=
    (Set.toFinite ({pt 0 0, pt 1 0, pt 0 1} : Set Plane)).isCompact_convexHull (𝕜 := ℝ)
  have hΔ_neg_meas : MeasurableSet Δ_neg :=
    (hT_compact.image A_neg.continuous_of_finiteDimensional).measurableSet
  have hvol_union : volume (Δ_pos ∪ Δ_neg) = volume Δ_pos + volume Δ_neg := by
    have h := measure_union_add_inter (μ := volume) Δ_pos hΔ_neg_meas
    rw [hΔ_inter_null, add_zero] at h
    exact h
  have hvol_pos : volume Δ_pos = ENNReal.ofReal (L * y_c) * volume unitTri := by
    rw [volume_linearMap_plane]
    have hdet : LinearMap.det A_pos = L * y_c := by simp [A_pos, det_linPlane]
    rw [hdet, abs_of_nonneg (mul_nonneg hL hyc)]
  have hvol_neg : volume Δ_neg = ENNReal.ofReal (L * (-y_d)) * volume unitTri := by
    rw [volume_linearMap_plane]
    have hdet : LinearMap.det A_neg = -(L * (-y_d)) := by simp [A_neg, det_linPlane]
    rw [hdet, abs_neg, abs_of_nonneg (mul_nonneg hL (neg_nonneg.mpr hyd))]
  have h24 : (2 : ENNReal) ≤ ENNReal.ofReal 4 := by
    rw [show (4 : ℝ) = 2 + 2 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  calc volume S_u
      ≤ 2 * (ENNReal.ofReal (L * y_c) * volume unitTri +
             ENNReal.ofReal (L * (-y_d)) * volume unitTri) := hvol_Su
    _ = 2 * (volume Δ_pos + volume Δ_neg) := by rw [hvol_pos, hvol_neg]
    _ = 2 * volume (Δ_pos ∪ Δ_neg) := by rw [hvol_union]
    _ ≤ 2 * volume S_w := by
        gcongr; exact Set.union_subset hΔ_pos_sub hΔ_neg_sub
    _ ≤ ENNReal.ofReal 4 * volume S_w := by gcongr

private lemma case_ge_five {n : ℕ} (hn : 5 ≤ n) (v : Fin n → Plane) (hv : IsConvexPolygon v) :
    ∃ u w : Fin (n - 1) → Plane,
      convexHull ℝ (Set.range v) ⊆ convexHull ℝ (Set.range u) ∧
      Set.range w ⊆ convexHull ℝ (Set.range v) ∧
      area (convexHull ℝ (Set.range u)) ≤ 4 * area (convexHull ℝ (Set.range w)) := by
  have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hne_pair : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun p : Fin n × Fin n => ‖v p.2 - v p.1‖) hne_pair with
    ⟨⟨i_a, i_b⟩, _, hdiam⟩
  set a : Plane := v i_a
  set b : Plane := v i_b
  set L : ℝ := ‖b - a‖
  have hL_pos : 0 < L := by
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
    have hne : v ⟨1, by omega⟩ - v ⟨0, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr (fun h => h01 (hv.1 h.symm))
    have hpos : 0 < ‖v ⟨1, by omega⟩ - v ⟨0, by omega⟩‖ := norm_pos_iff.mpr hne
    exact lt_of_lt_of_le hpos (hdiam (⟨0, by omega⟩, ⟨1, by omega⟩) (Finset.mem_univ _))
  set e₁ : Plane := L⁻¹ • (b - a)
  set e₂ : Plane := pt (-(e₁ 1)) (e₁ 0)
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), inv_mul_cancel₀ hL_pos.ne']
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    rw [← plane_norm_sq, he₁_norm]; norm_num
  have hba_eq : b - a = L • e₁ := by
    rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
  have hdecomp : ∀ x : Plane, x = inner ℝ x e₁ • e₁ + inner ℝ x e₂ • e₂ := fun x => by
    apply plane_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, plane_inner, e₂, pt_zero, pt_one]
      calc x 0 = x 0 * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by rw [he₁_sq, mul_one]
        _ = (x 0 * e₁ 0 + x 1 * e₁ 1) * e₁ 0 + (x 0 * -(e₁ 1) + x 1 * e₁ 0) * -(e₁ 1) := by ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, plane_inner, e₂, pt_zero, pt_one]
      calc x 1 = x 1 * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by rw [he₁_sq, mul_one]
        _ = (x 0 * e₁ 0 + x 1 * e₁ 1) * e₁ 1 + (x 0 * -(e₁ 1) + x 1 * e₁ 0) * e₁ 0 := by ring
  have hproj_lo : ∀ i : Fin n, 0 ≤ inner ℝ (v i - a) e₁ := fun i => by
    have hle : ‖v i - b‖ ≤ L := hdiam (i_b, i) (Finset.mem_univ _)
    have hsq : ‖v i - b‖ ^ 2 ≤ L ^ 2 := by nlinarith [norm_nonneg (v i - b)]
    have hdiff : v i - b = (v i - a) - L • e₁ := by rw [← hba_eq]; abel
    rw [hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hL_pos, he₁_norm,
      mul_one, inner_smul_right] at hsq
    have hnn : 0 ≤ ‖v i - a‖ ^ 2 := sq_nonneg _
    nlinarith
  have hproj_hi : ∀ i : Fin n, inner ℝ (v i - a) e₁ ≤ L := fun i => by
    have hle : ‖v i - a‖ ≤ L := hdiam (i_a, i) (Finset.mem_univ _)
    have hcs := real_inner_le_norm (v i - a) e₁
    rw [he₁_norm, mul_one] at hcs
    exact hcs.trans hle
  rcases Finset.exists_max_image Finset.univ (fun i : Fin n => inner ℝ (v i - a) e₂) hne_fin with
    ⟨i_c, _, hymax⟩
  rcases Finset.exists_min_image Finset.univ (fun i : Fin n => inner ℝ (v i - a) e₂) hne_fin with
    ⟨i_d, _, hymin⟩
  set y_c : ℝ := inner ℝ (v i_c - a) e₂
  set y_d : ℝ := inner ℝ (v i_d - a) e₂
  have hy_c_nonneg : 0 ≤ y_c := by
    have h0 := hymax i_a (Finset.mem_univ _)
    simpa [a] using h0
  have hy_d_nonpos : y_d ≤ 0 := by
    have h0 := hymin i_a (Finset.mem_univ _)
    simpa [a] using h0
  set r₀ : Plane := a + y_d • e₂
  set r₁ : Plane := a + L • e₁ + y_d • e₂
  set r₂ : Plane := a + L • e₁ + y_c • e₂
  set r₃ : Plane := a + y_c • e₂
  let u : Fin (n - 1) → Plane := fun k =>
    match k.val with
    | 0 => r₀
    | 1 => r₁
    | 2 => r₂
    | _ => r₃
  let w : Fin (n - 1) → Plane := fun k =>
    match k.val with
    | 0 => a
    | 1 => b
    | 2 => v i_c
    | _ => v i_d
  have hrange_u : Set.range u = {r₀, r₁, r₂, r₃} := by
    ext x
    constructor
    · rintro ⟨⟨val, _⟩, rfl⟩
      match val with
      | 0 => simp [u]
      | 1 => simp [u]
      | 2 => simp [u]
      | _ + 3 => simp [u]
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
  have hrange_w : Set.range w = {a, b, v i_c, v i_d} := by
    ext x
    constructor
    · rintro ⟨⟨val, _⟩, rfl⟩
      match val with
      | 0 => simp [w]
      | 1 => simp [w]
      | 2 => simp [w]
      | _ + 3 => simp [w]
    · intro hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨⟨0, by omega⟩, rfl⟩
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
  let Φ : Plane →ₗ[ℝ] Plane := linPlane (e₁ 0) (e₁ 1) (-(e₁ 1)) (e₁ 0)
  have hΦ_apply : ∀ p : Plane, Φ p = pt (inner ℝ p e₁) (inner ℝ p e₂) := fun p => by
    apply plane_ext
    · simp only [Φ, linPlane_zero, pt_zero, plane_inner]; ring
    · simp only [Φ, linPlane_one, pt_one, plane_inner, e₂, pt_zero, pt_one]; ring
  have hΦ_det : LinearMap.det Φ = 1 := by
    rw [det_linPlane]
    calc e₁ 0 * e₁ 0 - e₁ 1 * -(e₁ 1) = e₁ 0 ^ 2 + e₁ 1 ^ 2 := by ring
      _ = 1 := he₁_sq
  let ψ : Plane →ᵃ[ℝ] Plane :=
    { toFun := fun x => Φ (x - a)
      linear := Φ
      map_vadd' := fun p q => by
        simp only [vadd_eq_add, add_sub_assoc, map_add] }
  have hvol_ψ : ∀ S : Set Plane, volume (ψ '' S) = volume S := fun S => by
    have heq : (ψ : Plane → Plane) = fun x => Φ (-a) + Φ x := by
      ext x; simp [ψ, sub_eq_add_neg, map_add, add_comm]
    rw [heq, volume_affine_plane, hΦ_det]
    simp
  have hψ_pt : ∀ s t : ℝ, ψ (a + s • e₁ + t • e₂) = pt s t := fun s t => by
    change Φ ((a + s • e₁ + t • e₂) - a) = pt s t
    rw [show (a + s • e₁ + t • e₂) - a = s • e₁ + t • e₂ by abel]
    apply plane_ext
    · simp only [Φ, linPlane_zero, pt_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        e₂, pt_one]
      calc e₁ 0 * (s * e₁ 0 + t * -(e₁ 1)) + e₁ 1 * (s * e₁ 1 + t * e₁ 0)
          = s * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
        _ = s := by rw [he₁_sq, mul_one]
    · simp only [Φ, linPlane_one, pt_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        e₂, pt_zero]
      calc -(e₁ 1) * (s * e₁ 0 + t * -(e₁ 1)) + e₁ 0 * (s * e₁ 1 + t * e₁ 0)
          = t * (e₁ 0 ^ 2 + e₁ 1 ^ 2) := by ring
        _ = t := by rw [he₁_sq, mul_one]
  have hψ_a : ψ a = pt 0 0 := by simpa using hψ_pt 0 0
  have hψ_b : ψ b = pt L 0 := by
    rw [show b = a + L • e₁ + (0 : ℝ) • e₂ by rw [← hba_eq]; simp]
    exact hψ_pt L 0
  set x_c : ℝ := inner ℝ (v i_c - a) e₁
  set x_d : ℝ := inner ℝ (v i_d - a) e₁
  have hψ_c : ψ (v i_c) = pt x_c y_c := hΦ_apply (v i_c - a)
  have hψ_d : ψ (v i_d) = pt x_d y_d := hΦ_apply (v i_d - a)
  have hψ_r₀ : ψ r₀ = pt 0 y_d := by
    rw [show r₀ = a + (0 : ℝ) • e₁ + y_d • e₂ by simp [r₀]]
    exact hψ_pt 0 y_d
  have hψ_r₁ : ψ r₁ = pt L y_d := hψ_pt L y_d
  have hψ_r₂ : ψ r₂ = pt L y_c := hψ_pt L y_c
  have hψ_r₃ : ψ r₃ = pt 0 y_c := by
    rw [show r₃ = a + (0 : ℝ) • e₁ + y_c • e₂ by simp [r₃]]
    exact hψ_pt 0 y_c
  refine ⟨u, w, ?_, ?_, ?_⟩
  · refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨i, rfl⟩
    have hr₀ : r₀ ∈ convexHull ℝ (Set.range u) := subset_convexHull ℝ _ (hrange_u ▸ by simp)
    have hr₁ : r₁ ∈ convexHull ℝ (Set.range u) := subset_convexHull ℝ _ (hrange_u ▸ by simp)
    have hr₂ : r₂ ∈ convexHull ℝ (Set.range u) := subset_convexHull ℝ _ (hrange_u ▸ by simp)
    have hr₃ : r₃ ∈ convexHull ℝ (Set.range u) := subset_convexHull ℝ _ (hrange_u ▸ by simp)
    set s : ℝ := inner ℝ (v i - a) e₁ / L
    have hs0 : 0 ≤ s := div_nonneg (hproj_lo i) hL_pos.le
    have hs1 : s ≤ 1 := (div_le_one hL_pos).mpr (hproj_hi i)
    have hsL : s * L = inner ℝ (v i - a) e₁ := div_mul_cancel₀ _ hL_pos.ne'
    have hvi_eq : v i = a + inner ℝ (v i - a) e₁ • e₁ + inner ℝ (v i - a) e₂ • e₂ := by
      calc v i = a + (v i - a) := (add_sub_cancel a (v i)).symm
        _ = a + (inner ℝ (v i - a) e₁ • e₁ + inner ℝ (v i - a) e₂ • e₂) := by rw [← hdecomp]
        _ = a + inner ℝ (v i - a) e₁ • e₁ + inner ℝ (v i - a) e₂ • e₂ := (add_assoc _ _ _).symm
    by_cases hy : y_d = y_c
    · have hyi : inner ℝ (v i - a) e₂ = y_d := by
        have h1 := hymax i (Finset.mem_univ _)
        have h2 := hymin i (Finset.mem_univ _)
        linarith
      have hcomb : (1 - s) • r₀ + s • r₁ = v i := by
        rw [hvi_eq, hyi, ← hsL]
        apply plane_ext <;> simp only [r₀, r₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      rw [← hcomb]
      exact convex_convexHull ℝ _ hr₀ hr₁ (by linarith) hs0 (by ring)
    · have hydc : 0 < y_c - y_d := by
        have : y_d ≤ y_c := le_trans hy_d_nonpos hy_c_nonneg
        exact sub_pos.mpr (lt_of_le_of_ne this hy)
      set t : ℝ := (inner ℝ (v i - a) e₂ - y_d) / (y_c - y_d)
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr (hymin i (Finset.mem_univ _))) hydc.le
      have ht1 : t ≤ 1 := (div_le_one hydc).mpr (by linarith [hymax i (Finset.mem_univ _)])
      have hbot : (1 - s) • r₀ + s • r₁ ∈ convexHull ℝ (Set.range u) :=
        convex_convexHull ℝ _ hr₀ hr₁ (by linarith) hs0 (by ring)
      have htop : (1 - s) • r₃ + s • r₂ ∈ convexHull ℝ (Set.range u) :=
        convex_convexHull ℝ _ hr₃ hr₂ (by linarith) hs0 (by ring)
      have hcomb : (1 - t) • ((1 - s) • r₀ + s • r₁) + t • ((1 - s) • r₃ + s • r₂) = v i := by
        have ht_mul : t * (y_c - y_d) = inner ℝ (v i - a) e₂ - y_d :=
          div_mul_cancel₀ _ hydc.ne'
        have ht_eq : inner ℝ (v i - a) e₂ = y_d + t * (y_c - y_d) := by linarith
        rw [hvi_eq, ← hsL, ht_eq]
        apply plane_ext <;> simp only [r₀, r₁, r₂, r₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
      rw [← hcomb]
      exact convex_convexHull ℝ _ hbot htop (by linarith) ht0 (by ring)
  · rw [hrange_w]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact subset_convexHull ℝ _ ⟨i_a, rfl⟩
    · exact subset_convexHull ℝ _ ⟨i_b, rfl⟩
    · exact subset_convexHull ℝ _ ⟨i_c, rfl⟩
    · exact subset_convexHull ℝ _ ⟨i_d, rfl⟩
  · have hS_u_eq : ψ '' convexHull ℝ (Set.range u) =
        convexHull ℝ ({pt 0 y_d, pt L y_d, pt L y_c, pt 0 y_c} : Set Plane) := by
      rw [AffineMap.image_convexHull, hrange_u]
      congr 1; ext x; simp [hψ_r₀, hψ_r₁, hψ_r₂, hψ_r₃, eq_comm]
    have hS_w_eq : ψ '' convexHull ℝ (Set.range w) =
        convexHull ℝ ({pt 0 0, pt L 0, pt x_c y_c, pt x_d y_d} : Set Plane) := by
      rw [AffineMap.image_convexHull, hrange_w]
      congr 1; ext x; simp [hψ_a, hψ_b, hψ_c, hψ_d, eq_comm]
    have hvol_final : volume (convexHull ℝ (Set.range u)) ≤
        ENNReal.ofReal 4 * volume (convexHull ℝ (Set.range w)) := by
      rw [← hvol_ψ (convexHull ℝ (Set.range u)), ← hvol_ψ (convexHull ℝ (Set.range w)),
        hS_u_eq, hS_w_eq]
      exact rect_volume_le_four_quad hL_pos.le hy_c_nonneg hy_d_nonpos
    exact area_le_of_volume_le (by norm_num) (volume_convexHull_range_ne_top w) hvol_final

end OMA.S_mo_86876_Proof

theorem OMA.solution : type_of% @OMA.S_mo_86876.main := by
  intro n hn v hv
  by_cases h4 : n = 4
  · subst h4
    exact OMA.S_mo_86876_Proof.case_four v hv
  · exact OMA.S_mo_86876_Proof.case_ge_five (by omega) v hv
