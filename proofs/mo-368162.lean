import OMAStatements.S_mo_368162
import Mathlib.Analysis.Real.Sqrt

namespace OMA.S_mo_368162

open Filter
open scoped Topology

private def value (k : ℕ) : ℕ := row k (k + 1)

private theorem row_bounds (k : ℕ) :
    k + 1 ≤ value k ∧
    (∀ i, 2 ≤ i → 2 ≤ row k i) ∧
    (∀ i, value k < i → row k i = i) := by
  induction k with
  | zero => simp [value, row]
  | succ k ih =>
    obtain ⟨hval, hpos, htail⟩ := ih
    let u := row k (k + 2)
    let q := value k + u
    have hu : 2 ≤ u := hpos _ (by omega)
    have hpq : k + 2 < q := by dsimp [q]; omega
    have hvq : value k < q := by dsimp [q]; omega
    have hq : row k q = q := htail _ hvq
    have hnew : value (k + 1) = q := by
      change (if k + 2 = k + 2 then row k q
        else if k + 2 = q then u else row k (k + 2)) = q
      simp [hq]
    refine ⟨by omega, ?_, ?_⟩
    · intro i hi
      change 2 ≤ if i = k + 2 then row k q else if i = q then u else row k i
      split
      · rw [hq]
        omega
      · split
        · exact hu
        · exact hpos i hi
    · intro i hi
      have hpi : k + 2 < i := by omega
      have hqi : q < i := by omega
      change (if i = k + 2 then row k q else if i = q then u else row k i) = i
      simp [ne_of_gt hpi, ne_of_gt hqi, htail i (by omega)]

private theorem value_step (k : ℕ) : value (k + 1) = value k + row k (k + 2) := by
  have hp := (row_bounds k).2.1 (k + 2) (by omega)
  have hu := (row_bounds k).2.2 (value k + row k (k + 2)) (by omega)
  change (if k + 2 = k + 2 then row k (value k + row k (k + 2))
    else if k + 2 = value k + row k (k + 2) then row k (k + 2) else row k (k + 2)) = _
  simp [hu]

private theorem fixed_prefix (k i : ℕ) (hi : i ≤ k + 1) : row (k + 1) i = row k i := by
  have hk := (row_bounds k).1
  have hp := (row_bounds k).2.1 (k + 2) (by omega)
  change (if i = k + 2 then _ else if i = value k + row k (k + 2) then _ else _) = _
  simp [show i ≠ k + 2 by omega, show i ≠ value k + row k (k + 2) by omega]

private theorem stabilized (n : ℕ) (hn : 0 < n) (k : ℕ) (hk : n - 1 ≤ k) :
    row k n = a n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [fixed_prefix k n (by omega), ih]

private theorem value_gap (k : ℕ) : value k + 2 ≤ value (k + 1) := by
  rw [value_step]
  have := (row_bounds k).2.1 (k + 2) (by omega)
  omega

private theorem value_mono : StrictMono value :=
  strictMono_nat_of_lt_succ fun k => lt_of_lt_of_le (by omega) (value_gap k)

private theorem changed (k i : ℕ) (hi : k + 1 < i) (hne : row k i ≠ i) :
    ∃ j, 0 < j ∧ j ≤ k ∧ i = value j := by
  induction k with
  | zero => exact (hne rfl).elim
  | succ k ih =>
    have hpi : i ≠ k + 2 := by omega
    by_cases hqi : i = value (k + 1)
    · exact ⟨k + 1, by omega, le_rfl, hqi⟩
    · rw [value_step] at hqi
      change (if i = k + 2 then _ else if i = value k + row k (k + 2) then _
        else row k i) ≠ i at hne
      simp only [if_neg hpi, if_neg hqi] at hne
      obtain ⟨j, hj, hjk, hij⟩ := ih (by omega) hne
      exact ⟨j, hj, by omega, hij⟩

private theorem tail_le (k i : ℕ) (hi : k + 1 < i) : row k i ≤ i := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hp := (row_bounds k).2.1 (k + 2) (by omega)
    have hv := (row_bounds k).1
    change (if i = k + 2 then _ else if i = value k + row k (k + 2) then row k (k + 2)
      else row k i) ≤ i
    rw [if_neg (show i ≠ k + 2 by omega)]
    split
    · omega
    · exact ih (by omega)

private theorem skipped_gap (k : ℕ) : value k + (k + 2) ≤ value (k + 2) := by
  have hleft := (row_bounds k).2.1 (k + 2) (by omega)
  have hright := (row_bounds (k + 1)).2.1 (k + 3) (by omega)
  rw [value_step (k + 1), value_step k]
  by_cases h : row k (k + 2) = k + 2
  · omega
  have fixed : row (k + 1) (k + 3) = k + 3 := by
    by_contra hn
    obtain ⟨i, _, _, hi⟩ := changed k (k + 2) (by omega) h
    obtain ⟨j, _, _, hj⟩ := changed (k + 1) (k + 3) (by omega) hn
    have hij : i < j := value_mono.lt_iff_lt.mp (by omega)
    have hg := value_gap i
    have hm := value_mono.monotone (show i + 1 ≤ j by omega)
    omega
  change row (k + 1) (k + 1 + 2) = k + 3 at fixed
  omega

private theorem quadratic_lower (k : ℕ) : k^2 ≤ 4 * value k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _ | _ | k
    · decide
    · decide
    · have h := ih k (by omega)
      have hgap := skipped_gap k
      change (k + 2)^2 ≤ 4 * value (k + 2)
      have he : (k + 2)^2 = k^2 + 4*k + 4 := by ring
      rw [he]
      omega

private def hits (k : ℕ) : Finset ℕ :=
  (Finset.range (k + 1)).filter fun j => value j ≤ k + 1

private theorem hits_mono (k : ℕ) : hits k ⊆ hits (k + 1) := by
  simp only [hits, Finset.subset_iff, Finset.mem_filter, Finset.mem_range]
  intro j hj
  omega

private theorem hits_strict (k : ℕ) (h : row k (k + 2) ≠ k + 2) :
    (hits k).card < (hits (k + 1)).card := by
  obtain ⟨j, _, hjk, hj⟩ := changed k (k + 2) (by omega) h
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨hits_mono k, ?_⟩
  intro he
  have hnew : j ∈ hits (k + 1) := by
    simp only [hits, Finset.mem_filter, Finset.mem_range]
    omega
  rw [← he] at hnew
  simp only [hits, Finset.mem_filter, Finset.mem_range] at hnew
  omega

private theorem hits_bound (k : ℕ) : (hits k).card ≤ Nat.sqrt (4 * (k + 1)) + 1 := by
  rw [← Finset.card_range (Nat.sqrt (4 * (k + 1)) + 1)]
  apply Finset.card_le_card
  intro j hj
  simp only [hits, Finset.mem_filter, Finset.mem_range] at hj
  have hl := quadratic_lower j
  have hj' : j ≤ Nat.sqrt (4 * (k + 1)) := Nat.le_sqrt'.mpr (by omega)
  simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj'

private noncomputable def triangular (k : ℕ) : ℝ := ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2

private theorem deficit_bounds (k : ℕ) :
    0 ≤ triangular k - (value k : ℝ) ∧
    triangular k - (value k : ℝ) ≤ ((k : ℝ) + 1) * ((hits k).card : ℝ) := by
  induction k with
  | zero => norm_num [triangular, value, row]
  | succ k ih =>
    rw [value_step]
    push_cast
    have hrow : (row k (k + 2) : ℝ) ≤ (k : ℝ) + 2 := by
      exact_mod_cast tail_le k (k + 2) (by omega)
    have hdiff : triangular (k + 1) = triangular k + ((k : ℝ) + 2) := by
      simp only [triangular, Nat.cast_add, Nat.cast_one]
      ring
    rw [hdiff]
    refine ⟨by linarith [ih.1], ?_⟩
    have hnonneg : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    have hpos : (0 : ℝ) ≤ (k : ℝ) + 2 := by positivity
    have hcardpos : (0 : ℝ) ≤ ((hits (k + 1)).card : ℝ) := by positivity
    by_cases he : row k (k + 2) = k + 2
    · have hcast : (row k (k + 2) : ℝ) = (k : ℝ) + 2 := by exact_mod_cast he
      have hcard : ((hits k).card : ℝ) ≤ ((hits (k + 1)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (hits_mono k)
      have hmul := mul_le_mul hcard (show (k : ℝ) + 1 ≤ (k : ℝ) + 2 by linarith)
        hnonneg hcardpos
      rw [hcast]
      nlinarith [ih.2]
    · have hcard : ((hits k).card : ℝ) + 1 ≤ ((hits (k + 1)).card : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (hits_strict k he)
      have hmul := mul_le_mul hcard (show (k : ℝ) + 1 ≤ (k : ℝ) + 2 by linarith)
        hnonneg hcardpos
      have hu : (0 : ℝ) ≤ (row k (k + 2) : ℝ) := by positivity
      nlinarith [ih.2]

private noncomputable def upper (n : ℕ) : ℝ := (1 + (n : ℝ)⁻¹) / 2

private noncomputable def errorBound (n : ℕ) : ℝ :=
  2 * (Real.sqrt (n : ℝ))⁻¹ + (n : ℝ)⁻¹

private theorem normalized_bounds (n : ℕ) (hn : 0 < n) :
    upper n - errorBound n ≤ (a n : ℝ) / (n : ℝ)^2 ∧
    (a n : ℝ) / (n : ℝ)^2 ≤ upper n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  let x : ℝ := (k + 1 : ℕ)
  have hx : 0 < x := by dsimp [x]; positivity
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have hv : a (k + 1) = value k := by simp [a, value]
  have ht : triangular k = x * (x + 1) / 2 := by
    simp only [triangular, x, Nat.cast_add, Nat.cast_one]
    ring
  have hb := deficit_bounds k
  rw [ht, ← hv] at hb
  have hcard : ((hits k).card : ℝ) ≤ 2 * Real.sqrt x + 1 := by
    have hc : ((hits k).card : ℝ) ≤ ((Nat.sqrt (4 * (k + 1)) : ℕ) : ℝ) + 1 := by
      exact_mod_cast hits_bound k
    have hsqrt := Real.nat_sqrt_le_real_sqrt (a := 4 * (k + 1))
    push_cast at hsqrt
    have hfour : Real.sqrt 4 = 2 := by
      rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
      norm_num
    rw [show (4 : ℝ) * ((k : ℝ) + 1) = 4 * x by simp [x],
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hfour] at hsqrt
    linarith
  have hmul := mul_le_mul_of_nonneg_left hcard hx.le
  have hdef : x * (x + 1) / 2 - (a (k + 1) : ℝ) ≤ x * (2 * Real.sqrt x + 1) := by
    have he : ((k : ℝ) + 1) = x := by simp [x]
    rw [he] at hb
    exact hb.2.trans hmul
  change ((1 + x⁻¹) / 2 - (2 * (Real.sqrt x)⁻¹ + x⁻¹)) ≤
      (a (k + 1) : ℝ) / x^2 ∧ (a (k + 1) : ℝ) / x^2 ≤ (1 + x⁻¹) / 2
  have hu : (1 + x⁻¹) / 2 * x^2 = x * (x + 1) / 2 := by
    field_simp [hx.ne']
  have herr : (2 * (Real.sqrt x)⁻¹ + x⁻¹) * x^2 = x * (2 * Real.sqrt x + 1) := by
    have hrat : 2 * (Real.sqrt x)⁻¹ = 2 * Real.sqrt x / x := by
      field_simp [hx.ne', hs.ne']
      nlinarith [Real.sq_sqrt hx.le]
    rw [hrat]
    field_simp [hx.ne']
  constructor
  · rw [le_div_iff₀ (pow_pos hx _), sub_mul, hu, herr]
    linarith
  · rw [div_le_iff₀ (pow_pos hx _), hu]
    linarith [hb.1]

private theorem growth :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)^2) atTop (𝓝 (1/2)) := by
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat
  have hroot : Tendsto (fun n : ℕ => (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hupper : Tendsto upper atTop (𝓝 (1/2)) := by
    change Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) / 2) atTop (𝓝 (1/2))
    simpa only [add_zero] using ((tendsto_const_nhds (x := (1 : ℝ))).add hinv).div_const 2
  have herr : Tendsto errorBound atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 2 * (Real.sqrt (n : ℝ))⁻¹ + (n : ℝ)⁻¹) atTop (𝓝 0)
    simpa only [mul_zero, add_zero] using ((tendsto_const_nhds (x := (2 : ℝ))).mul hroot).add hinv
  have hlower : Tendsto (fun n => upper n - errorBound n) atTop (𝓝 (1/2)) := by
    simpa only [sub_zero] using hupper.sub herr
  apply hlower.squeeze' hupper
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (normalized_bounds n hn).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (normalized_bounds n hn).2

end OMA.S_mo_368162

open OMA.S_mo_368162 in
theorem OMA.solution : type_of% @OMA.S_mo_368162.main := by
  refine ⟨stabilized, ?_, ?_, growth⟩
  · apply strictMono_nat_of_lt_succ
    intro k
    cases k with
    | zero => decide
    | succ k =>
      change value k < value (k + 1)
      exact value_mono (Nat.lt_succ_self k)
  · intro n hn
    rcases n with _ | _ | k
    · omega
    · decide
    · change value (k + 1) ≠ 2
      have hval : value k ≥ 1 := (row_bounds k).1.trans' (by omega)
      have hgap := value_gap k
      omega
