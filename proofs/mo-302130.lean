import OMAStatements.S_mo_302130

namespace OMA.S_mo_302130

open Finset Matrix

private theorem choose_two_three (n : ℕ) (hn : 3 ≤ n) :
    (n : ℤ) ∣ (n.choose 2 : ℤ) * (n.choose 3 : ℤ) := by
  have h₂ : (n.choose 2 : ℤ) * 2 = n * ((n : ℤ) - 1) := by
    have h := Nat.choose_succ_right_eq n 1
    simp only [Nat.choose_one_right] at h
    have hcast := congrArg (fun a : ℕ => (a : ℤ)) h
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at hcast
    exact hcast
  have h₃ : (n.choose 3 : ℤ) * 3 = (n.choose 2 : ℤ) * ((n : ℤ) - 2) := by
    have hcast := congrArg (fun a : ℕ => (a : ℤ)) (Nat.choose_succ_right_eq n 2)
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)] at hcast
    exact hcast
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk' : (n : ℤ) = 2 * (k : ℤ) := by exact_mod_cast (show n = 2*k by omega)
    have ha : (n.choose 2 : ℤ) = (k : ℤ) * ((n : ℤ) - 1) := by
      have hh : (n : ℤ) * ((n : ℤ) - 1) = 2 * ((k : ℤ) * ((n : ℤ) - 1)) := by
        nth_rw 1 [hk']
        ring
      rw [hh] at h₂
      omega
    have hd : (2 : ℤ) ∣ (n.choose 3 : ℤ) * 3 := by
      rw [h₃]
      exact dvd_mul_of_dvd_right (show (2 : ℤ) ∣ (n : ℤ) - 2 from ⟨(k : ℤ) - 1, by omega⟩) _
    obtain ⟨q, hq⟩ := hd
    have hb : (n.choose 3 : ℤ) = 2 * ((n.choose 3 : ℤ) / 2) := by omega
    refine ⟨((n : ℤ) - 1) * ((n.choose 3 : ℤ) / 2), ?_⟩
    calc
      (n.choose 2 : ℤ) * (n.choose 3 : ℤ) =
          (2 * (k : ℤ)) * (((n : ℤ) - 1) * ((n.choose 3 : ℤ) / 2)) := by
        nth_rw 1 [hb]
        rw [ha]
        ring
      _ = _ := by rw [← hk']
  · have hk' : (n : ℤ) - 1 = 2 * (k : ℤ) := by
      have h : (n : ℤ) = 2 * (k : ℤ) + 1 := by exact_mod_cast (show n = 2*k+1 by omega)
      omega
    have ha : (n.choose 2 : ℤ) = (n : ℤ) * k := by
      rw [hk'] at h₂
      nlinarith [h₂]
    exact dvd_mul_of_dvd_left ⟨_, ha⟩ _

private theorem choose_erase_dvd (n : ℕ) (hn : 5 ≤ n) (i : Fin (n + 1)) :
    (n : ℤ)^2 ∣ ∏ j ∈ univ.erase i, (n.choose j.val : ℤ) := by
  let i₁ : Fin (n + 1) := ⟨1, by omega⟩
  let i₂ : Fin (n + 1) := ⟨2, by omega⟩
  let i₃ : Fin (n + 1) := ⟨3, by omega⟩
  let iₙ : Fin (n + 1) := ⟨n - 1, by omega⟩
  have h₁ : (n.choose i₁.val : ℤ) = n := by simp [i₁]
  have hₙ : (n.choose iₙ.val : ℤ) = n := by
    change (n.choose (n - 1) : ℤ) = n
    rw [Nat.choose_symm (show 1 ≤ n by omega), Nat.choose_one_right]
  have ne₁ₙ : i₁ ≠ iₙ := by
    intro h
    have e : 1 = n-1 := congrArg Fin.val h
    omega
  by_cases hi : i = i₁ ∨ i = iₙ
  · let j := if i = i₁ then iₙ else i₁
    have hj : (n.choose j.val : ℤ) = n := by dsimp [j]; split <;> assumption
    have hji : j ≠ i := by
      rcases hi with rfl | rfl
      · simpa [j] using ne₁ₙ.symm
      · simpa [j, ne₁ₙ.symm] using ne₁ₙ
    have hj₂ : j ≠ i₂ := by
      intro h
      have he := congrArg Fin.val h
      dsimp [j] at he
      split at he
      · have e : n - 1 = 2 := he
        omega
      · have e : 1 = 2 := he
        omega
    have hj₃ : j ≠ i₃ := by
      intro h
      have he := congrArg Fin.val h
      dsimp [j] at he
      split at he
      · have e : n - 1 = 3 := he
        omega
      · have e : 1 = 3 := he
        omega
    have h₂₃ : i₂ ≠ i₃ := by
      intro h
      have e : (2 : ℕ) = 3 := congrArg Fin.val h
      omega
    have h₂i : i₂ ≠ i := by
      intro h
      subst i
      rcases hi with h | h
      · have e : 2 = 1 := congrArg Fin.val h
        omega
      · have e : 2 = n - 1 := congrArg Fin.val h
        omega
    have h₃i : i₃ ≠ i := by
      intro h
      subst i
      rcases hi with h | h
      · have e : 3 = 1 := congrArg Fin.val h
        omega
      · have e : 3 = n - 1 := congrArg Fin.val h
        omega
    have hsub : ({j, i₂, i₃} : Finset (Fin (n + 1))) ⊆ univ.erase i := by
      simp [Finset.insert_subset_iff, hji, h₂i, h₃i]
    have hprod : (n : ℤ)^2 ∣ ∏ x ∈ ({j, i₂, i₃} : Finset _), (n.choose x.val : ℤ) := by
      rw [prod_insert (by simp [hj₂, hj₃]), prod_insert (by simp [h₂₃]), prod_singleton, hj,
        pow_two]
      exact mul_dvd_mul dvd_rfl (choose_two_three n (by omega))
    exact hprod.trans (prod_dvd_prod_of_subset _ _ _ hsub)
  · have hsub : ({i₁, iₙ} : Finset (Fin (n + 1))) ⊆ univ.erase i := by
      push Not at hi
      simp [Finset.insert_subset_iff, hi.1.symm, hi.2.symm]
    have hprod : (n : ℤ)^2 ∣ ∏ x ∈ ({i₁, iₙ} : Finset _), (n.choose x.val : ℤ) := by
      rw [prod_insert (by simp [ne₁ₙ]), prod_singleton, h₁, hₙ, pow_two]
    exact hprod.trans (prod_dvd_prod_of_subset _ _ _ hsub)

private theorem determinant_dvd (n : ℕ) (hn : 5 ≤ n) : (n : ℤ)^2 ∣ a n := by
  let I := Fin (n + 1)
  let A : Matrix I I ℤ := fun i k => (i.val : ℤ) ^ k.val
  let B : Matrix I I ℤ := fun k j => (j.val : ℤ) ^ (n - k.val)
  let C : Matrix I I ℤ := diagonal fun k => (n.choose k.val : ℤ)
  let H : Matrix I I ℤ := fun i j => ((i.val : ℤ) + j.val) ^ n
  have hmul : A * C * B = H := by
    ext i j
    change (A * C * B) i j = ((i.val : ℤ) + j.val)^n
    rw [Matrix.mul_apply, add_pow, ← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    change (A * diagonal (fun x : I => (n.choose x.val : ℤ))) i k * B k j = _
    rw [Matrix.mul_diagonal]
    dsimp [A, B]
    ring
  have hC (i j : I) : (n : ℤ)^2 ∣ C.adjugate i j := by
    dsimp [C]
    rw [adjugate_diagonal]
    by_cases h : i = j
    · subst j
      simpa using choose_erase_dvd n hn i
    · simp [diagonal_apply_ne _ h]
  have hH (i j : I) : (n : ℤ)^2 ∣ H.adjugate i j := by
    rw [← hmul, adjugate_mul_distrib, adjugate_mul_distrib]
    simp only [Matrix.mul_apply]
    exact dvd_sum fun k _ => dvd_mul_of_dvd_right
      (dvd_sum fun l _ => dvd_mul_of_dvd_left (hC k l) _) _
  have hlast := hH (Fin.last n) (Fin.last n)
  rw [adjugate_fin_succ_eq_det_submatrix] at hlast
  simp only [Fin.val_last, Fin.succAbove_last, ← two_mul n, pow_mul, neg_one_sq, one_pow,
    one_mul] at hlast
  exact hlast

end OMA.S_mo_302130

open OMA.S_mo_302130 in
theorem OMA.solution : type_of% @OMA.S_mo_302130.main := by
  intro n hn
  by_cases h : 5 ≤ n
  · exact determinant_dvd n h
  · interval_cases n <;> decide
