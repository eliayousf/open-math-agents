import OMAStatements.S_oeis_a145281

open OMA.S_oeis_a145281

private theorem ceil_bounds (n : ℕ) (hn : 0 < n) :
    (ceilSqrt n - 1)^2 < n ∧ n ≤ ceilSqrt n ^ 2 := by
  unfold ceilSqrt
  rw [if_neg (by omega)]
  constructor
  · simp only [Nat.add_sub_cancel]
    have h := Nat.sqrt_le' (n-1)
    omega
  · have h := Nat.lt_succ_sqrt' (n-1)
    simp only [Nat.succ_eq_add_one] at h
    omega

private theorem ceil_unique (n a : ℕ) (ha : 0 < a)
    (hl : (a-1)^2 < n) (hu : n ≤ a^2) : ceilSqrt n = a := by
  have hn : 0 < n := by omega
  have h₁ : a-1 ≤ Nat.sqrt (n-1) := Nat.le_sqrt'.mpr (by omega)
  have h₂ : Nat.sqrt (n-1) < a := Nat.sqrt_lt'.mpr (by omega)
  unfold ceilSqrt
  rw [if_neg (by omega)]
  omega

private theorem square_root_gap (p : ℕ) (hp : p.Prime) (hp₃ : 3 ≤ p) :
    (Nat.sqrt (2*p))^2 < 2*p := by
  let s := Nat.sqrt (2*p)
  change s^2 < 2*p
  have hlo : s^2 ≤ 2*p := Nat.sqrt_le' _
  have hsp : s < p := Nat.sqrt_lt'.mpr (by nlinarith)
  have hs : 0 < s := by
    have he : 1 ≤ s := Nat.le_sqrt'.mpr (show 1^2 ≤ 2*p by omega)
    omega
  by_contra! he
  have heq : s^2 = 2*p := by omega
  have hdiv : p ∣ s*s := by
    rw [← pow_two, heq, mul_comm]
    exact dvd_mul_right _ _
  have hd : p ∣ s := (hp.dvd_mul.mp hdiv).elim id id
  have := Nat.le_of_dvd hs hd
  omega

private theorem threshold_data (p : ℕ) (hp : p.Prime) (h₇ : 7 ≤ p) :
    3 ≤ threshold p ∧ threshold p ≤ p - 2 ∧ (threshold p) % 2 = 1 := by
  have hpodd := hp.eq_two_or_odd'.resolve_left (by omega)
  let s := Nat.sqrt (2*p)
  have hs : 2 ≤ s := Nat.le_sqrt'.mpr (by omega)
  have hsq : s^2 ≤ 2*p := Nat.sqrt_le' _
  have hsbound : 2*s ≤ p-1 := by
    by_contra! ht
    have hge : p+1 ≤ 2*s := by obtain ⟨u, hu⟩ := hpodd; omega
    have hpow := Nat.pow_le_pow_left hge 2
    have hp7 := Nat.mul_le_mul_right p h₇
    nlinarith
  unfold threshold
  rw [if_neg (by omega)]
  obtain ⟨u, hu⟩ := hpodd
  change 3 ≤ p+2-2*s ∧ p+2-2*s ≤ p-2 ∧ (p+2-2*s)%2 = 1
  omega

private theorem passes_same_parity (p q : ℕ) (hp : p.Prime) (h₇ : 7 ≤ p)
    (hq : threshold p ≤ q) (hqp : q ≤ p) (hodd : q % 2 = 1) : passes p q := by
  have hpodd := hp.eq_two_or_odd'.resolve_left (by omega)
  let s := Nat.sqrt (2*p)
  let b := (p-q)/2
  let a := p-b
  have hqp' : q + 2*b = p := by obtain ⟨u, hu⟩ := hpodd; dsimp [b]; omega
  have hpa : a+b = p := by dsimp [a]; omega
  have ha : 0 < a := by omega
  have hbs : b+1 ≤ s := by
    unfold threshold at hq
    rw [if_neg (by omega)] at hq
    change p+2-2*s ≤ q at hq
    omega
  have hg := square_root_gap p hp (by omega)
  have hbsq : (b+1)^2 < 2*p := (Nat.pow_le_pow_left hbs 2).trans_lt hg
  have hag : (a:ℤ) = (p:ℤ)-(b:ℤ) := by omega
  have hqg : (q:ℤ) = (p:ℤ)-2*(b:ℤ) := by omega
  have hprod : p*q + b^2 = a^2 := by
    exact_mod_cast (show (p:ℤ)*(q:ℤ)+(b:ℤ)^2=(a:ℤ)^2 by rw [hag, hqg]; ring)
  have hlow : (a-1)^2 < p*q := by
    have hei : ((a-1:ℕ):ℤ) = (a:ℤ)-1 := Nat.cast_sub (by omega)
    zify at hbsq ⊢
    rw [hei, hag, hqg]
    nlinarith [hbsq]
  unfold passes
  rw [ceil_unique _ _ ha hlow (by omega)]
  exact (isSquare_iff_exists_sq _).mpr ⟨b, by omega⟩

private theorem only_multiple_below_twice {p u : ℕ} (hu : 0 < u) (hut : u < 2*p)
    (hd : p ∣ u) : u = p := by
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := by intro h; simp [h] at hu
  have hk' : k < 2 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left p h
    omega
  have : k = 1 := by omega
  simp [this]

private theorem threshold_lower (p q : ℕ) (hp : p.Prime) (h₇ : 7 ≤ p)
    (hq : 0 < q) (hpass : passes p q) : threshold p ≤ q := by
  by_contra! hqsmall
  have hThreshold := (threshold_data p hp h₇).2.1
  have hpq : 0 < p*q := Nat.mul_pos (by omega) hq
  let r := ceilSqrt (p*q)
  have hceil : (r-1)^2 < p*q ∧ p*q ≤ r^2 := ceil_bounds _ hpq
  have hqle : q ≤ p-2 := by omega
  have hstrict : p*(p-2) < (p-1)^2 := by
    zify [show 2 ≤ p by omega, show 1 ≤ p by omega]
    nlinarith
  have hrp : r < p := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left (show p-1 ≤ r-1 by omega) 2
    exact (not_lt_of_ge (hpow.trans hceil.1.le)) ((Nat.mul_le_mul_left p hqle).trans_lt hstrict)
  obtain ⟨d, hd⟩ := hpass.exists_sq
  change r^2-p*q = d^2 at hd
  have hsum : p*q+d^2 = r^2 := by omega
  have hdr : d < r := by
    by_contra! hf
    have he := Nat.pow_le_pow_left hf 2
    omega
  have hfac : (r-d)*(r+d) = p*q := by
    zify [hdr.le] at hsum ⊢
    nlinarith
  have hdiv : p ∣ (r-d)*(r+d) := by rw [hfac]; exact dvd_mul_right _ _
  have hpd : p ∣ r+d := (hp.dvd_mul.mp hdiv).resolve_left (by
    intro hf
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hdr) hf
    omega)
  have hEq : r+d = p := only_multiple_below_twice (by omega) (by omega) hpd
  rw [hEq, mul_comm p q] at hfac
  have hEq' : r-d = q := Nat.eq_of_mul_eq_mul_right (by omega) hfac
  have hrZ : (r:ℤ) = (p:ℤ)-(d:ℤ) := by omega
  have hqZ : (q:ℤ) = (p:ℤ)-2*(d:ℤ) := by omega
  have hlt := hceil.1
  have hsquare : (d+1)^2 < 2*p := by
    zify [show 1≤r by omega] at hlt ⊢
    rw [hrZ, hqZ] at hlt
    nlinarith
  have hs : d+1 ≤ Nat.sqrt (2*p) := Nat.le_sqrt'.mpr hsquare.le
  unfold threshold at hqsmall
  rw [if_neg (by omega)] at hqsmall
  omega

private theorem large_prime_statement (p : ℕ) (hp : p.Prime) (h₇ : 7 ≤ p) :
    IsLeast {q : ℕ | 0 < q ∧ passes p q} (threshold p) ∧
    (∃ q : ℕ, IsLeast {r : ℕ | r.Prime ∧ passes p r} q ∧
      IsLeast {r : ℕ | r.Prime ∧ threshold p ≤ r ∧ (p = 2 ∨ 2 < r)} q) ∧
    ((∃ q : ℕ, IsLeast {r : ℕ | r.Prime ∧ passes p r} q ∧
      IsLeast {r : ℕ | r.Prime ∧ threshold p ≤ r} q) ↔ p ≠ 3 ∧ p ≠ 5) := by
  obtain ⟨hmin, hmax, hodd⟩ := threshold_data p hp h₇
  have pBound : threshold p ≤ p := by omega
  let S : Set ℕ := {q | q.Prime ∧ threshold p ≤ q}
  have hpS : p ∈ S := ⟨hp, pBound⟩
  let q := sInf S
  have hs : IsLeast S q := isLeast_csInf ⟨p, hpS⟩
  have hqPrime : q.Prime := hs.1.1
  have hqLower : threshold p ≤ q := hs.1.2
  have hqlarge : 2 < q := by omega
  have hqUpper : q ≤ p := hs.2 hpS
  have hqOdd : q % 2 = 1 := by
    obtain ⟨k, hk⟩ := hqPrime.eq_two_or_odd'.resolve_left (by omega)
    omega
  have hqPass := passes_same_parity p q hp h₇ hqLower hqUpper hqOdd
  have hqLeast : IsLeast {r : ℕ | r.Prime ∧ passes p r} q := by
    refine ⟨⟨hqPrime, hqPass⟩, ?_⟩
    intro r hr
    exact hs.2 ⟨hr.1, threshold_lower p r hp h₇ hr.1.pos hr.2⟩
  refine ⟨⟨⟨by omega, passes_same_parity p _ hp h₇ le_rfl pBound hodd⟩,
    fun r hr => threshold_lower p r hp h₇ hr.1 hr.2⟩, ?_, ?_⟩
  · refine ⟨q, hqLeast, ⟨⟨hqPrime, hqLower, Or.inr hqlarge⟩, ?_⟩⟩
    intro r hr
    exact hs.2 ⟨hr.1, hr.2.1⟩
  · exact ⟨fun _ => ⟨by omega, by omega⟩, fun _ => ⟨q, hqLeast, hs⟩⟩

private theorem not_small_square (v : ℕ) (hv : v = 2 ∨ v = 3 ∨ v = 6) : ¬ IsSquare v := by
  intro h
  obtain ⟨d, hd⟩ := h.exists_sq
  have hroot : d ≤ Nat.sqrt v := Nat.le_sqrt'.mpr (by omega)
  have hlarge : Nat.sqrt v < 3 := Nat.sqrt_lt'.mpr (by omega)
  have hdle : d ≤ 2 := by omega
  interval_cases d <;> norm_num at hd <;> omega

private theorem exceptional_prime_statement (p : ℕ) (hp : p = 3 ∨ p = 5) :
    IsLeast {q : ℕ | 0 < q ∧ passes p q} (threshold p) ∧
    (∃ q : ℕ, IsLeast {r : ℕ | r.Prime ∧ passes p r} q ∧
      IsLeast {r : ℕ | r.Prime ∧ threshold p ≤ r ∧ (p = 2 ∨ 2 < r)} q) ∧
    ((∃ q : ℕ, IsLeast {r : ℕ | r.Prime ∧ passes p r} q ∧
      IsLeast {r : ℕ | r.Prime ∧ threshold p ≤ r} q) ↔ p ≠ 3 ∧ p ≠ 5) := by
  have ht : threshold p = 1 := by rcases hp with rfl | rfl <;> decide +kernel
  have h1 : passes p 1 := by
    rcases hp with rfl | rfl
    · exact (isSquare_iff_exists_sq _).mpr ⟨1, by decide +kernel⟩
    · exact (isSquare_iff_exists_sq _).mpr ⟨2, by decide +kernel⟩
  have h3 : passes p 3 := by
    rcases hp with rfl | rfl
    · exact (isSquare_iff_exists_sq _).mpr ⟨0, by decide +kernel⟩
    · exact (isSquare_iff_exists_sq _).mpr ⟨1, by decide +kernel⟩
  have h2 : ¬ passes p 2 := by
    rcases hp with rfl | rfl
    · have hgap : ceilSqrt (3 * 2) ^ 2 - 3 * 2 = 3 := by decide +kernel
      unfold passes
      rw [hgap]
      exact not_small_square 3 (by decide)
    · have hgap : ceilSqrt (5 * 2) ^ 2 - 5 * 2 = 6 := by decide +kernel
      unfold passes
      rw [hgap]
      exact not_small_square 6 (by decide)
  have hleast : IsLeast {r : ℕ | r.Prime ∧ passes p r} 3 := by
    refine ⟨⟨by decide, h3⟩, ?_⟩
    intro r hr
    have hr2 := hr.1.two_le
    by_contra! h
    have : r = 2 := by omega
    exact h2 (this ▸ hr.2)
  rw [ht]
  refine ⟨⟨⟨by decide, h1⟩, fun r hr => hr.1⟩,
    ⟨3, hleast, ⟨⟨by decide, by decide, Or.inr (by decide)⟩, ?_⟩⟩, ?_⟩
  · intro r hr
    rcases hr.2.2 with h | h
    · omega
    · exact h
  · constructor
    · rintro ⟨q, hqGood, hqOrd⟩
      have hle : q ≤ 2 := hqOrd.2 (show (2 : ℕ).Prime ∧ 1 ≤ 2 from ⟨by decide, by decide⟩)
      have hge := hqGood.1.1.two_le
      have hq : q = 2 := by omega
      exact False.elim (h2 (hq ▸ hqGood.1.2))
    · intro h
      omega

theorem OMA.solution : type_of% @OMA.S_oeis_a145281.main := by
  intro p hp
  by_cases h₇ : 7 ≤ p
  · exact large_prime_statement p hp h₇
  have hlo := hp.two_le
  by_cases h2 : p = 2
  · subst p
    have ht : threshold 2 = 2 := by decide
    have hpass : passes 2 2 := (isSquare_iff_exists_sq _).mpr ⟨0, by decide +kernel⟩
    have hfail : ¬ passes 2 1 := not_small_square 2 (by decide)
    have hleast : IsLeast {r : ℕ | r.Prime ∧ passes 2 r} 2 :=
      ⟨⟨by decide, hpass⟩, fun r hr => hr.1.two_le⟩
    rw [ht]
    refine ⟨⟨⟨by decide, hpass⟩, ?_⟩,
      ⟨2, hleast, ⟨⟨by decide, le_rfl, Or.inl rfl⟩, fun r hr => hr.2.1⟩⟩, ?_⟩
    · intro r hr
      by_contra! h
      have hr' : r = 1 := by exact Nat.le_antisymm (by omega) hr.1
      exact hfail (hr' ▸ hr.2)
    · exact ⟨fun _ => by decide, fun _ => ⟨2, hleast, ⟨⟨by decide, le_rfl⟩, fun r hr => hr.2⟩⟩⟩
  · apply exceptional_prime_statement p
    have h4 : p ≠ 4 := by intro h; subst p; norm_num at hp
    have h6 : p ≠ 6 := by intro h; subst p; norm_num at hp
    omega
