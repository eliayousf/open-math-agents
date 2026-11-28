import OMAStatements.S_oeis_a225665

namespace OMA.S_oeis_a225665

private theorem bump_nil (n : ℕ) : bump n [] = List.replicate n 0 ++ [1] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bump, List.replicate_succ, ih]

private theorem hist_replicate_one (n : ℕ) :
    histogram (List.replicate (n + 1) 1) = [0, n + 1] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change bump 1 (histogram (List.replicate (n + 1) 1)) = _
    rw [ih]
    rfl

private theorem hist_zero_high (n : ℕ) :
    histogram [0, n + 4] = 1 :: (List.replicate (n + 3) 0 ++ [1]) := by
  change bump 0 (bump (n + 4) []) = _
  rw [bump_nil, List.replicate_succ]
  rfl

private theorem hist_zero_prefix (k : ℕ) (v : List ℕ) (a : ℕ) (w : List ℕ)
    (h : histogram v = a :: w) :
    histogram (List.replicate k 0 ++ v) = (a + k) :: w := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    change bump 0 (histogram (List.replicate k 0 ++ v)) = _
    rw [ih]
    rfl

private theorem hist_ones_at_ends (k : ℕ) :
    histogram (1 :: (List.replicate k 0 ++ [1])) = [k, 2] := by
  change bump 1 (histogram (List.replicate k 0 ++ [1])) = _
  rw [hist_zero_prefix k [1] 0 [1] (by rfl), zero_add]
  rfl

private theorem hist_high_two (n : ℕ) :
    histogram [n + 3, 2] = 0 :: 0 :: 1 :: (List.replicate n 0 ++ [1]) := by
  change 0 :: 0 :: 1 :: bump n [] = _
  rw [bump_nil]

-- Two iterations decrement the larger first entry without changing the second.
private theorem hist_step_two (n : ℕ) : (histogram^[2]) [n + 3, 2] = [n + 2, 2] := by
  change histogram (histogram [n + 3, 2]) = _
  rw [hist_high_two]
  change bump 0 (bump 0 (histogram (1 :: (List.replicate n 0 ++ [1])))) = _
  rw [hist_ones_at_ends]
  rfl

private theorem countdown (n : ℕ) : (histogram^[2 * n]) [n + 3, 2] = [3, 2] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Function.iterate_add_apply,
      hist_step_two (n + 1), ih]

private theorem initial_three (n : ℕ) :
    (histogram^[3]) (List.replicate (n + 4) 1) = [n + 3, 2] := by
  change histogram (histogram (histogram (List.replicate (n + 4) 1))) = _
  rw [hist_replicate_one (n + 3), hist_zero_high, hist_ones_at_ends]

private def repunit (n : ℕ) : ℕ := Nat.ofDigits 16 (List.replicate (n + 4) 1)

private theorem hexadecimal_repunit (n : ℕ) : hexadecimal (repunit n) = List.replicate (n + 4) 1 := by
  have hp : repunit n ≠ 0 := by
    unfold repunit
    rw [List.replicate_succ]
    simp [Nat.ofDigits_cons]
  have hd : Nat.digits 16 (repunit n) = List.replicate (n + 4) 1 := by
    apply Nat.digits_ofDigits 16 (by decide)
    · intro d hd
      have he := (List.eq_of_mem_replicate hd : d = 1)
      omega
    · intro h
      simp
  simp [hexadecimal, hp, hd]

private theorem odd_preperiod_repunit (n : ℕ) : oddPreperiod (hexadecimal (repunit n)) := by
  refine ⟨n + 2, ?_⟩
  have hu : (histogram^[2 * (n + 2)]) (hexadecimal (repunit n)) = [0, 0, 1, 1] := by
    rw [hexadecimal_repunit, show 2 * (n + 2) = 1 + (2 * n + 3) by omega,
      Function.iterate_add_apply, Function.iterate_add_apply, initial_three, countdown]
    decide
  rw [hu]
  decide

end OMA.S_oeis_a225665

open OMA.S_oeis_a225665 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a225665.main) := by
  have hinj : Function.Injective repunit := by
    intro i j he
    have hd := congrArg (fun q => (hexadecimal q).length) he
    simp only [hexadecimal_repunit, List.length_replicate] at hd
    omega
  apply (Set.infinite_range_of_injective hinj).mono
  rintro _ ⟨n, rfl⟩
  exact odd_preperiod_repunit n
