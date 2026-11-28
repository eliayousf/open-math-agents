import OMAStatements.S_mo_101522

namespace OMA.S_mo_101522

open Finset

private def utilities (i j : Fin 2) : ℝ := if i = j then 1 else 2

private def splitAssignment (i j : Fin 2) : Bool := decide (i ≠ j)

private theorem feasible_split :
    Feasible (fun _ _ : Fin 2 => 1) (fun _ => 1) splitAssignment := by
  intro j
  fin_cases j <;> norm_num [Fin.sum_univ_two, splitAssignment, bitValue]

private theorem first_takes_both (i : Fin 2) (b : Fin 2 → Bool)
    (h : rowValue utilities i (fun _ => true) ≤ rowValue utilities i b) :
    b 0 = true ∧ b 1 = true := by
  fin_cases i <;> cases h₀ : b 0 <;> cases h₁ : b 1 <;>
    norm_num [rowValue, Fin.sum_univ_two, utilities, bitValue, h₀, h₁] at h <;>
    simp_all

private theorem no_greedy_optimum (π : Equiv.Perm (Fin 2)) (X : Fin 2 → Fin 2 → Bool)
    (hg : GlobalMaximum utilities (fun _ _ => 1) (fun _ => 1) X)
    (hr : RowwiseMaximum utilities (fun _ _ => 1) (fun _ => 1) π X) : False := by
  have first_feasible : WithinRemaining (fun _ _ => 1) (fun _ => 1) π X 0 (fun _ => true) := by
    intro j
    simp [bitValue]
  have ⟨h₀, h₁⟩ := first_takes_both (π 0) (X (π 0)) ((hr 0).2 _ first_feasible)
  have hf₀ := hg.1 0
  have hf₁ := hg.1 1
  have hbest := hg.2 splitAssignment feasible_split
  change (∑ i : Fin 2, (1 : ℝ) * bitValue (X i 0)) ≤ 1 at hf₀
  change (∑ i : Fin 2, (1 : ℝ) * bitValue (X i 1)) ≤ 1 at hf₁
  generalize π 0 = i at h₀ h₁
  fin_cases i <;> first
  | (change X 0 0 = true at h₀; change X 0 1 = true at h₁)
  | (change X 1 0 = true at h₀; change X 1 1 = true at h₁)
  all_goals
    cases h00 : X 0 0 <;> cases h01 : X 0 1 <;>
    cases h10 : X 1 0 <;> cases h11 : X 1 1 <;>
    simp only [Fin.sum_univ_two, utilities, splitAssignment, assignmentValue, rowValue, bitValue,
      h00, h01, h10, h11] at h₀ h₁ hf₀ hf₁ hbest <;>
    first
    | (norm_num at h₀; done)
    | (norm_num at h₁; done)
    | (norm_num at hf₀; done)
    | (norm_num at hf₁; done)
    | norm_num at hbest

end OMA.S_mo_101522

open OMA.S_mo_101522 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101522.main) := by
  intro h
  obtain ⟨π, X, hg, hr⟩ := h 2 2 utilities (fun _ _ => 1) (fun _ => 1) ⟨_, feasible_split⟩
  exact no_greedy_optimum π X hg hr
