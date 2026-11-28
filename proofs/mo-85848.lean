import OMAStatements.S_mo_85848

namespace OMA.S_mo_85848

private theorem tail_le_component {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (W : Fin n → Submodule K V) (i : ℕ) (j : Fin n) (hij : i ≤ j.val) :
    tailIntersection W i ≤ W j := by
  intro x hx
  simp only [tailIntersection, Submodule.mem_iInf] at hx
  exact hx j hij

private theorem tail_le_next {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {n : ℕ} (W : Fin n → Submodule K V) (i : ℕ) :
    tailIntersection W i ≤ tailIntersection W (i + 1) := by
  intro x hx
  simp only [tailIntersection, Submodule.mem_iInf] at hx ⊢
  exact fun j hj => hx j (Nat.le_of_succ_le hj)

end OMA.S_mo_85848

open OMA.S_mo_85848 in
theorem OMA.solution : type_of% @OMA.S_mo_85848.main := by
  intro p d _ V _ _ _ hdim
  rintro ⟨W, _, _, hsup, x, hx⟩
  have hstep (i : ℕ) (hi : i < d) :
      Module.finrank (ZMod p) (tailIntersection W i) <
        Module.finrank (ZMod p) (tailIntersection W (i + 1)) := by
    apply Submodule.finrank_lt_finrank_of_lt
    apply lt_of_le_of_ne (tail_le_next W i)
    intro he
    let j : Fin d := ⟨i, hi⟩
    have hleft : tailIntersection W i ≤ W j.castSucc :=
      tail_le_component W i j.castSucc le_rfl
    have hright : tailIntersection W (i + 1) ≤ W j.castSucc := he ▸ hleft
    have htop := hsup j
    change W j.castSucc ⊔ tailIntersection W (i + 1) = ⊤ at htop
    rw [sup_eq_left.mpr hright] at htop
    exact hx j.castSucc (by simp [htop])
  have hlower (i : ℕ) (hi : i ≤ d) : i ≤ Module.finrank (ZMod p) (tailIntersection W i) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hinc := hstep i (Nat.lt_of_succ_le hi)
      have hold := ih (Nat.le_of_succ_le hi)
      omega
  have hlast : tailIntersection W d < ⊤ := by
    apply lt_of_le_of_ne le_top
    intro he
    have hle := tail_le_component W d (Fin.last d) le_rfl
    exact hx (Fin.last d) (hle (by simp [he]))
  have hupper := Submodule.finrank_lt_finrank_of_lt hlast
  rw [finrank_top, hdim] at hupper
  exact (Nat.not_lt_of_ge (hlower d le_rfl)) hupper
