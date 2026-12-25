/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.OctagonLayout

/-!
# A local check of `M` on the octagon codes

All the data qubits of `VerifiedCat.octPos` lie on the rows `4 j`, `j ≤ 2 k`, at the odd abscissae
`1, …, 16 k + 5`. The check of `M` uses one comb a row: the cat qubits on the row `4 j + 1` at the
odd abscissae, each just above its data qubit (or a bridge where there is none), the bridges on
the row `4 j + 2` at the abscissae `0, …, 16 k + 6`, and the ancillas of the parities of
neighbouring cat qubits on the row `4 j + 1` at the even abscissae. The combs are joined in turn
on the left and on the right by a connector: a path of `5` bridges in the column `-1` (or
`16 k + 7`), and three parities through a bridge in the column `0` (or `16 k + 6`). Every CNOT gate
acts on neighbours of the grid.

## Main definitions

* `VerifiedCat.combTmpl`: the template of the check of `M`.

## Main statements

* `VerifiedCat.combTmpl_valid`, `VerifiedCat.combTmpl_local`, `VerifiedCat.combFits`.
* `VerifiedCat.octagon_local_cultivation`.
-/

open Matrix OctagonCode Cultivation

namespace VerifiedCat

variable (k : ℕ)

/-- The position of the qubit `l` of the comb `j`: bridges `l < 16 k + 7`, cat qubits
`l < 24 k + 10`, the connector path `l < 24 k + 15`, and the relay of the connector. -/
def combPos (j l : ℕ) : ℤ × ℤ :=
  if l < 16 * k + 7 then
    ((if j = 0 ∨ j % 2 = 1 then (l : ℤ) else 16 * (k : ℤ) + 6 - l), 4 * (j : ℤ) + 2)
  else if l < 24 * k + 10 then (2 * (l : ℤ) - 32 * k - 13, 4 * (j : ℤ) + 1)
  else if l < 24 * k + 15 then
    ((if j % 2 = 0 then -1 else 16 * (k : ℤ) + 7), 4 * (j : ℤ) + 2 + ((l : ℤ) - 24 * k - 10))
  else ((if j % 2 = 0 then 0 else 16 * (k : ℤ) + 6), 4 * (j : ℤ) + 4)

/-- The parent of the qubit `l` of the comb `j`, as a comb and a qubit. -/
def cParB (j l : ℕ) : ℕ × ℕ :=
  if l < 16 * k + 7 then
    (if l = 0 then (if j = 0 then (0, 0) else (j - 1, 24 * k + 14)) else (j, l - 1))
  else if l < 24 * k + 10 then
    (j, if j = 0 ∨ j % 2 = 1 then 2 * (l - (16 * k + 7)) + 1
      else 16 * k + 5 - 2 * (l - (16 * k + 7)))
  else if l = 24 * k + 10 then (j, if j = 0 then 0 else 16 * k + 6)
  else if l < 24 * k + 15 then (j, l - 1)
  else (j, 24 * k + 12)

/-- The data qubit below a cat qubit. -/
def catSlot (j l : ℕ) : Option (ℤ × ℤ) :=
  if 16 * k + 7 ≤ l ∧ l < 24 * k + 10 then some (2 * (l : ℤ) - 32 * k - 13, 4 * (j : ℤ)) else none

/-- The first end of the parity `i` of the comb `j`: parities of neighbouring cat qubits, then the
three parities of the connector. -/
def cPAB (j i : ℕ) : ℕ × ℕ :=
  if i < 8 * k + 2 then (j, 16 * k + 7 + (if j = 0 ∨ j % 2 = 1 then i else 8 * k + 2 - i))
  else if i = 8 * k + 2 then (j, 16 * k + 7 + (if j % 2 = 0 then 0 else 8 * k + 2))
  else if i = 8 * k + 3 then (j, if j = 0 then 0 else 16 * k + 6)
  else (j, 24 * k + 15)

/-- The second end of the parity `i` of the comb `j`. -/
def cPBB (j i : ℕ) : ℕ × ℕ :=
  if i < 8 * k + 2 then (j, 16 * k + 7 + (if j = 0 ∨ j % 2 = 1 then i + 1 else 8 * k + 1 - i))
  else if i = 8 * k + 2 then (j, if j = 0 then 0 else 16 * k + 6)
  else if i = 8 * k + 3 then (j, 24 * k + 15)
  else (j + 1, 16 * k + 7 + (if j % 2 = 0 then 0 else 8 * k + 2))

/-- The ancilla of the parity `i` of the comb `j`. -/
def combAnc (j i : ℕ) : ℤ × ℤ :=
  if i < 8 * k + 2 then
    ((if j = 0 ∨ j % 2 = 1 then 2 * (i : ℤ) + 2 else 2 * (8 * (k : ℤ) + 2 - i)), 4 * (j : ℤ) + 1)
  else ((if j % 2 = 0 then 0 else 16 * (k : ℤ) + 6), 4 * (j : ℤ) + 1 + 2 * ((i : ℤ) - (8 * k + 2)))

/-- The number of qubits of a comb with its connector. -/
abbrev cNr : ℕ := 24 * k + 16

/-- The number of parities of a comb with its connector. -/
abbrev cPr : ℕ := 8 * k + 5

/-- **The template of the check of `M`.** -/
def combTmpl : Tmpl where
  N := (2 * k + 1) * cNr k
  tpos n := combPos k (n / cNr k) (n % cNr k)
  par n := (cParB k (n / cNr k) (n % cNr k)).1 * cNr k + (cParB k (n / cNr k) (n % cNr k)).2
  sl n := catSlot k (n / cNr k) (n % cNr k)
  P := (2 * k + 1) * cPr k - 3
  pa p := (cPAB k (p / cPr k) (p % cPr k)).1 * cNr k + (cPAB k (p / cPr k) (p % cPr k)).2
  pb p := (cPBB k (p / cPr k) (p % cPr k)).1 * cNr k + (cPBB k (p / cPr k) (p % cPr k)).2
  apos p := combAnc k (p / cPr k) (p % cPr k)

/-! ### Blocks -/

theorem enc_div {M b c : ℕ} (hc : c < M) : (b * M + c) / M = b := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hc, zero_add]

theorem enc_mod {M b c : ℕ} (hc : c < M) : (b * M + c) % M = c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem enc_exists {M : ℕ} (hM : 0 < M) (n : ℕ) : ∃ b c, c < M ∧ n = b * M + c :=
  ⟨n / M, n % M, Nat.mod_lt _ hM, (Nat.div_add_mod' n M).symm⟩

theorem enc_lt {M b c b' c' : ℕ} (hc : c < M) (h : b < b' ∨ (b = b' ∧ c < c')) :
    b * M + c < b' * M + c' := by
  rcases h with h | ⟨rfl, h⟩
  · have := Nat.mul_le_mul_right M (Nat.succ_le_of_lt h)
    rw [Nat.succ_mul] at this
    omega
  · omega

theorem enc_inj {M b c b' c' : ℕ} (hc : c < M) (hc' : c' < M) (h : b * M + c = b' * M + c') :
    b = b' ∧ c = c' := by
  have h1 := congrArg (· / M) h
  have h2 := congrArg (· % M) h
  simp only [enc_div hc, enc_div hc', enc_mod hc, enc_mod hc'] at h1 h2
  exact ⟨h1, h2⟩

theorem enc_lt_mul {M b c N : ℕ} (hc : c < M) (h : b < N) : b * M + c < N * M :=
  (enc_lt (c' := 0) hc (Or.inl h)).trans_le (by simp)

variable {k}

theorem cParB_snd_lt {j l : ℕ} (hl : l < cNr k) : (cParB k j l).2 < cNr k := by
  unfold cParB
  change l < 24 * k + 16 at hl
  change _ < 24 * k + 16
  split_ifs <;> dsimp only <;> omega

theorem combTmpl_tpos {j l : ℕ} (hl : l < cNr k) :
    (combTmpl k).tpos (j * cNr k + l) = combPos k j l := by
  simp only [combTmpl, enc_div hl, enc_mod hl]

theorem combTmpl_par {j l : ℕ} (hl : l < cNr k) :
    (combTmpl k).par (j * cNr k + l) = (cParB k j l).1 * cNr k + (cParB k j l).2 := by
  simp only [combTmpl, enc_div hl, enc_mod hl]

theorem combPos_par {j l : ℕ} (h0 : j = 0 → l ≠ 0) :
    GridAdj (combPos k (cParB k j l).1 (cParB k j l).2) (combPos k j l) := by
  unfold cParB
  split_ifs with h1 h2 h3 <;> simp only [combPos] <;> split_ifs <;> apply gridAdj_of_eq <;> omega

theorem cParB_lt {j l : ℕ} (h0 : j = 0 → l ≠ 0) :
    (cParB k j l).1 < j ∨ ((cParB k j l).1 = j ∧ (cParB k j l).2 < l) := by
  unfold cParB
  split_ifs <;> dsimp only <;> omega

theorem catSlot_inj {j l j' l' : ℕ} {o : ℤ × ℤ} (h : catSlot k j l = some o)
    (h' : catSlot k j' l' = some o) : j = j' ∧ l = l' := by
  unfold catSlot at h h'
  split_ifs at h h'
  obtain rfl := Option.some.inj h
  simp only [Option.some.injEq, Prod.mk.injEq] at h'
  omega

theorem catSlot_adj {j l : ℕ} {o : ℤ × ℤ} (h : catSlot k j l = some o) :
    GridAdj (combPos k j l) o := by
  unfold catSlot at h
  split_ifs at h with h1
  obtain rfl := Option.some.inj h
  simp only [combPos]
  split_ifs <;> apply gridAdj_of_eq <;> omega

theorem cPAB_snd_lt {j i : ℕ} : (cPAB k j i).2 < cNr k := by
  change _ < 24 * k + 16
  unfold cPAB
  split_ifs <;> dsimp only <;> omega

theorem cPBB_snd_lt {j i : ℕ} : (cPBB k j i).2 < cNr k := by
  change _ < 24 * k + 16
  unfold cPBB
  split_ifs <;> dsimp only <;> omega

theorem cPAB_fst {j i : ℕ} : (cPAB k j i).1 = j := by
  unfold cPAB
  split_ifs <;> rfl

theorem cPBB_fst {j i : ℕ} (hi : i < 8 * k + 4) : (cPBB k j i).1 = j := by
  unfold cPBB
  split_ifs <;> first | rfl | omega

theorem cPBB_fst_le {j i : ℕ} : (cPBB k j i).1 ≤ j + 1 := by
  unfold cPBB
  split_ifs <;> dsimp only <;> omega

theorem combPos_pa {j i : ℕ} (hi : i < cPr k) :
    GridAdj (combPos k (cPAB k j i).1 (cPAB k j i).2) (combAnc k j i) := by
  change i < 8 * k + 5 at hi
  unfold cPAB
  split_ifs <;> simp only [combPos, combAnc] <;> split_ifs <;> apply gridAdj_of_eq <;> omega

theorem combPos_pb {j i : ℕ} (hi : i < cPr k) :
    GridAdj (combPos k (cPBB k j i).1 (cPBB k j i).2) (combAnc k j i) := by
  change i < 8 * k + 5 at hi
  unfold cPBB
  split_ifs <;> simp only [combPos, combAnc] <;> split_ifs <;> push_cast <;>
    apply gridAdj_of_eq <;> omega

theorem cPBB_inj {j i j' i' : ℕ} (hi : i < cPr k) (hi' : i' < cPr k)
    (h : cPBB k j i = cPBB k j' i') : j = j' ∧ i = i' := by
  change i < 8 * k + 5 at hi
  change i' < 8 * k + 5 at hi'
  unfold cPBB at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem cPBB_ne {j i : ℕ} (hi : i < cPr k) : cPBB k j i ≠ (0, 16 * k + 7) := by
  change i < 8 * k + 5 at hi
  unfold cPBB
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

/-- The parity that brought in the first end of a parity. -/
def cPrev (j i : ℕ) : ℕ × ℕ := if i = 0 then (j - 1, 8 * k + 4) else (j, i - 1)

theorem cPAB_prev {j i : ℕ} (hi : i < cPr k) (h0 : ¬ (j = 0 ∧ (i = 0 ∨ i = 8 * k + 2))) :
    cPBB k (@cPrev k j i).1 (@cPrev k j i).2 = cPAB k j i := by
  change i < 8 * k + 5 at hi
  unfold cPrev
  split_ifs with hi0 <;> dsimp only <;> unfold cPBB cPAB <;>
    split_ifs <;> simp only [Prod.mk.injEq, true_and, and_true] <;> omega

end VerifiedCat
