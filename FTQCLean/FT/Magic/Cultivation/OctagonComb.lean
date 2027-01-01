/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.OctagonLayout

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
* `VerifiedCat.octagon_local_cultivation`: the round with every gate between neighbours.
* `VerifiedCat.faceCheck_sites`, `VerifiedCat.combCheck_sites`: the qubits of each check are at
  distinct points.

## What is not proved

The comb has `(2 k + 1) (24 k + 16)` cat qubits and grows in time linear in its size, not in
depth `O(1)`; every check uses `2 k + 1` rounds of parities, as the fault-free round argument
needs; the acceptance probability is not bounded; the checks of the faces are applied one after
the other, not in parallel layers. The positions are claimed for each check separately: the cat
qubits and ancillas of different checks may share points, as qubits reused in time.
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

/-! ### The template is valid and local -/

theorem cNr_pos : 0 < cNr k := by simp [cNr]

theorem cPr_pos : 0 < cPr k := by simp [cPr]

theorem combN_dec {n : ℕ} (hn : n < (combTmpl k).N) :
    ∃ j l, l < cNr k ∧ n = j * cNr k + l ∧ j < 2 * k + 1 := by
  obtain ⟨j, l, hl, rfl⟩ := enc_exists (cNr_pos (k := k)) n
  refine ⟨j, l, hl, rfl, ?_⟩
  by_contra h
  have := Nat.mul_le_mul_right (cNr k) (not_lt.1 h)
  change j * cNr k + l < (2 * k + 1) * cNr k at hn
  omega

theorem combP_dec {p : ℕ} (hp : p < (combTmpl k).P) :
    ∃ j i, i < cPr k ∧ p = j * cPr k + i ∧ j < 2 * k + 1 ∧ (8 * k + 2 ≤ i → j + 1 < 2 * k + 1) := by
  obtain ⟨j, i, hi, rfl⟩ := enc_exists (cPr_pos (k := k)) p
  change j * cPr k + i < (2 * k + 1) * cPr k - 3 at hp
  have e1 : (2 * k + 1) * cPr k = 2 * k * cPr k + cPr k := by ring
  have e2 : cPr k = 8 * k + 5 := rfl
  refine ⟨j, i, hi, rfl, ?_, fun h8 => ?_⟩
  · by_contra h
    have := Nat.mul_le_mul_right (cPr k) (not_lt.1 h)
    omega
  · by_contra h
    have := Nat.mul_le_mul_right (cPr k) (show 2 * k ≤ j by omega)
    omega

theorem combTmpl_pa {j i : ℕ} (hi : i < cPr k) :
    (combTmpl k).pa (j * cPr k + i) = (cPAB k j i).1 * cNr k + (cPAB k j i).2 := by
  simp only [combTmpl, enc_div hi, enc_mod hi]

theorem combTmpl_pb {j i : ℕ} (hi : i < cPr k) :
    (combTmpl k).pb (j * cPr k + i) = (cPBB k j i).1 * cNr k + (cPBB k j i).2 := by
  simp only [combTmpl, enc_div hi, enc_mod hi]

theorem combTmpl_apos {j i : ℕ} (hi : i < cPr k) :
    (combTmpl k).apos (j * cPr k + i) = combAnc k j i := by
  simp only [combTmpl, enc_div hi, enc_mod hi]

theorem combTmpl_sl {j l : ℕ} (hl : l < cNr k) :
    (combTmpl k).sl (j * cNr k + l) = catSlot k j l := by
  simp only [combTmpl, enc_div hl, enc_mod hl]

theorem combTmpl_pa_zero : (combTmpl k).pa 0 = 0 * cNr k + (16 * k + 7) := by
  have := combTmpl_pa (k := k) (j := 0) (i := 0) cPr_pos
  simp only [zero_mul, zero_add] at this ⊢
  rw [this]
  simp [cPAB]

/-- The parity whose second end is the cat qubit `16 k + 7 + c` of the comb `j`. -/
def tWit (j c : ℕ) : ℕ × ℕ :=
  if j = 0 ∨ j % 2 = 1 then (if c = 0 then (j - 1, 8 * k + 4) else (j, c - 1))
  else (if c = 8 * k + 2 then (j - 1, 8 * k + 4) else (j, 8 * k + 1 - c))

theorem cPBB_tWit {j c : ℕ} (hc : c < 8 * k + 3) (h0 : ¬ (j = 0 ∧ c = 0)) :
    cPBB k (@tWit k j c).1 (@tWit k j c).2 = (j, 16 * k + 7 + c) ∧ (@tWit k j c).2 < cPr k ∧
      ((@tWit k j c).1 + 1 = j ∨ ((@tWit k j c).1 = j ∧ (@tWit k j c).2 < 8 * k + 2)) := by
  change _ ∧ _ < 8 * k + 5 ∧ _
  unfold tWit
  split_ifs <;> dsimp only <;> unfold cPBB <;> split_ifs <;>
    simp only [Prod.mk.injEq, true_and] <;> omega

theorem combTmpl_valid : (combTmpl k).Valid where
  pos := Nat.mul_pos (by omega) cNr_pos
  par_lt n _ h0 := by
    obtain ⟨j, l, hl, rfl⟩ := enc_exists (cNr_pos (k := k)) n
    rw [combTmpl_par hl]
    exact enc_lt (cParB_snd_lt hl) (cParB_lt fun hj hl0 => by subst hj hl0; simp at h0)
  sl_inj n hn n' hn' o h h' := by
    obtain ⟨j, l, hl, rfl⟩ := enc_exists (cNr_pos (k := k)) n
    obtain ⟨j', l', hl', rfl⟩ := enc_exists (cNr_pos (k := k)) n'
    rw [combTmpl_sl hl] at h
    rw [combTmpl_sl hl'] at h'
    obtain ⟨rfl, rfl⟩ := catSlot_inj h h'
    rfl
  pa_lt p hp := by
    obtain ⟨j, i, hi, rfl, hj, -⟩ := combP_dec hp
    rw [combTmpl_pa hi, cPAB_fst]
    exact enc_lt_mul cPAB_snd_lt hj
  pb_lt p hp := by
    obtain ⟨j, i, hi, rfl, hj, hj'⟩ := combP_dec hp
    rw [combTmpl_pb hi]
    refine enc_lt_mul cPBB_snd_lt ?_
    by_cases h4 : i < 8 * k + 4
    · rw [cPBB_fst h4]; exact hj
    · have := (cPBB_fst_le (k := k) (j := j) (i := i))
      have := hj' (by omega)
      omega
  tree := by
    refine isTreeFrom_of_prev _ (fun p => ((combTmpl k).pa p, (combTmpl k).pb p)) _ ?_ ?_ ?_
    · intro p hp h
      obtain ⟨j, i, hi, rfl, -, -⟩ := combP_dec hp
      simp only [combTmpl_pb hi, combTmpl_pa_zero] at h
      obtain ⟨h1, h2⟩ := enc_inj cPBB_snd_lt (by simp [cNr]; omega) h
      exact cPBB_ne hi (Prod.ext h1 h2)
    · intro p hp p' hp' h
      obtain ⟨j, i, hi, rfl, -, -⟩ := combP_dec hp
      obtain ⟨j', i', hi', rfl, -, -⟩ := combP_dec (hp'.trans hp)
      simp only [combTmpl_pb hi, combTmpl_pb hi'] at h
      obtain ⟨h1, h2⟩ := enc_inj cPBB_snd_lt cPBB_snd_lt h
      obtain ⟨rfl, rfl⟩ := cPBB_inj hi hi' (Prod.ext h1 h2)
      exact lt_irrefl _ hp'
    · intro p hp
      obtain ⟨j, i, hi, rfl, -, -⟩ := combP_dec hp
      by_cases h0 : j = 0 ∧ (i = 0 ∨ i = 8 * k + 2)
      · left
        obtain ⟨rfl, hi0⟩ := h0
        simp only [combTmpl_pa hi, combTmpl_pa_zero]
        congr 1 <;> unfold cPAB <;> rcases hi0 with rfl | rfl <;> simp
      · right
        have hprev := cPAB_prev hi h0
        refine ⟨(@cPrev k j i).1 * cPr k + (@cPrev k j i).2, enc_lt (by
          unfold cPrev; change _ < 8 * k + 5 at hi ⊢; split_ifs <;> dsimp only <;> omega) (by
          unfold cPrev; split_ifs <;> dsimp only <;> omega), ?_⟩
        have hlt : (@cPrev k j i).2 < cPr k := by
          unfold cPrev; change _ < 8 * k + 5 at hi ⊢; split_ifs <;> dsimp only <;> omega
        simp only [combTmpl_pb hlt, combTmpl_pa hi, hprev]
  teeth n hn hsl := by
    obtain ⟨j, l, hl, rfl, hj⟩ := combN_dec hn
    rw [combTmpl_sl hl] at hsl
    have hl' : 16 * k + 7 ≤ l ∧ l < 24 * k + 10 := by
      by_contra h
      exact hsl (by simp [catSlot, h])
    by_cases h0 : j = 0 ∧ l = 16 * k + 7
    · left
      rw [combTmpl_pa_zero, h0.1, h0.2]
    · right
      obtain ⟨h1, h2, h3⟩ := cPBB_tWit (k := k) (j := j) (c := l - (16 * k + 7)) (by omega)
        (by omega)
      refine ⟨(@tWit k j (l - (16 * k + 7))).1 * cPr k + (@tWit k j (l - (16 * k + 7))).2, ?_, ?_⟩
      · change _ < (2 * k + 1) * cPr k - 3
        have e1 : (2 * k + 1) * cPr k = 2 * k * cPr k + cPr k := by ring
        have e2 : cPr k = 8 * k + 5 := rfl
        rcases h3 with h3 | ⟨h3, h4⟩
        · have := Nat.mul_le_mul_right (cPr k) (show (@tWit k j (l - (16 * k + 7))).1 + 1 ≤ 2 * k
            by omega)
          rw [Nat.succ_mul] at this
          omega
        · have := Nat.mul_le_mul_right (cPr k) (show (@tWit k j (l - (16 * k + 7))).1 ≤ 2 * k
            by omega)
          omega
      · rw [combTmpl_pb h2, h1]
        congr 1
        omega

theorem combTmpl_local : (combTmpl k).Local where
  grow n _ h0 := by
    obtain ⟨j, l, hl, rfl⟩ := enc_exists (cNr_pos (k := k)) n
    rw [combTmpl_par hl, combTmpl_tpos (cParB_snd_lt hl), combTmpl_tpos hl]
    exact combPos_par fun hj hl0 => by subst hj hl0; simp at h0
  tooth n _ o h := by
    obtain ⟨j, l, hl, rfl⟩ := enc_exists (cNr_pos (k := k)) n
    rw [combTmpl_sl hl] at h
    rw [combTmpl_tpos hl]
    exact catSlot_adj h
  anc p hp := by
    obtain ⟨j, i, hi, rfl, -, -⟩ := combP_dec hp
    rw [combTmpl_pa hi, combTmpl_pb hi, combTmpl_tpos cPAB_snd_lt, combTmpl_tpos cPBB_snd_lt,
      combTmpl_apos hi]
    exact ⟨combPos_pa hi, combPos_pb hi⟩

/-! ### The qubits of the comb are at distinct points -/

theorem combPos_inj {j l j' l' : ℕ} (hl : l < cNr k) (hl' : l' < cNr k)
    (h : combPos k j l = combPos k j' l') : j = j' ∧ l = l' := by
  change l < 24 * k + 16 at hl
  change l' < 24 * k + 16 at hl'
  unfold combPos at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem combAnc_inj {j i j' i' : ℕ} (hi : i < cPr k) (hi' : i' < cPr k)
    (h : combAnc k j i = combAnc k j' i') : j = j' ∧ i = i' := by
  change i < 8 * k + 5 at hi
  change i' < 8 * k + 5 at hi'
  unfold combAnc at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

theorem combPos_ne_anc {j l j' i : ℕ} (hl : l < cNr k) (hi : i < cPr k) :
    combPos k j l ≠ combAnc k j' i := by
  change l < 24 * k + 16 at hl
  change i < 8 * k + 5 at hi
  unfold combPos combAnc
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem data_ne_combPos {i j j' l : ℕ} (hi : i < 8 * k + 3) (hl : l < cNr k) :
    (2 * (i : ℤ) + 1, 4 * (j : ℤ)) ≠ combPos k j' l := by
  change l < 24 * k + 16 at hl
  unfold combPos
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

theorem data_ne_combAnc {i j j' i' : ℕ} (hi' : i' < cPr k) :
    (2 * (i : ℤ) + 1, 4 * (j : ℤ)) ≠ combAnc k j' i' := by
  change i' < 8 * k + 5 at hi'
  unfold combAnc
  split_ifs <;> simp only [ne_eq, Prod.mk.injEq] <;> omega

/-! ### The data qubits are under the cat qubits -/

theorem octPos_range (q : Qubit k) :
    ∃ i < 8 * k + 3, ∃ j < 2 * k + 1, octPos q = (2 * (i : ℤ) + 1, 4 * (j : ℤ)) := by
  rcases q with i | ⟨⟨⟨x, y⟩, hp⟩, m, n⟩
  · refine ⟨4 * i + 2, by have := i.isLt; omega, 0, by omega, ?_⟩
    simp only [octPos, Prod.mk.injEq, CharP.cast_eq_zero, mul_zero, and_true]
    push_cast
    ring
  · have h := (mem_sq (k := k)).1 hp
    cases m <;> cases n
    · exact ⟨4 * x + 1, by omega, 2 * y, by omega, by simp [octPos]; constructor <;> ring⟩
    · exact ⟨4 * x, by omega, 2 * y + 1, by omega, by simp [octPos]; constructor <;> ring⟩
    · exact ⟨4 * x + 3, by omega, 2 * y + 1, by omega, by simp [octPos]; constructor <;> ring⟩
    · exact ⟨4 * x + 2, by omega, 2 * y + 2, by omega, by simp [octPos]; constructor <;> ring⟩

theorem combTmpl_N_le : (combTmpl k).N ≤ (octLayout k).NB := by
  change (2 * k + 1) * (24 * k + 16) ≤ (2 * k + 1) * (24 * k + 16) + 37
  omega

/-- **Every data qubit is under a cat qubit of the comb.** -/
theorem combFits : Fits (octLayout k) (combTmpl k) 0 Finset.univ := by
  intro q _
  obtain ⟨i, hi, j, hj, h⟩ := octPos_range q
  have hl : 16 * k + 7 + i < cNr k := by simp only [cNr]; omega
  refine ⟨j * cNr k + (16 * k + 7 + i), enc_lt_mul hl hj, ?_⟩
  rw [combTmpl_sl hl]
  simp only [catSlot, octLayout, h, sub_zero, show 16 * k + 7 ≤ 16 * k + 7 + i ∧
    16 * k + 7 + i < 24 * k + 10 by omega, and_self, ↓reduceIte]
  congr 2
  push_cast
  ring

/-! ### The round -/

section Round

/-- A shortcut for the equality of qubits, which keeps the search for instances short. -/
local instance instDecEqQubitOctagonComb (k : ℕ) : DecidableEq (Qubit k) := instDecidableEqSum

variable (k)

/-- The check of a face, with the gates `U` on its data qubits and `R` rounds of parities. -/
noncomputable def faceCheck (U : Qubit k → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (R : ℕ)
    (f : Face k) : Check (Qubit k ⊕ Fin (octNB k)) (Fin R × Fin (faceTmpl f).P) :=
  gCheck (octLayout k) (faceTmpl f) (faceCentre f) (faceTmpl_valid f) (faceTmpl_N_le f) U hU
    (faceSupp (check k) f) (faceFits f) R

noncomputable def faceAny (U : Qubit k → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (R : ℕ)
    (f : Face k) : AnyCheck (Qubit k ⊕ Fin (octNB k)) :=
  gAny (octLayout k) (faceTmpl f) (faceCentre f) (faceTmpl_valid f) (faceTmpl_N_le f) U hU
    (faceSupp (check k) f) (faceFits f) R

/-- The check of `M` with the gates `T` or `T†` of the pattern `D`, on the comb. -/
noncomputable def combCheck (D : Finset (Qubit k)) (R : ℕ) :
    Check (Qubit k ⊕ Fin (octNB k)) (Fin R × Fin (combTmpl k).P) :=
  gCheck (octLayout k) (combTmpl k) 0 combTmpl_valid combTmpl_N_le (patGate D)
    (patGate_unitary D) Finset.univ combFits R

noncomputable def combAny (D : Finset (Qubit k)) (R : ℕ) : AnyCheck (Qubit k ⊕ Fin (octNB k)) :=
  gAny (octLayout k) (combTmpl k) 0 combTmpl_valid combTmpl_N_le (patGate D)
    (patGate_unitary D) Finset.univ combFits R

/-- **One round in the plane**: the `X` and the `Z` check of every face, then the check of `M`. -/
noncomputable def planeRound (D : Finset (Qubit k)) (R : ℕ) :
    List (AnyCheck (Qubit k ⊕ Fin (octNB k))) :=
  checkRound (faceAny k (fun _ => 1) (fun _ => by simp) R)
    (faceAny k (fun _ => hadamard) (fun _ => hadamard_unitary) R) (combAny k D R)

/-- **Cultivation on the octagon codes with every gate between neighbours of the square grid.**
For every `k` there are a pattern `D` of `T` and `T†` and a magic state `ψ` of the octagon code of
distance `2 k + 1` such that, for every number `R ≥ 2 k + 1` of rounds of parities in each check,

* in the check of every face, whatever its gates `U`, every two-qubit gate acts on neighbours of
  the square grid and every qubit it uses lies within `6` of the centre of the face in each
  coordinate (`37` cat qubits and `16` ancillas for an octagon, `14` and `7` for a square, the
  ancillas reused in every round);
* in the check of `M`, on the comb `VerifiedCat.combTmpl`, every two-qubit gate acts on
  neighbours of the square grid;
* the data qubits are at the same points `octPos` in every check;
* at least `2 k + 1` rounds `planeRound`, on any state of the data with the bridges in `|0⟩`, with
  fewer than `2 k + 1` faulty locations in all, each an arbitrary operator on its qubits, leave for
  every outcome a state whose projection onto the code, with the bridges in `|0⟩`, is a multiple
  of `ψ`. -/
theorem octagon_local_cultivation :
    ∃ (D : Finset (Qubit k)) (ψ : (Qubit k → F2) → ℂ), ψ ∈ (code k).toStabCode.codeSpace ∧
      ψ ≠ 0 ∧ patM D *ᵥ ψ = ψ ∧ ∀ R : ℕ, 2 * k + 1 ≤ R →
        (∀ (f : Face k) (U : Qubit k → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1),
          ∀ ℓ ∈ (faceCheck k U hU R f).circuit, ∀ a ∈ (faceCheck k U hU R f).support ℓ,
            InBox 6 (gPos (octLayout k) (faceTmpl f) (faceCentre f) R a - faceCentre f) ∧
            ∀ b ∈ (faceCheck k U hU R f).support ℓ, a ≠ b →
              GridAdj (gPos (octLayout k) (faceTmpl f) (faceCentre f) R a)
                (gPos (octLayout k) (faceTmpl f) (faceCentre f) R b)) ∧
        (∀ ℓ ∈ (combCheck k D R).circuit, ∀ a ∈ (combCheck k D R).support ℓ,
          ∀ b ∈ (combCheck k D R).support ℓ, a ≠ b →
            GridAdj (gPos (octLayout k) (combTmpl k) 0 R a)
              (gPos (octLayout k) (combTmpl k) 0 R b)) ∧
        ∀ (r s : ℕ) (v : (Qubit k → F2) → ℂ) (w : (Qubit k ⊕ Fin (octNB k) → F2) → ℂ),
          2 * k + 1 ≤ r → s < 2 * k + 1 →
          Rounds (List.replicate r (planeRound k D R)).flatten s (ext v) w →
          ∃ y : ℂ, ∀ φ ∈ (code k).toStabCode.codeSpace,
            star (ext (κ := Fin (octNB k)) φ) ⬝ᵥ w = y * (star φ ⬝ᵥ ψ) := by
  obtain ⟨D, hD⟩ := exists_pattern (check k) check_mul_transpose linearIndependent_check
  obtain ⟨ψ, h1, h2, h3, -⟩ := exists_magic check_mul_transpose hD odd_card numLogical_code
  refine ⟨D, ψ, h1, h2, h3, fun R hR => ⟨fun f U hU ℓ hℓ a ha =>
    ⟨gCheck_box _ _ _ _ _ _ _ _ _ (faceTmpl_box f) ℓ hℓ a ha,
      gCheck_adj _ _ _ _ _ _ _ _ _ (faceTmpl_local f) ℓ hℓ a ha⟩,
    gCheck_adj _ _ _ _ _ _ _ _ _ combTmpl_local, fun r s v w hr hs hrun => ?_⟩⟩
  refine round_cultivation (check k) check_mul_transpose hD odd_card numLogical_code distGE_code
    h1 h2 h3 _ _ _ ?_ ?_ ?_ ?_ hr hs hrun
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc <;>
        exact gAny_good _ _ _ _ _ _ hR
    · obtain rfl := List.mem_singleton.1 hc
      exact gAny_good _ _ _ _ _ _ hR
  · intro f
    rw [faceAny, compress_gAny_measured, piKron_X, colorIndicator_faceSupp]
    rfl
  · intro f
    rw [faceAny, compress_gAny_measured, piKron_Z, colorIndicator_faceSupp]
    rfl
  · rw [combAny, compress_gAny_measured, patM]
    congr 1
    funext q
    rw [ite_eq_left (Finset.mem_univ q)]
    rfl

/-- **The qubits of a face check are at distinct points of the grid**, none of them at the point of
a data qubit outside the face, except that the ancilla of a parity is reused in every round. -/
theorem faceCheck_sites (U : Qubit k → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (R : ℕ)
    (f : Face k) : ∀ ℓ ∈ (faceCheck k U hU R f).circuit, ∀ ℓ' ∈ (faceCheck k U hU R f).circuit,
      ∀ a ∈ (faceCheck k U hU R f).support ℓ, ∀ b ∈ (faceCheck k U hU R f).support ℓ',
        gPos (octLayout k) (faceTmpl f) (faceCentre f) R a =
          gPos (octLayout k) (faceTmpl f) (faceCentre f) R b →
        a = b ∨ ∃ e e', a = anc e ∧ b = anc e' ∧ e.2 = e'.2 := by
  obtain ⟨h1, h2, h3⟩ := faceTmpl_inj f
  have hfar : ∀ x : ℤ × ℤ, Clear f x → ∀ q : Qubit k, octPos q ≠ faceCentre f + x :=
    fun x hx q => face_far f q hx
  exact gCheck_pos_inj _ _ _ _ _ _ _ _ _ h1 h2 h3
    (fun q j hj => hfar _ ((faceTmpl_inner f).1 j hj) q)
    (fun q p hp => hfar _ ((faceTmpl_inner f).2 p hp) q)

/-- **The qubits of the check of `M` are at distinct points of the grid**, none of them at the point
of a data qubit, except that the ancilla of a parity is reused in every round. -/
theorem combCheck_sites (D : Finset (Qubit k)) (R : ℕ) :
    ∀ ℓ ∈ (combCheck k D R).circuit, ∀ ℓ' ∈ (combCheck k D R).circuit,
      ∀ a ∈ (combCheck k D R).support ℓ, ∀ b ∈ (combCheck k D R).support ℓ',
        gPos (octLayout k) (combTmpl k) 0 R a = gPos (octLayout k) (combTmpl k) 0 R b →
        a = b ∨ ∃ e e', a = anc e ∧ b = anc e' ∧ e.2 = e'.2 := by
  refine gCheck_pos_inj _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
  · intro n hn n' hn' h
    obtain ⟨j, l, hl, rfl, -⟩ := combN_dec hn
    obtain ⟨j', l', hl', rfl, -⟩ := combN_dec hn'
    rw [combTmpl_tpos hl, combTmpl_tpos hl'] at h
    obtain ⟨rfl, rfl⟩ := combPos_inj hl hl' h
    rfl
  · intro p hp p' hp' h
    obtain ⟨j, i, hi, rfl, -, -⟩ := combP_dec hp
    obtain ⟨j', i', hi', rfl, -, -⟩ := combP_dec hp'
    rw [combTmpl_apos hi, combTmpl_apos hi'] at h
    obtain ⟨rfl, rfl⟩ := combAnc_inj hi hi' h
    rfl
  · intro n hn p hp h
    obtain ⟨j, l, hl, rfl, -⟩ := combN_dec hn
    obtain ⟨j', i, hi, rfl, -, -⟩ := combP_dec hp
    rw [combTmpl_tpos hl, combTmpl_apos hi] at h
    exact combPos_ne_anc hl hi h
  · intro q n hn h
    obtain ⟨j, l, hl, rfl, -⟩ := combN_dec hn
    obtain ⟨i, hi, j', -, hq⟩ := octPos_range q
    rw [combTmpl_tpos hl, zero_add] at h
    exact data_ne_combPos hi hl (hq.symm.trans h)
  · intro q p hp h
    obtain ⟨j, i', hi', rfl, -, -⟩ := combP_dec hp
    obtain ⟨i, -, j', -, hq⟩ := octPos_range q
    rw [combTmpl_apos hi', zero_add] at h
    exact data_ne_combAnc hi' (hq.symm.trans h)

end Round

end VerifiedCat
