/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Hamming.CSSTower
import FTQCLean.FT.Tower.Hamming.Gadgets

/-!
# CSS data of the quantum Hamming codes from the instruction lists of their gadgets

The instruction lists of the gadgets of the quantum Hamming code `Q_r`
(`FTQCLean.FT.Tower.Hamming.Gadgets`: the verified preparations of `|0̄…0̄⟩` and `|+̄…+̄⟩` and
Steane's error correction with verified ancillas) are fragments on numbered qubits
(`Reflect.Num.frag`), uniformly in `r`: the preparations act on a data block of `2^r - 1` qubits
and two check blocks, error correction on the data block and six ancilla blocks. With the rules
of the preparations and of error correction and the decoders as parameters (`Hamming.Rules`),
they form the code-specific data of the gadgets of a CSS code (`Hamming.cssData`, `CSS.Data`).

The sizes of these fragments are the lengths of the lists, so the bounds
`|P₀|, |P₊| ≤ 10 · 4^r` and `|E| ≤ 24 · 4^r` of the lists bound the fragments, uniformly in `r`
(`Hamming.card_prepZero_loc_le` and the following), and discharge the size hypotheses of the
threshold of the Hamming tower from register gadgets (`Hamming.exists_level_of_css`) with
`b = 2`, `c = 24` (`Hamming.exists_level_of_cssData`).

**Scope restriction (Hamming gadgets as hypotheses):** the rules, the decoders, the
code-specific checks of the register gadgets (`CSS.RChecks`) and the certificates of their
fault-free fragments remain hypotheses; only the fragments and their sizes are constructed.
Documented in `docs/paper-gaps/yamasaki_koashi_registers.tex`.

Source: Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets" (the gadgets of `Q_{r_l}`) and
Section `sec:constant_overhead`, eq. `bound`; Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Sections 12.4 and 13.1.

## Main definitions

* `FTQCLean.Tower.Hamming.prepNum`, `FTQCLean.Tower.Hamming.ecNum`: the numberings.
* `FTQCLean.Tower.Hamming.Rules`, `FTQCLean.Tower.Hamming.cssData`: the CSS data.

## Main statements

* `FTQCLean.Tower.Hamming.card_ec_loc_le`: `|E| ≤ 24 · 4^r`, and the same for the preparations.
* `FTQCLean.Tower.Hamming.exists_level_of_cssData`: the threshold of the Hamming tower with the
  size hypotheses discharged.
-/

open Finset

namespace FTQCLean.Tower.Hamming

open Reflect _root_.FTQCLean.Tower.Hamming.Gadgets

/-! ### The shape of the instruction lists -/

/-- **A list of instructions of the right shape**: the two qubits of a `CNOT` differ and every
other instruction acts on one qubit. -/
def Shaped (L : List RawOp) : Prop :=
  ∀ o ∈ L, (o.kind = .cnot → o.q0 ≠ o.q1) ∧ (o.kind ≠ .cnot → o.q1 = o.q0)

/-- Instruction lists of the right shape are closed under concatenation. -/
theorem Shaped.append {L L' : List RawOp} (h : Shaped L) (h' : Shaped L') : Shaped (L ++ L') := by
  intro o ho
  rcases List.mem_append.1 ho with ho | ho
  exacts [h o ho, h' o ho]

/-- The two qubits of a controlled-NOT of the encoder of `Q_r` differ (Gottesman, Section 12.4). -/
theorem encPairs_ne {r : ℕ} {p : ℕ × ℕ} (hp : p ∈ encPairs r) : p.1 ≠ p.2 := by
  simp only [encPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, bne_iff_ne] at hp
  obtain ⟨i, -, j, ⟨-, hj, -⟩, rfl⟩ := hp
  exact Ne.symm hj

/-- The encoder of `|0̄⟩^{⊗K_r}` has the right shape (Gottesman, Section 12.4). -/
theorem shaped_encZero (r b : ℕ) : Shaped (encZero r b) := by
  intro o ho
  simp only [encZero, List.mem_append, List.mem_map, List.mem_range] at ho
  rcases ho with ⟨j, -, rfl⟩ | ⟨p, hp, rfl⟩
  · split <;> exact ⟨fun h => (by cases h), fun _ => rfl⟩
  · have := encPairs_ne hp
    exact ⟨fun _ => (by dsimp only; omega), fun h => absurd rfl h⟩

/-- The encoder of `|+̄⟩^{⊗K_r}` has the right shape (Gottesman, Section 12.4). -/
theorem shaped_encPlus (r b : ℕ) : Shaped (encPlus r b) := by
  intro o ho
  simp only [encPlus, List.mem_append, List.mem_map, List.mem_range] at ho
  rcases ho with ⟨j, -, rfl⟩ | ⟨p, hp, rfl⟩
  · split <;> exact ⟨fun h => (by cases h), fun _ => rfl⟩
  · have := encPairs_ne hp
    exact ⟨fun _ => (by dsimp only; omega), fun h => absurd rfl h⟩

/-- A transversal controlled-NOT between distinct blocks has the right shape (Gottesman,
Section 12.1). -/
theorem shaped_transv (r c t : ℕ) (h : c ≠ t) : Shaped (transv r c t) := by
  intro o ho
  simp only [transv, List.mem_map, List.mem_range] at ho
  obtain ⟨j, -, rfl⟩ := ho
  exact ⟨fun _ => (by dsimp only; omega), fun h => absurd rfl h⟩

/-- A transversal measurement has the right shape. -/
theorem shaped_measAll (r : ℕ) (k : Kind) (hk : k ≠ .cnot) (b : ℕ) :
    Shaped (measAll r k b) := by
  intro o ho
  simp only [measAll, List.mem_map, List.mem_range] at ho
  obtain ⟨j, -, rfl⟩ := ho
  exact ⟨fun h => absurd h hk, fun _ => rfl⟩

/-- The verified preparation of `|0̄…0̄⟩` has the right shape (Gottesman, Section 12.3). -/
theorem shaped_prepZero (r : ℕ) (hn : 0 < blockLen r) : Shaped (prepZero r) :=
  (((((shaped_encZero r 0).append (shaped_encZero r _)).append (shaped_encZero r _)).append
    (shaped_transv r 0 _ (by omega))).append (shaped_measAll r .measZ (by decide) _)).append
    (shaped_transv r 0 _ (by omega)) |>.append (shaped_measAll r .measZ (by decide) _)

/-- The verified preparation of `|+̄…+̄⟩` has the right shape (Gottesman, Section 12.3). -/
theorem shaped_prepPlus (r : ℕ) (hn : 0 < blockLen r) : Shaped (prepPlus r) :=
  (((((shaped_encPlus r 0).append (shaped_encPlus r _)).append (shaped_encPlus r _)).append
    (shaped_transv r _ 0 (by omega))).append (shaped_measAll r .measX (by decide) _)).append
    (shaped_transv r _ 0 (by omega)) |>.append (shaped_measAll r .measX (by decide) _)

/-- Steane's error correction with verified ancillas has the right shape (Gottesman,
Section 12.4). -/
theorem shaped_ecList (r : ℕ) (hn : 0 < blockLen r) : Shaped (ecList r) := by
  have hX := shaped_measAll r .measX (by decide)
  have hZ := shaped_measAll r .measZ (by decide)
  have hP := shaped_encPlus r
  have hE := shaped_encZero r
  have hT := shaped_transv r
  exact ((((((((((((((((hP _).append (hP _)).append (hT _ _ (by omega))).append (hX _)).append
    (hP _)).append (hT _ _ (by omega))).append (hX _)).append (hT _ _ (by omega))).append
    (hZ _)).append (hE _)).append (hE _)).append (hT _ _ (by omega))).append (hZ _)).append
    (hE _)).append (hT _ _ (by omega))).append (hZ _)).append (hT _ _ (by omega)) |>.append
    (hX _)

/-! ### The numberings -/

/-- **The numbering of the qubits of a preparation of `Q_r`**: the qubit `j` of the data block is
`j`, the ancilla `a` of the two check blocks is `2^r - 1 + a`. -/
def prepNum (r : ℕ) (hn : 0 < blockLen r) :
    Num (Fin 1 × Fin (blockLen r) ⊕ Fin (2 * blockLen r)) where
  ι q := match q with
    | .inl p => p.2.val
    | .inr a => blockLen r + a.val
  dq m := if h : m < blockLen r then .inl (0, ⟨m, h⟩) else
    .inr ⟨(m - blockLen r) % (2 * blockLen r), Nat.mod_lt _ (by omega)⟩
  dq_ι q := by
    rcases q with ⟨j, b⟩ | a
    · simp [b.isLt, Subsingleton.elim j 0]
    · simp [Nat.mod_eq_of_lt a.isLt]

/-- The numbering of a preparation of `Q_r` is a bijection onto the qubits
`0, …, 3(2^r - 1) - 1`. -/
theorem prepNum_ι_dq (r : ℕ) (hn : 0 < blockLen r) (m : ℕ) (hm : m < 3 * blockLen r) :
    (prepNum r hn).ι ((prepNum r hn).dq m) = m := by
  by_cases h : m < blockLen r
  · simp [prepNum, h]
  · simp only [prepNum, h, ↓reduceDIte]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- **The numbering of the qubits of error correction of `Q_r`**: the qubit `j` of the data block
is `j`, the ancilla `a` of the six ancilla blocks is `2^r - 1 + a`. -/
def ecNum (r : ℕ) (hn : 0 < blockLen r) : Num (Fin (blockLen r) ⊕ Fin (6 * blockLen r)) where
  ι q := match q with
    | .inl b => b.val
    | .inr a => blockLen r + a.val
  dq m := if h : m < blockLen r then .inl ⟨m, h⟩ else
    .inr ⟨(m - blockLen r) % (6 * blockLen r), Nat.mod_lt _ (by omega)⟩
  dq_ι q := by
    rcases q with b | a
    · simp [b.isLt]
    · simp [Nat.mod_eq_of_lt a.isLt]

/-- The numbering of error correction of `Q_r` is a bijection onto the qubits
`0, …, 7(2^r - 1) - 1`. -/
theorem ecNum_ι_dq (r : ℕ) (hn : 0 < blockLen r) (m : ℕ) (hm : m < 7 * blockLen r) :
    (ecNum r hn).ι ((ecNum r hn).dq m) = m := by
  by_cases h : m < blockLen r
  · simp [ecNum, h]
  · simp only [ecNum, h, ↓reduceDIte]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

/-- The instructions of the verified preparation of `|0̄…0̄⟩` are valid for its numbering
(Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets"). -/
theorem valid_prepZero (r : ℕ) (hn : 0 < blockLen r) :
    ∀ o ∈ prepZero r, (prepNum r hn).Valid o := fun o ho =>
  have hw := prepZero_lt r o ho
  ⟨prepNum_ι_dq r hn _ (by omega), prepNum_ι_dq r hn _ (by omega), shaped_prepZero r hn o ho⟩

/-- The instructions of the verified preparation of `|+̄…+̄⟩` are valid for its numbering
(Yamasaki–Koashi, arXiv:2207.08826v3, Section "Gadgets"). -/
theorem valid_prepPlus (r : ℕ) (hn : 0 < blockLen r) :
    ∀ o ∈ prepPlus r, (prepNum r hn).Valid o := fun o ho =>
  have hw := prepPlus_lt r o ho
  ⟨prepNum_ι_dq r hn _ (by omega), prepNum_ι_dq r hn _ (by omega), shaped_prepPlus r hn o ho⟩

/-- The instructions of error correction are valid for its numbering (Yamasaki–Koashi,
arXiv:2207.08826v3, Section "Gadgets"). -/
theorem valid_ecList (r : ℕ) (hn : 0 < blockLen r) : ∀ o ∈ ecList r, (ecNum r hn).Valid o :=
  fun o ho =>
  have hw := ecList_lt r o ho
  ⟨ecNum_ι_dq r hn _ (by omega), ecNum_ι_dq r hn _ (by omega), shaped_ecList r hn o ho⟩

/-! ### The CSS data -/

/-- The verified preparation of `|0̄…0̄⟩` of `Q_r` as a fragment. -/
abbrev prepZeroFrag (r : ℕ) (hn : 0 < blockLen r) :
    Frag (Fin 1 × Fin (blockLen r) ⊕ Fin (2 * blockLen r)) :=
  (prepNum r hn).frag (prepZero r) (valid_prepZero r hn)

/-- The verified preparation of `|+̄…+̄⟩` of `Q_r` as a fragment. -/
abbrev prepPlusFrag (r : ℕ) (hn : 0 < blockLen r) :
    Frag (Fin 1 × Fin (blockLen r) ⊕ Fin (2 * blockLen r)) :=
  (prepNum r hn).frag (prepPlus r) (valid_prepPlus r hn)

/-- Steane's error correction of `Q_r` with verified ancillas as a fragment. -/
abbrev ecFrag (r : ℕ) (hn : 0 < blockLen r) : Frag (Fin (blockLen r) ⊕ Fin (6 * blockLen r)) :=
  (ecNum r hn).frag (ecList r) (valid_ecList r hn)

/-- **The rules and decoders of the gadgets of `Q_r`** (Gottesman, Sections 10.1.3 and 13.1):
the exponent of the transversal phase gate, the rules of the preparations and of error
correction on the fragments of the instruction lists, and the decoders of the measurements. -/
structure Rules (r : ℕ) (hn : 0 < blockLen r) where
  /-- The exponent `m` of the transversal phase gate `S ^ m`. -/
  sPow : ℕ
  /-- The rule of the preparation of `|0̄…0̄⟩`. -/
  trackZero : Symp (Fin 1 × Fin (blockLen r)) F2 → ((prepZeroFrag r hn).Loc → F2) →
    Symp (Fin 1 × Fin (blockLen r)) F2
  /-- The rule of the preparation of `|+̄…+̄⟩`. -/
  trackPlus : Symp (Fin 1 × Fin (blockLen r)) F2 → ((prepPlusFrag r hn).Loc → F2) →
    Symp (Fin 1 × Fin (blockLen r)) F2
  /-- The rule of error correction. -/
  ecTrack : Symp (Fin (blockLen r)) F2 → ((ecFrag r hn).Loc → F2) → Symp (Fin (blockLen r)) F2
  /-- The decoder of a measurement of `Z`. -/
  decZ : (Fin (blockLen r) → F2) → F2
  /-- The decoder of a measurement of `X`. -/
  decX : (Fin (blockLen r) → F2) → F2

/-- **The CSS data of the gadgets of `Q_r`** (Yamasaki–Koashi, arXiv:2207.08826v3, Section
"Gadgets"): the block of `2^r - 1` qubits, two check blocks of ancillas for a gate fragment, six
ancilla blocks for error correction, the fragments of the instruction lists of
`FTQCLean.FT.Tower.Hamming.Gadgets`, and the rules and decoders `R`. -/
def cssData (r : ℕ) (hn : 0 < blockLen r) (R : Rules r hn) : CSS.Data where
  B := Fin (blockLen r)
  bs := List.finRange _
  nodup := List.nodup_finRange _
  mem := List.mem_finRange
  GAnc := Fin (2 * blockLen r)
  EAnc := Fin (6 * blockLen r)
  sPow := R.sPow
  prepZero := prepZeroFrag r hn
  prepPlus := prepPlusFrag r hn
  trackZero := R.trackZero
  trackPlus := R.trackPlus
  ec := ecFrag r hn
  ecTrack := R.ecTrack
  decZ := R.decZ
  decX := R.decX

/-! ### The sizes -/

variable {r : ℕ} {hn : 0 < blockLen r} (R : Rules r hn)

/-- The block of `Q_r` has `2^r - 1` qubits (Yamasaki–Koashi, arXiv:2207.08826v3, Section
"Gadgets"). -/
theorem card_B : Fintype.card (cssData r hn R).B = 2 ^ r - 1 := Fintype.card_fin _

/-- **The preparation of `|0̄…0̄⟩` of `Q_r` has at most `10 · 4^r` locations.** -/
theorem card_prepZero_loc_le : Fintype.card (cssData r hn R).prepZero.Loc ≤ 10 * 4 ^ r := by
  change Fintype.card (Fin (prepZero r).length) ≤ _
  rw [Fintype.card_fin]
  exact length_prepZero_le_four_pow r

/-- **The preparation of `|+̄…+̄⟩` of `Q_r` has at most `10 · 4^r` locations.** -/
theorem card_prepPlus_loc_le : Fintype.card (cssData r hn R).prepPlus.Loc ≤ 10 * 4 ^ r := by
  change Fintype.card (Fin (prepPlus r).length) ≤ _
  rw [Fintype.card_fin]
  exact length_prepPlus_le_four_pow r

/-- **Error correction of `Q_r` has at most `24 · 4^r` locations.** -/
theorem card_ec_loc_le : Fintype.card (cssData r hn R).ec.Loc ≤ 24 * 4 ^ r := by
  change Fintype.card (Fin (ecList r).length) ≤ _
  rw [Fintype.card_fin]
  exact length_ecList_le_four_pow r

/-- **The sizes of the fragments of `Q_{15}`**: `189`, `189` and `438` locations. -/
theorem card_loc_four (R : Rules 4 (by decide)) :
    Fintype.card (cssData 4 (by decide) R).prepZero.Loc = 189 ∧
      Fintype.card (cssData 4 (by decide) R).prepPlus.Loc = 189 ∧
      Fintype.card (cssData 4 (by decide) R).ec.Loc = 438 := by
  change Fintype.card (Fin (prepZero 4).length) = 189 ∧ Fintype.card (Fin (prepPlus 4).length) =
    189 ∧ Fintype.card (Fin (ecList 4).length) = 438
  simp only [Fintype.card_fin]
  exact length_four

/-- The block of `Q_r` is nonempty for `r ≥ 1`. -/
theorem blockLen_pos (r : ℕ) (hr : 0 < r) : 0 < blockLen r := by
  have : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  simp only [blockLen]
  omega

/-! ### The threshold with the size hypotheses discharged -/

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **The threshold of the Hamming tower from the fragments of the instruction lists**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` with eq. `bound`):
`Hamming.exists_level_of_css` for the CSS data `Hamming.cssData (l + 3)` of `Q_{l+3}` at the
level `l + 1`, whose block and fragment sizes give `b = 2`, `c = 24`, so the threshold is
`2^{-2 α}` with `α = 6 (log₂ 148 + 2)`.

**Scope restriction (Hamming gadgets as hypotheses):** the rules `R l`, the codes, the
code-specific checks `X l` and the certificates `Θ l` remain hypotheses; documented in
`docs/paper-gaps/yamasaki_koashi_registers.tex`. -/
theorem exists_level_of_cssData (R : ∀ l, Rules (l + 2) (blockLen_pos _ (Nat.succ_pos _)))
    {C : ∀ l, CSSCode (cssData (l + 2) _ (R l)).B} (hC : ∀ l, (C l).IsSelfDual)
    (X : ∀ l, CSS.RChecks (cssData (l + 3) _ (R (l + 1))) (C (l + 1)) (Logical (l + 1)))
    (Θ : ∀ l, (X l).G.RTableauCert0) (hR : ∀ l k, (Θ l).R k ⊆ (X l).R k)
    (hRec : ∀ l, (Θ l).Rec ⊆ (X l).Rec) {G : ∀ l, RGadgets (Logical l)}
    (hG : ∀ l, G (l + 1) = (X l).G) (hs : ∀ l, (R (l + 1)).sPow ≤ 3)
    {p : ℝ} (hp : 0 ≤ p) (hpth : p < (2 : ℝ) ^ (-(2 * alpha (4 + 6 * 24) 2))) (T : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes Logical L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T → ∀ ν : AdvNoise (RCirc.regModel (regLevelCompile G L C₀)) I,
        (∀ l, ν.rate l ≤ p) → totalVariationDistance ν.out (RCirc.regModel C₀).ideal ≤ ε := by
  have h4 : ∀ l, 4 ^ (l + 3) = 2 ^ (2 * (l + 3)) := fun l => by rw [pow_mul]; norm_num
  refine exists_level_of_css (D := fun l => cssData (l + 2) _ (R l)) hC X Θ hR hRec hG
    (b := 2) (c := 24) (by norm_num) (fun l => ?_) hs (fun l => ?_) (fun l => ?_) (fun l => ?_)
    hp (by exact_mod_cast hpth) T hε
  · rw [card_B]
    exact (Nat.sub_le _ _).trans le_rfl
  · refine (card_prepZero_loc_le (R (l + 1))).trans ?_
    rw [h4]
    omega
  · refine (card_prepPlus_loc_le (R (l + 1))).trans ?_
    rw [h4]
    omega
  · refine (card_ec_loc_le (R (l + 1))).trans ?_
    rw [h4]

end FTQCLean.Tower.Hamming
