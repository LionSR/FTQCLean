/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.ECPath
import FTQCLean.FT.Threshold.AGP.Compiled.Compile

/-!
# The EC gadget with attempts on its own qubits

The EC gadget of a Steane block in the tower with attempts (Section 14.5.2; AGP §§6.2, 8.3)
acts on `105` qubits of the block: the data at `0–6`, the slots of the two ancillas at `7–13`
(`|0̄⟩`) and `14–20` (`|+̄⟩`), and for each attempt `a < 3` the ancillas `|0̄⟩`, `|+̄⟩` and their
verifiers at `21 + 28 a`, `35 + 28 a`, `28 + 28 a` and `42 + 28 a`. Its `342` locations are the
local locations `0–99` of AGP's EC gadget, each repeated for the three attempts, then the
locations `100–141`, the rests `100–113` being the switches that move the chosen attempts into
the slots.

With the chosen attempts `a₀` (of `|0̄⟩`) and `aP` (of `|+̄⟩`) fixed, the facts on the pull-back
of Pauli operators that make the ideal operator a syndrome operator are decided here, on bit
vectors. They give `MemTower.IsSyndromeOp` for every list of outcome bits, once the model is
placed on a padded Steane block.

## Main definitions

* `AGP.Compile.ecLoc`: the locations of the EC gadget with attempts on its `105` qubits.
* `AGP.Compile.ecSynP`: the syndrome the gadget reads off its outcome bits.

## Main statements

* `AGP.Compile.isSyndromeOp_ecLoc`: the ideal operator of the gadget, placed on a block, is a
  syndrome operator for the syndrome it reads.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.2, 5.1, 10.1.3 and 14.5.2; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§6.2, 8.3.
-/

open Finset




namespace AGP

namespace Compile

open CSSTower HilbertMB.MemTower Hamming743

/-! ### The local model -/

/-- A location of AGP's numbering placed along `ι`, the exchange `sw` being made before it. -/
def rlocAt {m : ℕ} (ι : ℕ → Fin m) (sw : Option (Fin m × Fin m)) (o : Op) : RLoc (Fin m) :=
  ⟨o.basis, o.place ι, sw⟩

/-- The local qubit of AGP's qubit `n` of the EC gadget (data `0–6`, ancillas `14–41`) in the
attempt `a`. -/
def ecAttQ (a n : ℕ) : Fin 105 :=
  Fin.ofNat 105 (if n < 14 then n else 21 + 28 * a + (n - 14))

/-- The local qubit of AGP's qubit `n` of the EC gadget after the switches: the `|0̄⟩` ancilla
(`14–20`) in its slot `7–13`, the `|+̄⟩` ancilla (`28–34`) in its slot `14–20`. -/
def ecMainQ (n : ℕ) : Fin 105 :=
  Fin.ofNat 105 (if n < 14 then n else if n < 21 then n - 7 else n - 14)

/-- The switch made before the local location `e` of the EC gadget: the rests `100–106` move
qubit `e - 100` of the attempt `a₀` of `|0̄⟩` into its slot, the rests `107–113` qubit `e - 107`
of the attempt `aP` of `|+̄⟩`. -/
def ecSw (a₀ aP e : ℕ) : Option (Fin 105 × Fin 105) :=
  if e < 100 then none
  else if e < 107 then
    some (Fin.ofNat 105 (7 + (e - 100)), Fin.ofNat 105 (21 + 28 * a₀ + (e - 100)))
  else if e < 114 then
    some (Fin.ofNat 105 (14 + (e - 107)), Fin.ofNat 105 (35 + 28 * aP + (e - 107)))
  else none

/-- **The attempts**: the local locations `0–99` of the EC gadget, each for the attempts `0, 1,
2` in turn. -/
def ecAtt : List (RLoc (Fin 105)) :=
  ((ec 0 0 false).take 100).flatMap fun o => (List.range 3).map fun a => rlocAt (ecAttQ a) none o

/-- **The rest of the EC gadget** with the chosen attempts `a₀`, `aP`: the local locations
`100–141`, the switches at the rests `100–113`. -/
def ecMain (z : Bool) (a₀ aP : ℕ) : List (RLoc (Fin 105)) :=
  ((ec 0 0 z).drop 100).zipIdx.map fun p => rlocAt ecMainQ (ecSw a₀ aP (100 + p.2)) p.1

/-- **The EC gadget with attempts on its own qubits**, the chosen attempts being `a₀` and `aP`. -/
def ecLoc (z : Bool) (a₀ aP : ℕ) : List (RLoc (Fin 105)) :=
  ecAtt ++ ecMain z a₀ aP

theorem length_ecAtt : ecAtt.length = 300 := by
  decide +kernel

theorem length_ecMain (z : Bool) (a₀ aP : ℕ) : (ecMain z a₀ aP).length = 42 := by
  simp [ecMain, AGP.length_ec]

theorem length_ecLoc (z : Bool) (a₀ aP : ℕ) : (ecLoc z a₀ aP).length = 342 := by
  rw [ecLoc, List.length_append, length_ecAtt, length_ecMain]

/-! ### Rows and flags -/

/-- The rows of the Hamming check matrix as bit vectors of the local data qubits: the position
`j` of the block is the local qubit `6 - j`. -/
def rowN : Fin 3 → ℕ :=
  ![120, 102, 85]

theorem checkMatrix_eq_rowN (i : Fin 3) (j : Fin 7) :
    checkMatrix i j = F2.ofBool ((rowN i).testBit (6 - j)) := by
  fin_cases i <;> fin_cases j <;> rfl

/-- The flags of the measurements of `X` on the `|0̄⟩` ancilla (local locations `328–334`) at the
bits of `r`. -/
def flagsX (r : ℕ) : List Bool :=
  (List.range 342).map (flagAt 328 1 r)

/-- The flags of the measurements of `Z` on the `|+̄⟩` ancilla (local locations `335–341`) at the
bits of `r`. -/
def flagsZ (r : ℕ) : List Bool :=
  (List.range 342).map (flagAt 335 1 r)

/-- The flags of the measurements of `Z` on the verifier of `|0̄⟩` of the attempt `a` (local
locations `258 + a + 3 t`) at the bits of `r`. -/
def flagsV0 (a r : ℕ) : List Bool :=
  (List.range 342).map (flagAt (258 + a) 3 r)

/-- The flags of the measurements of `X` on the verifier of `|+̄⟩` of the attempt `a` (local
locations `279 + a + 3 t`) at the bits of `r`. -/
def flagsVP (a r : ℕ) : List Bool :=
  (List.range 342).map (flagAt (279 + a) 3 r)

/-- The rows of the check matrix and the logical operator, as bit vectors. -/
def rowsL : List ℕ :=
  [120, 102, 85, 127]

/-! ### The pull-backs through the attempts -/

/-- The data checks, the logical operators and the identity pass the attempts. -/
theorem pathBackN_ecAtt_data : pathBackN ecAtt [] (0, 0) = some (0, 0) ∧ ∀ n ∈ rowsL,
    pathBackN ecAtt [] (n, 0) = some (n, 0) ∧ pathBackN ecAtt [] (0, n) = some (0, n) := by
  decide +kernel

/-- **The ancillas of every attempt absorb their stabilizers**: the checks of `|0̄⟩` and `Z̄`
on the `|0̄⟩` ancilla, the checks of `|+̄⟩` and `X̄` on the `|+̄⟩` ancilla. -/
theorem pathBackN_ecAtt_anc : ∀ a ∈ List.range 3, ∀ n ∈ rowsL,
    (n = 127 ∨ pathBackN ecAtt [] (n <<< (21 + 28 * a), 0) = some (0, 0)) ∧
      pathBackN ecAtt [] (n <<< (35 + 28 * a), 0) = some (0, 0) ∧
      pathBackN ecAtt [] (0, n <<< (21 + 28 * a)) = some (0, 0) ∧
      (n = 127 ∨ pathBackN ecAtt [] (0, n <<< (35 + 28 * a)) = some (0, 0)) := by
  decide +kernel

/-- The identity passes the attempts with the observables of the syndrome measurements. -/
theorem pathBackN_ecAtt_zero : ∀ n ∈ rowsL,
    pathBackN ecAtt (flagsX n) (0, 0) = some (0, 0) ∧
      pathBackN ecAtt (flagsZ n) (0, 0) = some (0, 0) := by
  decide +kernel

/-- **A check of a verifier pulls back to the identity**, with or without the observables of the
verifier measurements: the verified ancilla is in the code space. -/
theorem pathBackN_ecAtt_ver : ∀ a ∈ List.range 3, ∀ r ∈ rowsL,
    pathBackN ecAtt [] (0, r <<< (28 + 28 * a)) = some (0, 0) ∧
      pathBackN ecAtt (flagsV0 a r) (0, r <<< (28 + 28 * a)) = some (0, 0) ∧
      pathBackN ecAtt [] (r <<< (42 + 28 * a), 0) = some (0, 0) ∧
      pathBackN ecAtt (flagsVP a r) (r <<< (42 + 28 * a), 0) = some (0, 0) := by
  decide +kernel

/-! ### The pull-backs through the rest of the gadget -/

/-- **The data checks and logical operators pull back to the data and the chosen ancilla** they
are copied to by the transversal `CNOT`s. -/
theorem pathBackN_ecMain_data : ∀ z : Bool, ∀ a₀ ∈ List.range 3, ∀ aP ∈ List.range 3,
    ∀ n ∈ rowsL, pathBackN (ecMain z a₀ aP) [] (n, 0) = some (n ^^^ n <<< (35 + 28 * aP), 0) ∧
      pathBackN (ecMain z a₀ aP) [] (0, n) = some (0, n ^^^ n <<< (21 + 28 * a₀)) := by
  decide +kernel

/-- **A check on an ancilla slot pulls back to the check on the data and on the chosen
attempts**, and to the identity with the observables of the syndrome measurements. -/
theorem pathBackN_ecMain_syn : ∀ z : Bool, ∀ a₀ ∈ List.range 3, ∀ aP ∈ List.range 3,
    ∀ r ∈ rowsL, r = 127 ∨
    (pathBackN (ecMain z a₀ aP) [] (r <<< 7, 0) =
        some (r ^^^ r <<< (21 + 28 * a₀) ^^^ (bif z then 0 else r <<< (35 + 28 * aP)), 0) ∧
      pathBackN (ecMain z a₀ aP) ((flagsX r).drop 300) (r <<< 7, 0) = some (0, 0) ∧
      pathBackN (ecMain z a₀ aP) [] (0, r <<< 14) =
        some (0, r ^^^ r <<< (35 + 28 * aP) ^^^ (bif z then r <<< (21 + 28 * a₀) else 0)) ∧
      pathBackN (ecMain z a₀ aP) ((flagsZ r).drop 300) (0, r <<< 14) = some (0, 0)) := by
  decide +kernel

/-- The qubits of the verifiers of the attempts: `28 + 14 k + t`, `t < 7`. -/
def isVerQ (q : Fin 105) : Bool :=
  decide (28 ≤ q.val ∧ (q.val - 28) % 14 < 7)

/-- **The rest of the gadget does not touch the verifiers.** -/
theorem avoids_ecMain : ∀ z : Bool, ∀ a₀ ∈ List.range 3, ∀ aP ∈ List.range 3,
    (ecMain z a₀ aP).all (RLoc.avoids isVerQ) = true := by
  decide +kernel

/-- The checks on a verifier are supported on the verifiers, and its flags lie in the
attempts. -/
theorem ver_support : ∀ a ∈ List.range 3, ∀ r ∈ rowsL,
    (∀ q : Fin 105, isVerQ q = false →
      (r <<< (28 + 28 * a)).testBit q = false ∧ (r <<< (42 + 28 * a)).testBit q = false) ∧
    (∀ b ∈ (flagsV0 a r).drop 300, b = false) ∧ (∀ b ∈ (flagsVP a r).drop 300, b = false) := by
  decide +kernel

/-! ### The pull-backs through the whole gadget -/

section Whole

/-- A pull-back through the gadget from pull-backs through its two parts. -/
theorem pathBack_ecLoc_of {z : Bool} {a₀ aP : ℕ} {ss : List Bool} {p q : ℕ × ℕ}
    {w : SP (Fin 105)} (hM : pathBackN (ecMain z a₀ aP) (ss.drop 300) p = some q)
    (hA : pathBack ecAtt ss (ofBitsSP q) = some w) :
    pathBack (ecLoc z a₀ aP) ss (ofBitsSP p) = some w := by
  rw [ecLoc, pathBack_append, length_ecAtt, pathBack_of_pathBackN hM, Option.bind_some]
  exact hA

/-- Adding an `X` operator the attempts absorb does not change a pull-back through them. -/
theorem pathBack_ecAtt_xorX {a c : ℕ} {w : SP (Fin 105)}
    (hp : pathBack ecAtt [] (ofBitsSP (a, 0)) = some w)
    (hq : pathBackN ecAtt [] (c, 0) = some (0, 0)) :
    pathBack ecAtt [] (ofBitsSP (a ^^^ c, 0)) = some w := by
  have := pathBack_add ecAtt hp (pathBack_of_pathBackN hq)
  rwa [ofBitsSP_zero, add_zero, ← ofBitsSP_xor, Nat.xor_zero] at this

/-- Adding a `Z` operator the attempts absorb does not change a pull-back through them. -/
theorem pathBack_ecAtt_xorZ {b d : ℕ} {w : SP (Fin 105)}
    (hp : pathBack ecAtt [] (ofBitsSP (0, b)) = some w)
    (hq : pathBackN ecAtt [] (0, d) = some (0, 0)) :
    pathBack ecAtt [] (ofBitsSP (0, b ^^^ d)) = some w := by
  have := pathBack_add ecAtt hp (pathBack_of_pathBackN hq)
  rwa [ofBitsSP_zero, add_zero, ← ofBitsSP_xor, Nat.xor_zero] at this

theorem mem_rowsL (i : Fin 3) : rowN i ∈ rowsL ∧ rowN i ≠ 127 := by
  fin_cases i <;> decide

/-- **The data checks and logical operators pull back to themselves through the gadget.** -/
theorem pathBack_ecLoc_data {z : Bool} {a₀ aP : ℕ} (ha₀ : a₀ < 3) (haP : aP < 3) {n : ℕ}
    (hn : n ∈ rowsL) :
    pathBack (ecLoc z a₀ aP) [] (ofBitsSP (n, 0)) = some (ofBitsSP (n, 0)) ∧
      pathBack (ecLoc z a₀ aP) [] (ofBitsSP (0, n)) = some (ofBitsSP (0, n)) := by
  have hM := pathBackN_ecMain_data z a₀ (List.mem_range.2 ha₀) aP (List.mem_range.2 haP) n hn
  have hA := pathBackN_ecAtt_anc
  have hD := (pathBackN_ecAtt_data.2 n hn)
  refine ⟨pathBack_ecLoc_of (by rw [List.drop_nil]; exact hM.1) ?_,
    pathBack_ecLoc_of (by rw [List.drop_nil]; exact hM.2) ?_⟩
  · exact pathBack_ecAtt_xorX (pathBack_of_pathBackN hD.1) (hA aP (List.mem_range.2 haP) n hn).2.1
  · exact pathBack_ecAtt_xorZ (pathBack_of_pathBackN hD.2)
      (hA a₀ (List.mem_range.2 ha₀) n hn).2.2.1

/-- **A check on an ancilla slot pulls back to the data check**, and to the identity with the
observables of the syndrome measurements. -/
theorem pathBack_ecLoc_syn {z : Bool} {a₀ aP : ℕ} (ha₀ : a₀ < 3) (haP : aP < 3) (i : Fin 3) :
    pathBack (ecLoc z a₀ aP) [] (ofBitsSP (rowN i <<< 7, 0)) = some (ofBitsSP (rowN i, 0)) ∧
      pathBack (ecLoc z a₀ aP) (flagsX (rowN i)) (ofBitsSP (rowN i <<< 7, 0)) = some 0 ∧
      pathBack (ecLoc z a₀ aP) [] (ofBitsSP (0, rowN i <<< 14)) =
        some (ofBitsSP (0, rowN i)) ∧
      pathBack (ecLoc z a₀ aP) (flagsZ (rowN i)) (ofBitsSP (0, rowN i <<< 14)) = some 0 := by
  obtain ⟨hn, hne⟩ := mem_rowsL i
  have hM := (pathBackN_ecMain_syn z a₀ (List.mem_range.2 ha₀) aP (List.mem_range.2 haP) _
    hn).resolve_left hne
  have hA₀ := pathBackN_ecAtt_anc a₀ (List.mem_range.2 ha₀) _ hn
  have hAP := pathBackN_ecAtt_anc aP (List.mem_range.2 haP) _ hn
  have hD := pathBackN_ecAtt_data.2 _ hn
  have hZ := pathBackN_ecAtt_zero _ hn
  refine ⟨pathBack_ecLoc_of (by rw [List.drop_nil]; exact hM.1) ?_,
    pathBack_ecLoc_of hM.2.1 ?_, pathBack_ecLoc_of (by rw [List.drop_nil]; exact hM.2.2.1) ?_,
    pathBack_ecLoc_of hM.2.2.2 ?_⟩
  · have h₀ := pathBack_ecAtt_xorX (pathBack_of_pathBackN hD.1) (hA₀.1.resolve_left hne)
    cases z
    · exact pathBack_ecAtt_xorX h₀ hAP.2.1
    · rwa [Bool.cond_true, Nat.xor_zero]
  · rw [pathBack_of_pathBackN hZ.1, ofBitsSP_zero]
  · have h₀ := pathBack_ecAtt_xorZ (pathBack_of_pathBackN hD.2) (hAP.2.2.2.resolve_left hne)
    cases z
    · rwa [Bool.cond_false, Nat.xor_zero]
    · exact pathBack_ecAtt_xorZ h₀ hA₀.2.2.1
  · rw [pathBack_of_pathBackN hZ.2, ofBitsSP_zero]

/-- A pull-back through the gadget from pull-backs through its two parts. -/
theorem pathBack_ecLoc_of' {z : Bool} {a₀ aP : ℕ} {ss : List Bool} {p q w : SP (Fin 105)}
    (hM : pathBack (ecMain z a₀ aP) (ss.drop 300) p = some q)
    (hA : pathBack ecAtt ss q = some w) : pathBack (ecLoc z a₀ aP) ss p = some w := by
  rw [ecLoc, pathBack_append, length_ecAtt, hM, Option.bind_some]
  exact hA

/-- **A check on a verifier pulls back to the identity through the gadget**, with or without
the observables of the verifier measurements. -/
theorem pathBack_ecLoc_ver {z : Bool} {a₀ aP : ℕ} (ha₀ : a₀ < 3) (haP : aP < 3) {a : ℕ}
    (ha : a < 3) {r : ℕ} (hr : r ∈ rowsL) :
    pathBack (ecLoc z a₀ aP) [] (ofBitsSP (0, r <<< (28 + 28 * a))) = some 0 ∧
      pathBack (ecLoc z a₀ aP) (flagsV0 a r) (ofBitsSP (0, r <<< (28 + 28 * a))) = some 0 ∧
      pathBack (ecLoc z a₀ aP) [] (ofBitsSP (r <<< (42 + 28 * a), 0)) = some 0 ∧
      pathBack (ecLoc z a₀ aP) (flagsVP a r) (ofBitsSP (r <<< (42 + 28 * a), 0)) = some 0 := by
  obtain ⟨hs, h0, hP⟩ := ver_support a (List.mem_range.2 ha) r hr
  have hav := avoids_ecMain z a₀ (List.mem_range.2 ha₀) aP (List.mem_range.2 haP)
  have hV := pathBackN_ecAtt_ver a (List.mem_range.2 ha) r hr
  have hZ : ∀ q : Fin 105, isVerQ q = false →
      (ofBitsSP (0, r <<< (28 + 28 * a)) : SP (Fin 105)).1 q = 0 ∧
        (ofBitsSP (0, r <<< (28 + 28 * a)) : SP (Fin 105)).2 q = 0 := fun q hq => by
    simp [ofBitsSP, ofBits, (hs q hq).1]
  have hX : ∀ q : Fin 105, isVerQ q = false →
      (ofBitsSP (r <<< (42 + 28 * a), 0) : SP (Fin 105)).1 q = 0 ∧
        (ofBitsSP (r <<< (42 + 28 * a), 0) : SP (Fin 105)).2 q = 0 := fun q hq => by
    simp [ofBitsSP, ofBits, (hs q hq).2]
  have hnil : ∀ b ∈ ([] : List Bool).drop 300, b = false := by simp
  rw [← ofBitsSP_zero (m := 105)]
  exact ⟨pathBack_ecLoc_of' (pathBack_of_avoids hZ _ hav _ hnil) (pathBack_of_pathBackN hV.1),
    pathBack_ecLoc_of' (pathBack_of_avoids hZ _ hav _ h0) (pathBack_of_pathBackN hV.2.1),
    pathBack_ecLoc_of' (pathBack_of_avoids hX _ hav _ hnil) (pathBack_of_pathBackN hV.2.2.1),
    pathBack_ecLoc_of' (pathBack_of_avoids hX _ hav _ hP) (pathBack_of_pathBackN hV.2.2.2)⟩

/-- **A word outside the code has an odd overlap with a check or the all-ones word**
(Section 5.1): the words of zero syndrome and even parity are those orthogonal to the rows of
the check matrix and the all-ones word. -/
theorem exists_rowsL_of_not_code : ∀ w : CSSTower.W7,
    ¬(CSSTower.syn w = 0 ∧ CSSTower.par w = false) →
      ∃ r ∈ rowsL, ∑ t : Fin 7, F2.ofBool (r.testBit t) * F2.ofBool (w t) = 1 := by
  decide +kernel

end Whole

/-! ### The gadget on a padded block -/

section Block

variable {X : Type} [Fintype X] [DecidableEq X] {κ : Fin 105 ↪ Fin 7 ⊕ X}

/-- **The syndrome read by the EC gadget** off its measured bits `b`: the outcomes of the
measurements of `Z` on the `|+̄⟩` ancilla (local locations `335–341`) as the `X` part, those of
the measurements of `X` on the `|0̄⟩` ancilla (`328–334`) as the `Z` part, the position `j` of
the block being the local qubit `6 - j`. -/
def ecSynP (b : ℕ → Bool) : Pauli (Fin 7) :=
  ⟨fun j => F2.ofBool (b (341 - j)), fun j => F2.ofBool (b (334 - j)), 0⟩

omit [Fintype X] in
/-- A local pull-back placed on the block. -/
theorem pathBack_map_ofBitsSP {m : ℕ} {κ : Fin m ↪ Fin 7 ⊕ X} {Lloc : List (RLoc (Fin m))}
    {ss : List Bool} {p : ℕ × ℕ} {w : SP (Fin m)} (hN : pathBack Lloc ss (ofBitsSP p) = some w)
    {u : SP (Fin 7 ⊕ X)} (hu : comapSP κ u = ofBitsSP p) :
    pathBack (Lloc.map (RLoc.map κ)) ss u = some (extSP κ w u) := by
  rw [pathBack_map, hu, hN]
  rfl

omit [Fintype X] [DecidableEq X] in
theorem extSP_zero_extSP {m : ℕ} (κ : Fin m ↪ Fin 7 ⊕ X) (w : SP (Fin m)) :
    extSP κ 0 (extSP κ w 0) = 0 := by
  rw [extSP_extSP]
  exact Prod.ext (Function.extend_zero κ) (Function.extend_zero κ)

omit [Fintype X] [DecidableEq X] in
theorem comapSP_padSP_row (h : IsDataEmb κ) (i : Fin 3) :
    comapSP κ (padSP X (Pauli.ofX (checkMatrix i))) = ofBitsSP (rowN i, 0) ∧
      comapSP κ (padSP X (Pauli.ofZ (checkMatrix i))) = ofBitsSP (0, rowN i) := by
  have hb : rowN i < 2 ^ 7 := by fin_cases i <;> decide
  have h0 : (0 : ℕ) < 2 ^ 7 := by norm_num
  have hr : ∀ j : Fin 7, checkMatrix i j = F2.ofBool ((rowN i).testBit (6 - j)) :=
    checkMatrix_eq_rowN i
  have hz : ∀ j : Fin 7, (0 : F2) = F2.ofBool ((0 : ℕ).testBit (6 - j)) := fun j => by
    rw [Nat.zero_testBit, F2.ofBool_false]
  exact ⟨comapSP_padSP h hr hb hz h0, comapSP_padSP h hz h0 hr hb⟩

omit [Fintype X] [DecidableEq X] in
theorem comapSP_padSP_logical (h : IsDataEmb κ) :
    comapSP κ (padSP X Steane713.logicalX) = ofBitsSP (127, 0) ∧
      comapSP κ (padSP X Steane713.logicalZ) = ofBitsSP (0, 127) := by
  have h1 : ∀ j : Fin 7, (1 : F2) = F2.ofBool ((127 : ℕ).testBit (6 - j)) := fun j => by
    fin_cases j <;> rfl
  have hz : ∀ j : Fin 7, (0 : F2) = F2.ofBool ((0 : ℕ).testBit (6 - j)) := fun j => by
    rw [Nat.zero_testBit, F2.ofBool_false]
  exact ⟨comapSP_padSP h h1 (by norm_num) hz (by norm_num),
    comapSP_padSP h hz (by norm_num) h1 (by norm_num)⟩

omit [Fintype X] [DecidableEq X] in
theorem length_of_map_ecLoc {z : Bool} {a₀ aP : ℕ} {L : List (RLoc (Fin 7 ⊕ X) × Bool)}
    (hL : L.map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ)) : L.length = 342 := by
  rw [← List.length_map (f := Prod.fst), hL, List.length_map, length_ecLoc]

omit [Fintype X] [DecidableEq X] in
/-- **The sign of a flagged syndrome measurement** is the check read off the syndrome. -/
theorem ofBool_pathSgn_flags {L : List (RLoc (Fin 7 ⊕ X) × Bool)} (hlen : L.length = 342)
    (base : ℕ) (hb : base + 6 < 342) (i : Fin 3) (w : Fin 7 → F2)
    (hw : ∀ j : Fin 7, w j = F2.ofBool ((measBits L).getD (base + 6 - j) false)) :
    F2.ofBool (pathSgn L ((List.range 342).map (flagAt base 1 (rowN i)))) =
      checkMatrix i ⬝ᵥ w := by
  rw [← hlen, ofBool_pathSgn, hlen, sum_range_flagAt 342 base 1 _ one_pos (by omega), dotProduct]
  conv_rhs => rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun t _ => ?_
  have e1 : 6 - ((Fin.revPerm t : Fin 7) : ℕ) = t := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  have e2 : base + 6 - ((Fin.revPerm t : Fin 7) : ℕ) = base + 1 * t := by
    rw [Fin.revPerm_apply, Fin.val_rev]
    omega
  rw [checkMatrix_eq_rowN, hw, e1, e2]

/-- **The EC gadget with attempts is a syndrome operator** (Sections 3.2, 10.1.3 and 14.5.2):
for every list of outcome bits, its ideal operator placed on a padded Steane block keeps the
checks and the logical operators, and reads the syndrome `ecSynP` of its measured bits. -/
theorem isSyndromeOp_ecLoc (h : IsDataEmb κ) {z : Bool} {a₀ aP : ℕ} (ha₀ : a₀ < 3)
    (haP : aP < 3) (L : List (RLoc (Fin 7 ⊕ X) × Bool))
    (hL : L.map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ)) :
    IsSyndromeOp X (pathK L) (ecSynP fun k => (measBits L).getD k false) := by
  have hlen := length_of_map_ecLoc hL
  have hdata : ∀ {g : Pauli (Fin 7)} {p : ℕ × ℕ}, comapSP κ (padSP X g) = ofBitsSP p →
      pathBack (ecLoc z a₀ aP) [] (ofBitsSP p) = some (ofBitsSP p) →
      pathBack (L.map Prod.fst) [] (padSP X g) = some (padSP X g) := fun hu hN => by
    rw [hL, pathBack_map_ofBitsSP hN hu, ← hu, extSP_comapSP]
  have hsyn : ∀ {g : Pauli (Fin 7)} {p q : ℕ × ℕ} {ss : List Bool},
      comapSP κ (padSP X g) = ofBitsSP q →
      pathBack (ecLoc z a₀ aP) [] (ofBitsSP p) = some (ofBitsSP q) →
      pathBack (ecLoc z a₀ aP) ss (ofBitsSP p) = some 0 →
      pathBack (L.map Prod.fst) [] (extSP κ (ofBitsSP p) 0) = some (padSP X g) ∧
        pathBack (L.map Prod.fst) ss (extSP κ (ofBitsSP p) 0) = some 0 := fun hg h₁ h₂ => by
    rw [hL, pathBack_map_ofBitsSP h₁ (comapSP_extSP κ _ _),
      pathBack_map_ofBitsSP h₂ (comapSP_extSP κ _ _), extSP_zero_extSP,
      extSP_eq_padSP h hg (extSP_zero_off _)]
    exact ⟨rfl, rfl⟩
  refine isSyndromeOp_of_pathBack L _ (fun i => ?_) (fun i => ?_) ?_ ?_ (fun i => ?_)
    (fun i => ?_)
  · exact hdata (comapSP_padSP_row h i).1
      (pathBack_ecLoc_data ha₀ haP (mem_rowsL i).1).1
  · exact hdata (comapSP_padSP_row h i).2
      (pathBack_ecLoc_data ha₀ haP (mem_rowsL i).1).2
  · exact hdata (comapSP_padSP_logical h).1 (pathBack_ecLoc_data ha₀ haP (by decide)).1
  · exact hdata (comapSP_padSP_logical h).2 (pathBack_ecLoc_data ha₀ haP (by decide)).2
  · obtain ⟨h₁, h₂, -, -⟩ := pathBack_ecLoc_syn (z := z) ha₀ haP i
    obtain ⟨e₁, e₂⟩ := hsyn (comapSP_padSP_row h i).1 h₁ h₂
    refine ⟨_, _, e₁, e₂, ofBool_pathSgn_flags hlen 328 (by norm_num) i _ fun j => ?_⟩
    simp only [ecSynP]
  · obtain ⟨-, -, h₁, h₂⟩ := pathBack_ecLoc_syn (z := z) ha₀ haP i
    obtain ⟨e₁, e₂⟩ := hsyn (comapSP_padSP_row h i).2 h₁ h₂
    refine ⟨_, _, e₁, e₂, ofBool_pathSgn_flags hlen 335 (by norm_num) i _ fun j => ?_⟩
    simp only [ecSynP]

omit [Fintype X] [DecidableEq X] in
/-- The sign of the flagged verifier measurements of an attempt is the overlap of the check with
the word recorded by the verifier. -/
theorem ofBool_pathSgn_ver {L : List (RLoc (Fin 7 ⊕ X) × Bool)} (hlen : L.length = 342)
    (base : ℕ) (hb : base + 18 < 342) (r : ℕ) :
    F2.ofBool (pathSgn L ((List.range 342).map (flagAt base 3 r))) =
      ∑ t : Fin 7, F2.ofBool (r.testBit t) *
        F2.ofBool ((measBits L).getD (base + 3 * t) false) := by
  rw [← hlen, ofBool_pathSgn, hlen, sum_range_flagAt 342 base 3 _ (by norm_num) (by omega)]

/-- **An attempt whose verifier records a word outside the code kills the ideal operator of the
gadget** (Sections 5.1 and 14.5.2): the verified ancilla is in the code space, so its verifier
records only codewords. -/
theorem pathK_eq_zero_of_not_code {z : Bool} {a₀ aP : ℕ} (ha₀ : a₀ < 3)
    (haP : aP < 3) (L : List (RLoc (Fin 7 ⊕ X) × Bool))
    (hL : L.map Prod.fst = (ecLoc z a₀ aP).map (RLoc.map κ)) {a : ℕ} (ha : a < 3) (isP : Bool)
    (hw : ¬(CSSTower.syn (fun t : Fin 7 =>
        (measBits L).getD ((bif isP then 279 else 258) + a + 3 * t) false) = 0 ∧
      CSSTower.par (fun t : Fin 7 =>
        (measBits L).getD ((bif isP then 279 else 258) + a + 3 * t) false) = false)) :
    pathK L = 0 := by
  obtain ⟨r, hr, hodd⟩ := exists_rowsL_of_not_code _ hw
  have hlen := length_of_map_ecLoc hL
  have key : ∀ {p : ℕ × ℕ} {ss : List Bool},
      pathBack (ecLoc z a₀ aP) [] (ofBitsSP p) = some 0 →
      pathBack (ecLoc z a₀ aP) ss (ofBitsSP p) = some 0 →
      F2.ofBool (pathSgn L ss) = 1 → pathK L = 0 := by
    intro p ss h₁ h₂ hs
    refine pathK_eq_zero_of_pathBack (u := extSP κ (ofBitsSP p) 0) (ss := ss) ?_ ?_ ?_
    · rw [hL, pathBack_map_ofBitsSP h₁ (comapSP_extSP κ _ _), extSP_zero_extSP]
    · rw [hL, pathBack_map_ofBitsSP h₂ (comapSP_extSP κ _ _), extSP_zero_extSP]
    · cases hsg : pathSgn L ss
      · rw [hsg, F2.ofBool_false] at hs
        exact absurd hs zero_ne_one
      · rfl
  obtain ⟨h₁, h₂, h₃, h₄⟩ := pathBack_ecLoc_ver (z := z) ha₀ haP ha hr
  cases isP
  · refine key h₁ h₂ ?_
    rw [flagsV0, ofBool_pathSgn_ver hlen (258 + a) (by omega)]
    simpa using hodd
  · refine key h₃ h₄ ?_
    rw [flagsVP, ofBool_pathSgn_ver hlen (279 + a) (by omega)]
    simpa using hodd

end Block

end Compile

end AGP
