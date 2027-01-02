/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.ECLight
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedCalcBits
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedCalcMap

/-!
# Syndrome operators from the pull-back of Pauli operators

The ideal operator `K` of a list of CSS locations with outcome bits commutes with a Pauli operator
`P` when `P` pulls back through the list to itself, and it absorbs `P` with a sign when an
operator `u` on the measured qubits pulls back both to `P` and, with the observables of the
measurements multiplied in, to the identity; the sign is the sum of the flagged outcome bits
(Sections 3.2 and 10.1.3). When `u` pulls back to the identity in both ways and the sign is `1`,
`K = -K`, so `K = 0`: the outcome bits contradict the stabilizer of the prepared state.

For a padded Steane block this gives the fields of `MemTower.IsSyndromeOp` from classical facts
on the list of locations, which can be decided.

## Main statements

* `CSSTower.ofBool_pathSgn`: the sign bit is the sum of the measured bits at the flagged
  positions.
* `CSSTower.commute_toMatrix_pathK`, `CSSTower.pathK_mul_toMatrix`,
  `CSSTower.pathK_eq_zero_of_pathBack`: the three consequences above.
* `MemTower.isSyndromeOp_of_pathBack`: a syndrome operator from pull-backs.
* `MemTower.comapSP_padSP`, `MemTower.extSP_eq_padSP`: the padded data operators on a local
  model, the data qubit `i` of the model being the position `6 - i` of the block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.2, 5.1 and 10.1.3.
-/

open Finset Matrix

namespace CSSTower

section Rules

variable {Q : Type} [DecidableEq Q]

omit [DecidableEq Q] in
/-- With no observable multiplied in, the sign bit is `0`. -/
theorem pathSgn_nil_right : ∀ L : List (RLoc Q × Bool), pathSgn L [] = false
  | [] => rfl
  | _ :: L => by rw [pathSgn, List.headD_nil, List.tail_nil, pathSgn_nil_right L]; rfl

omit [DecidableEq Q] in
/-- The outcome bits of the measurements of a list of locations, `false` at the other
locations. -/
def measBits (L : List (RLoc Q × Bool)) : List Bool :=
  L.map fun i => i.1.isMeas && i.2

omit [DecidableEq Q] in
/-- **The sign bit is the sum of the measured bits at the flagged positions.** -/
theorem ofBool_pathSgn : ∀ (L : List (RLoc Q × Bool)) (g : ℕ → Bool),
    F2.ofBool (pathSgn L ((List.range L.length).map g)) =
      ∑ k ∈ Finset.range L.length, F2.ofBool (g k && (measBits L).getD k false)
  | [], _ => by simp [pathSgn]
  | i :: L, g => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, pathSgn,
      List.headD_cons, List.tail_cons, F2.ofBool_xor, ofBool_pathSgn L (g ∘ Nat.succ),
      Finset.sum_range_succ', add_comm]
    simp only [measBits, List.map_cons, List.getD_cons_succ, List.getD_cons_zero,
      Function.comp_apply, Bool.and_assoc]

/-- **The pull-back through a concatenation** is the pull-back through the second part, then
through the first. -/
theorem pathBack_append (A B : List (RLoc Q)) (ss : List Bool) (v : SP Q) :
    pathBack (A ++ B) ss v = (pathBack B (ss.drop A.length) v).bind (pathBack A ss) := by
  induction A generalizing ss with
  | nil =>
    rw [List.nil_append, List.length_nil, List.drop_zero]
    cases pathBack B ss v <;> rfl
  | cons i A ih =>
    rw [List.cons_append, pathBack, ih, Option.bind_assoc, List.length_cons, ← List.drop_tail]
    rfl

theorem swSP_add (sw : Option (Q × Q)) (v w : SP Q) : swSP sw (v + w) = swSP sw v + swSP sw w := by
  cases sw <;> rfl

theorem opX_add (β : Bool) (op : Op Q) (x y : Q → F2) :
    opX β op (x + y) = opX β op x + opX β op y := by
  funext q
  cases op with
  | prep a => by_cases h : q = a <;> simp [opX, h]
  | cnot a c _ =>
    cases β <;> simp only [opX, Function.update_apply, Pi.add_apply] <;> split_ifs <;> ring
  | meas _ => rfl
  | wait _ => rfl

theorem opPush_add (β : Bool) (op : Op Q) (v w : SP Q) :
    opPush β op (v + w) = opPush β op v + opPush β op w :=
  Prod.ext (opX_add β op v.1 w.1) (opX_add (!β) op v.2 w.2)

omit [DecidableEq Q] in
theorem obsBit_add (β : Bool) (q : Q) (v w : SP Q) :
    obsBit β q (v + w) = obsBit β q v + obsBit β q w := by
  cases β <;> rfl

theorem clr_add (q : Q) (v w : SP Q) : clr q (v + w) = clr q v + clr q w := by
  refine Prod.ext (funext fun p => ?_) (funext fun p => ?_) <;>
    by_cases h : p = q <;> simp [clr, h]

/-- **The pull-back through a shape is additive**, without the observable multiplied in. -/
theorem opBack_add {β : Bool} {op : Op Q} {v w v' w' : SP Q}
    (hv : opBack β false op v = some v') (hw : opBack β false op w = some w') :
    opBack β false op (v + w) = some (v' + w') := by
  cases op with
  | prep q =>
    simp only [opBack] at hv hw ⊢
    split_ifs at hv with h₁
    split_ifs at hw with h₂
    cases hv
    cases hw
    simp [obsBit_add, h₁, h₂, clr_add]
  | cnot a c h =>
    simp only [opBack, Option.some.injEq] at hv hw ⊢
    rw [← hv, ← hw, opPush_add]
  | meas q =>
    simp only [opBack, Bool.false_eq_true, ↓reduceIte] at hv hw ⊢
    split_ifs at hv with h₁
    split_ifs at hw with h₂
    cases hv
    cases hw
    simp [obsBit_add, h₁, h₂]
  | wait q =>
    simp only [opBack, Option.some.injEq] at hv hw ⊢
    rw [hv, hw]

theorem RLoc.back_add (i : RLoc Q) {v w v' w' : SP Q} (hv : i.back false v = some v')
    (hw : i.back false w = some w') : i.back false (v + w) = some (v' + w') := by
  rw [RLoc.back, Option.map_eq_some_iff] at hv hw
  obtain ⟨a, ha, rfl⟩ := hv
  obtain ⟨b, hb, rfl⟩ := hw
  rw [RLoc.back, opBack_add ha hb, Option.map_some, swSP_add]

/-- **The pull-back through a list of locations is additive**, with no observable multiplied
in. -/
theorem pathBack_add : ∀ (L : List (RLoc Q)) {v w v' w' : SP Q},
    pathBack L [] v = some v' → pathBack L [] w = some w' → pathBack L [] (v + w) = some (v' + w')
  | [], _, _, _, _, hv, hw => by
    cases hv
    cases hw
    rfl
  | i :: L, _, _, _, _, hv, hw => by
    rw [pathBack, List.tail_nil, List.headD_nil, Option.bind_eq_some_iff] at hv hw ⊢
    obtain ⟨a, ha, ha'⟩ := hv
    obtain ⟨b, hb, hb'⟩ := hw
    exact ⟨a + b, pathBack_add L ha hb, i.back_add ha' hb'⟩

/-- The qubits of an exchange, if any, as a list. -/
def swList : Option (Q × Q) → List Q
  | some p => [p.1, p.2]
  | none => []

/-- **A location avoids the qubits where `V` holds**: neither its shape nor its exchange
touches them. -/
def RLoc.avoids (V : Q → Bool) (i : RLoc Q) : Bool :=
  (i.op.supp ++ swList i.sw).all fun q => !V q

theorem swVec_some_of_eq {p : Q × Q} {x : Q → F2} (h : x p.1 = x p.2) :
    swVec (some p) x = x := by
  funext q
  simp only [swVec, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2
  · rw [h1, h]
  · rw [h2, h]
  · rfl

/-- **A location passes a Pauli operator it does not touch**, with no observable multiplied
in. -/
theorem RLoc.back_of_avoids {V : Q → Bool} {i : RLoc Q} (hi : i.avoids V = true) {v : SP Q}
    (hv : ∀ q, V q = false → v.1 q = 0 ∧ v.2 q = 0) : i.back false v = some v := by
  obtain ⟨β, op, sw⟩ := i
  simp only [RLoc.avoids, List.all_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hi
  have hop : ∀ q ∈ op.supp, v.1 q = 0 ∧ v.2 q = 0 := fun q hq =>
    hv q (hi q (List.mem_append_left _ hq))
  have hsw : swSP sw v = v := by
    cases sw with
    | none => rfl
    | some p =>
      have h1 := hv _ (hi p.1 (List.mem_append_right _ (by simp [swList])))
      have h2 := hv _ (hi p.2 (List.mem_append_right _ (by simp [swList])))
      exact Prod.ext (swVec_some_of_eq (h1.1.trans h2.1.symm))
        (swVec_some_of_eq (h1.2.trans h2.2.symm))
  have hb : opBack β false op v = some v := by
    cases op with
    | prep q =>
      obtain ⟨h1, h2⟩ := hop q (by simp [Op.supp])
      have ho : obsBit β q v = 0 := by cases β <;> simp [obsBit, h1, h2]
      rw [opBack, ite_eq_left_of_eq_true _ _ (eq_true ho)]
      exact congrArg some (Prod.ext (Function.update_eq_self_iff.2 h1.symm)
        (Function.update_eq_self_iff.2 h2.symm))
    | cnot a c h =>
      obtain ⟨ha1, ha2⟩ := hop a (by simp [Op.supp])
      obtain ⟨hc1, hc2⟩ := hop c (by simp [Op.supp])
      rw [opBack]
      refine congrArg some (Prod.ext ?_ ?_) <;> cases β <;> simp [opPush, opX, ha1, ha2, hc1, hc2]
    | meas q =>
      obtain ⟨h1, h2⟩ := hop q (by simp [Op.supp])
      have ho : obsBit β q v = 0 := by cases β <;> simp [obsBit, h1, h2]
      rw [opBack, ite_eq_left_of_eq_true _ _ (eq_true ho)]
      rfl
    | wait q => rfl
  rw [RLoc.back, hb, Option.map_some, hsw]

/-- **A list of locations passes a Pauli operator none of them touches**, when no observable is
multiplied in. -/
theorem pathBack_of_avoids {V : Q → Bool} {v : SP Q}
    (hv : ∀ q, V q = false → v.1 q = 0 ∧ v.2 q = 0) :
    ∀ (L : List (RLoc Q)), L.all (RLoc.avoids V) = true → ∀ ss : List Bool,
      (∀ b ∈ ss, b = false) → pathBack L ss v = some v
  | [], _, _, _ => rfl
  | i :: L, hL, ss, hss => by
    rw [List.all_cons, Bool.and_eq_true] at hL
    have hh : ss.headD false = false := by
      cases ss with
      | nil => rfl
      | cons b ss => exact hss b (List.mem_cons.2 (Or.inl rfl))
    rw [pathBack, pathBack_of_avoids hv L hL.2 ss.tail fun b hb => hss b (List.mem_of_mem_tail hb),
      Option.bind_some, hh, RLoc.back_of_avoids hL.1 hv]

end Rules

section Flags

/-- **The flag at `k` of the bits of `r` on the positions `b + s t`**, `t < 7`. -/
def flagAt (b s r k : ℕ) : Bool :=
  decide (b ≤ k ∧ (k - b) % s = 0 ∧ (k - b) / s < 7) && r.testBit ((k - b) / s)

theorem flagAt_add_mul (b s r t : ℕ) (hs : 0 < s) (ht : t < 7) :
    flagAt b s r (b + s * t) = r.testBit t := by
  have h1 : (b + s * t - b) = s * t := by omega
  simp [flagAt, h1, Nat.mul_div_cancel_left t hs, ht]

/-- **The sum of the flagged bits** of `m` on the positions `b + s t`, `t < 7`. -/
theorem sum_range_flagAt (n b s r : ℕ) (hs : 0 < s) (hn : b + s * 6 < n) (m : ℕ → Bool) :
    ∑ k ∈ Finset.range n, F2.ofBool (flagAt b s r k && m k) =
      ∑ t : Fin 7, F2.ofBool (r.testBit t) * F2.ofBool (m (b + s * t)) := by
  have hinj : Set.InjOn (fun t : ℕ => b + s * t) (Finset.range 7 : Set ℕ) := fun x _ y _ h => by
    simp only at h
    exact Nat.eq_of_mul_eq_mul_left hs (by omega)
  rw [Fin.sum_univ_eq_sum_range (fun t => F2.ofBool (r.testBit t) * F2.ofBool (m (b + s * t))),
    ← Finset.sum_subset (s₁ := (Finset.range 7).image fun t => b + s * t), Finset.sum_image hinj]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [flagAt_add_mul b s r t hs (Finset.mem_range.1 ht), F2.ofBool_and]
  · intro k hk
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hk
    have := Finset.mem_range.1 ht
    exact Finset.mem_range.2 (by nlinarith)
  · intro k _ hk
    have hf : flagAt b s r k = false := by
      by_contra hne
      have hfl : flagAt b s r k = true := by simpa using hne
      simp only [flagAt, Bool.and_eq_true, decide_eq_true_eq] at hfl
      obtain ⟨⟨hb, hmod, hlt⟩, -⟩ := hfl
      exact hk (Finset.mem_image.2 ⟨(k - b) / s, Finset.mem_range.2 hlt, by
        have := Nat.div_add_mod (k - b) s
        omega⟩)
    rw [hf, Bool.false_and, F2.ofBool_false]

end Flags

section Bits

variable {m : ℕ}

theorem ofBits_xor (a b : ℕ) : (ofBits (a ^^^ b) : Fin m → F2) = ofBits a + ofBits b := by
  funext i
  simp [ofBits, Nat.testBit_xor, F2.ofBool_xor]

theorem ofBitsSP_xor (a b c d : ℕ) :
    (ofBitsSP (a ^^^ c, b ^^^ d) : SP (Fin m)) = ofBitsSP (a, b) + ofBitsSP (c, d) :=
  Prod.ext (ofBits_xor a c) (ofBits_xor b d)

theorem ofBitsSP_zero : (ofBitsSP (0, 0) : SP (Fin m)) = 0 := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp [ofBitsSP, ofBits, Nat.zero_testBit]

/-- The pull-back on bit vectors through a concatenation. -/
theorem pathBackN_append (A B : List (RLoc (Fin m))) (ss : List Bool) (p : ℕ × ℕ) :
    pathBackN (A ++ B) ss p = (pathBackN B (ss.drop A.length) p).bind (pathBackN A ss) := by
  induction A generalizing ss with
  | nil =>
    rw [List.nil_append, List.length_nil, List.drop_zero]
    cases pathBackN B ss p <;> rfl
  | cons i A ih =>
    rw [List.cons_append, pathBackN, ih, Option.bind_assoc, List.length_cons, ← List.drop_tail]
    rfl

/-- A pull-back on bit vectors through a concatenation, in two steps. -/
theorem pathBackN_append_of {A B : List (RLoc (Fin m))} {ss : List Bool} {p q r : ℕ × ℕ}
    (hB : pathBackN B (ss.drop A.length) p = some q) (hA : pathBackN A ss q = some r) :
    pathBackN (A ++ B) ss p = some r := by
  rw [pathBackN_append, hB]
  exact hA

end Bits

section Path

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A Pauli operator that pulls back to itself commutes with the ideal operator.** -/
theorem commute_toMatrix_pathK {L : List (RLoc Q × Bool)} {P : Pauli Q}
    (h : pathBack (L.map Prod.fst) [] (P.x, P.z) = some (P.x, P.z)) :
    Commute (Pauli.toMatrix P) (pathK L) := by
  have e := spMat_mul_pathK L [] h
  rw [pathSgn_nil_right, F2.ofBool_false, F2.sign_zero, one_smul] at e
  rw [toMatrix_eq_smul_spMat]
  exact Commute.smul_left e _

/-- **A Pauli operator read off the measurements is absorbed with the sign of the flagged
outcome bits**: an operator `u` pulls back to `P` and, with the observables multiplied in, to the
identity. -/
theorem pathK_mul_toMatrix {L : List (RLoc Q × Bool)} {P : Pauli Q} (hP : P.phase = 0)
    {u : SP Q} {ss : List Bool} (h₁ : pathBack (L.map Prod.fst) [] u = some (P.x, P.z))
    (h₂ : pathBack (L.map Prod.fst) ss u = some 0) :
    pathK L * Pauli.toMatrix P = F2.sign ℂ (F2.ofBool (pathSgn L ss)) • pathK L := by
  have e₁ := spMat_mul_pathK L [] h₁
  have e₂ := spMat_mul_pathK L ss h₂
  rw [pathSgn_nil_right, F2.ofBool_false, F2.sign_zero, one_smul] at e₁
  rw [toMatrix_eq_smul_spMat, hP, AddChar.map_zero_eq_one, one_smul, ← e₁, e₂,
    show spMat (0 : SP Q) = 1 from pmat_zero_zero, Matrix.mul_one]

/-- **Outcome bits against the stabilizer give the zero operator**: an operator pulling back to
the identity in both ways, with the sign bit `1`. -/
theorem pathK_eq_zero_of_pathBack {L : List (RLoc Q × Bool)} {u : SP Q} {ss : List Bool}
    (h₁ : pathBack (L.map Prod.fst) [] u = some 0) (h₂ : pathBack (L.map Prod.fst) ss u = some 0)
    (hs : pathSgn L ss = true) : pathK L = 0 := by
  have e₁ := spMat_mul_pathK L [] h₁
  rw [spMat_mul_pathK L ss h₂, pathSgn_nil_right, hs, F2.ofBool_false, F2.ofBool_true,
    F2.sign_zero, F2.sign_one, one_smul, neg_one_smul,
    show spMat (0 : SP Q) = 1 from pmat_zero_zero, Matrix.mul_one] at e₁
  have h2 : (2 : ℂ) • pathK L = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← e₁]
    exact neg_add_cancel _
  exact (smul_eq_zero.1 h2).resolve_left two_ne_zero

end Path

end CSSTower

namespace HilbertMB

namespace MemTower

open CSSTower Hamming743

variable (X : Type) [Fintype X] [DecidableEq X]

/-- A Pauli operator of the data qubits on a padded block, without its phase. -/
def padSP (g : Pauli (Fin 7)) : SP (Fin 7 ⊕ X) :=
  ((padP X g).x, (padP X g).z)

variable {X}

/-- **A syndrome operator from pull-backs** (Sections 3.2 and 10.1.3): the checks and the
logical operators of the padded Steane block pull back to themselves, and every check is read
off the measurements with the sign `P₀` gives it. -/
theorem isSyndromeOp_of_pathBack (L : List (RLoc (Fin 7 ⊕ X) × Bool)) (P₀ : Pauli (Fin 7))
    (hcX : ∀ i, pathBack (L.map Prod.fst) [] (padSP X (Pauli.ofX (checkMatrix i))) =
      some (padSP X (Pauli.ofX (checkMatrix i))))
    (hcZ : ∀ i, pathBack (L.map Prod.fst) [] (padSP X (Pauli.ofZ (checkMatrix i))) =
      some (padSP X (Pauli.ofZ (checkMatrix i))))
    (hlX : pathBack (L.map Prod.fst) [] (padSP X Steane713.logicalX) =
      some (padSP X Steane713.logicalX))
    (hlZ : pathBack (L.map Prod.fst) [] (padSP X Steane713.logicalZ) =
      some (padSP X Steane713.logicalZ))
    (hsX : ∀ i, ∃ (u : SP (Fin 7 ⊕ X)) (ss : List Bool),
      pathBack (L.map Prod.fst) [] u = some (padSP X (Pauli.ofX (checkMatrix i))) ∧
      pathBack (L.map Prod.fst) ss u = some 0 ∧
      F2.ofBool (pathSgn L ss) = checkMatrix i ⬝ᵥ P₀.z)
    (hsZ : ∀ i, ∃ (u : SP (Fin 7 ⊕ X)) (ss : List Bool),
      pathBack (L.map Prod.fst) [] u = some (padSP X (Pauli.ofZ (checkMatrix i))) ∧
      pathBack (L.map Prod.fst) ss u = some 0 ∧
      F2.ofBool (pathSgn L ss) = checkMatrix i ⬝ᵥ P₀.x) :
    IsSyndromeOp X (pathK L) P₀ where
  commX i := commute_toMatrix_pathK (hcX i)
  commZ i := commute_toMatrix_pathK (hcZ i)
  synX i := by
    obtain ⟨u, ss, h₁, h₂, h₃⟩ := hsX i
    rw [pathK_mul_toMatrix rfl h₁ h₂, h₃]
  synZ i := by
    obtain ⟨u, ss, h₁, h₂, h₃⟩ := hsZ i
    rw [pathK_mul_toMatrix rfl h₁ h₂, h₃]
  logX := commute_toMatrix_pathK hlX
  logZ := commute_toMatrix_pathK hlZ

/-! ### Local models -/

section Local

variable {m : ℕ} (κ : Fin m ↪ Fin 7 ⊕ X)

/-- **The data qubits of a local model**: the local qubit `q < 7` is the position `6 - q` of the
block, and the other local qubits are padding. -/
structure IsDataEmb : Prop where
  data : ∀ (q : Fin m) (hq : q.val < 7), κ q = Sum.inl (Fin.rev ⟨q, hq⟩)
  pad : ∀ q : Fin m, 7 ≤ q.val → ∀ j, κ q ≠ Sum.inl j
  le : 7 ≤ m

variable {κ}

omit [Fintype X] [DecidableEq X] in
theorem IsDataEmb.mem_range (h : IsDataEmb κ) (j : Fin 7) : ∃ a, κ a = Sum.inl j :=
  ⟨⟨6 - j, by have := h.le; omega⟩, by
    rw [h.data _ (by simp only; omega)]
    congr 1
    ext
    simp only [Fin.val_rev]
    omega⟩

omit [Fintype X] [DecidableEq X] in
/-- **A padded data operator read on a local model** is the bit vector of its reversed data
part. -/
theorem comapSP_padSP (h : IsDataEmb κ) {g : Pauli (Fin 7)} {nx nz : ℕ}
    (hx : ∀ j : Fin 7, g.x j = F2.ofBool (nx.testBit (6 - j))) (hnx : nx < 2 ^ 7)
    (hz : ∀ j : Fin 7, g.z j = F2.ofBool (nz.testBit (6 - j))) (hnz : nz < 2 ^ 7) :
    comapSP κ (padSP X g) = ofBitsSP (nx, nz) := by
  have key : ∀ (w : Fin 7 → F2) (n : ℕ), (∀ j : Fin 7, w j = F2.ofBool (n.testBit (6 - j))) →
      n < 2 ^ 7 → (Sum.elim w 0) ∘ κ = ofBits n := by
    intro w n hw hn
    funext q
    rw [Function.comp_apply, ofBits]
    by_cases hq : q.val < 7
    · rw [h.data q hq, Sum.elim_inl, hw, Fin.val_rev]
      congr 2
      simp only
      omega
    · cases hκ : κ q with
      | inl j => exact absurd hκ (h.pad q (by omega) j)
      | inr x =>
        rw [Sum.elim_inr, Pi.zero_apply,
          Nat.testBit_eq_false_of_lt (hn.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]
        rfl
  exact Prod.ext (key g.x nx hx hnx) (key g.z nz hz hnz)

omit [Fintype X] [DecidableEq X] in
/-- **A local pull-back extended by an operator vanishing off the model** is the padded data
operator. -/
theorem extSP_eq_padSP (h : IsDataEmb κ) {g : Pauli (Fin 7)} {w : SP (Fin m)}
    (hw : comapSP κ (padSP X g) = w) {u : SP (Fin 7 ⊕ X)}
    (hu : ∀ q, (∀ a, κ a ≠ q) → u.1 q = 0 ∧ u.2 q = 0) : extSP κ w u = padSP X g := by
  subst hw
  have hout : ∀ q, (∀ a, κ a ≠ q) → (padSP X g).1 q = u.1 q ∧ (padSP X g).2 q = u.2 q := by
    intro q hq
    cases q with
    | inl j =>
      obtain ⟨a, ha⟩ := h.mem_range j
      exact absurd ha (hq a)
    | inr x => exact ⟨(hu _ hq).1.symm, (hu _ hq).2.symm⟩
  refine Prod.ext ?_ ?_
  · exact (eq_extend_of_forall κ (fun _ => rfl) fun q hq => (hout q hq).1).symm
  · exact (eq_extend_of_forall κ (fun _ => rfl) fun q hq => (hout q hq).2).symm

omit [Fintype X] [DecidableEq X] in
/-- An operator extended by zero off the model vanishes off the model. -/
theorem extSP_zero_off (w : SP (Fin m)) :
    ∀ q, (∀ a, κ a ≠ q) → (extSP κ w 0).1 q = 0 ∧ (extSP κ w 0).2 q = 0 := fun _ hq =>
  ⟨Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hq a ha,
    Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hq a ha⟩

end Local

end MemTower

end HilbertMB
