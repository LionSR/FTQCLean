/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.PhaseCircuit

/-!
# The fault-tolerant simulation of Clifford circuits by the Steane code: the ideal statistics

The fault-tolerant simulation `FT(C)` (`STower.sft`) of a Clifford circuit `C` of
`FTQCLean.FT.Tower.Clifford.PhaseCircuit` by the Steane code: the simulation `HTower.ft` of
`FTQCLean.FT.Tower.Clifford.HadamardIdeal` (Steane error correction after every location, the
transversal `CNOT` and Hadamard, the measurement gadgets, the verified ancillas `P0`), with the
transversal phase gate as the gadget of a phase gate: the logical `S` is `(S†)^⊗7`, the logical `S†`
is `S^⊗7` (`STower.ftDg`), since a Hamming codeword of odd parity has weight `3` or `7`, and one of
even parity weight `0` or `4` (`STower.ham_wt`). The decoder `STower.decRecS` adds, at a phase
gate, the tracked `X` frame of its block to the tracked `Z` frame.

## Main statements

* `STower.lift_blockS`: the Heisenberg evolution through the block of a location of `FT(C)` lifts
  that through the location (the phase gates included, `STower.lift_phase`).
* `STower.fhat_sft` (**the ideal statistics of `FT(C)`, decoded**): the Fourier transform of the
  ideal record distribution of `FT(C)` at an admissible character is that of `C` at the decoded
  character `HTower.aOf`.

## Restrictions

* Every location of `C` acts on prepared qubits (`CSSTower.PrepFirstS`); the tower of
  `FTQCLean.FT.Tower.Clifford.PhaseThreshold` ensures it by turning the waits on unprepared qubits
  into preparations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.6, Section 13.1.2 (transversal gates of the Steane code).
-/

open Matrix Finset

namespace STower

open CSSTower HTower

/-! ### `FT(C)` -/

section FTDef

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- **The dagger flags of `FT(C)`**: the transversal gadget of `S` is `(S†)^⊗7`, that of `S†` is
`S^⊗7`. -/
def ftDg (dg : L → Bool) : Site P → Bool
  | Sum.inr ⟨l, Sum.inr (false, _)⟩ => !dg l
  | _ => false

variable (had ph : L → Bool)

/-- **The decoder of `FT(C)` through the block of a location**: that of `HTower.trStepH`, and at a
phase gate the tracked `X` frame of the block is added to its tracked `Z` frame. -/
def trStepS (β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) (t : TrSt Q L × TrSt Q L)
    (x : L × Op Q) : TrSt Q L × TrSt Q L :=
  match x.2 with
  | .wait q =>
    if ph x.1 then
      (trEcs P o x.1 rX t.1 [q],
        trEcs P (!o) x.1 rZ ⟨Function.update t.2.est q (t.2.est q + t.1.est q), t.2.reg⟩ [q])
    else trStepH P had β o rX rZ t x
  | _ => trStepH P had β o rX rZ t x

/-- **The decoder of `FT(C)`** along a list of locations. -/
def trackS (β : L → Bool) (o : Bool) (rX rZ : Site P → Bool) (xs : List (L × Op Q))
    (t : TrSt Q L × TrSt Q L) : TrSt Q L × TrSt Q L :=
  xs.foldl (trStepS P had ph β o rX rZ) t

/-- The decoded record of `C`: the `Z` measurements from the X picture, the `X` measurements from
the Z picture. -/
def decRecS (β : L → Bool) (o : Bool) (r : Site P → Bool) (l : L) : Bool :=
  if β l then (trackS P had ph β o r r P (⟨0, 0⟩, ⟨0, 0⟩)).2.reg l
  else (trackS P had ph β o r r P (⟨0, 0⟩, ⟨0, 0⟩)).1.reg l

theorem trStepS_of_not (β : L → Bool) (o : Bool) (rX rZ : Site P → Bool)
    (t : TrSt Q L × TrSt Q L) (x : L × Op Q) (h : ph x.1 = false ∨ opWait x.2 = false) :
    trStepS P had ph β o rX rZ t x = trStepH P had β o rX rZ t x := by
  obtain ⟨l, op⟩ := x
  cases op with
  | wait q =>
    rcases h with h | h
    · simp [trStepS, h]
    · simp [opWait] at h
  | _ => rfl

end FTDef

variable {Out : Type}

/-- **The fault-tolerant simulation `FT(C)` of a Clifford circuit by the Steane code**
(Gottesman, Definition 10.6): `HTower.ft` with the transversal phase gates and the decoder
`decRecS`. -/
noncomputable def sft (C : Circuit Out) : Circuit Out where
  toHCircuit := { HTower.ft C.toHCircuit with
    readout := fun r => C.readout (decRecS C.prog C.had C.ph C.basis false r) }
  ph := ftHad C.prog C.ph
  dg := ftDg C.prog C.dg

theorem sft_prog (C : Circuit Out) : (sft C).prog = ftProg C.prog := rfl

theorem sft_basis (C : Circuit Out) : (sft C).basis = ftBasis C.prog C.basis false := rfl

theorem sft_readout (C : Circuit Out) (r : (sft C).L → Bool) :
    (sft C).readout r = C.readout (decRecS C.prog C.had C.ph C.basis false r) := rfl

/-- **The size of `FT(C)`**: at most 450 locations per location of `C`. -/
theorem card_sft_le (C : Circuit Out) : Fintype.card (sft C).L ≤ 450 * Fintype.card C.L :=
  CSSTower.card_ft_le false C.toCircuit

/-! ### Locations without phase gates -/

section NoPh

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

theorem hstep_sign (β h c : Bool) (op : Op Q) (f : Fault) (s : Bool) (u v : Q → Bool) :
    hstep β h c op f (s, u, v) = hshift s (hstep β h c op f (false, u, v)) := by
  have e := hbase_shift β h c op (false + fsgn β c op f (false, u, v), u, v) s
  simp only [hstep]
  rw [← e]
  congr 2
  change s + fsgn β c op f (false, u, v) = false + fsgn β c op f (false, u, v) + s
  cases s <;> cases fsgn β c op f (false, u, v) <;> rfl

/-- **On programs without phase gates, the Heisenberg calculus with phases is that with signs**
(`HTower.hback`), with the phase carried along. -/
theorem sback_liftW (β had ph dg a : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    (hp : ∀ y ∈ P, ph y.1 = false) (k : ZMod 4) (W : HW Q) :
    sback β had ph dg a F P (liftW k W) = liftW k (hback β had a F P W) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [sback_cons, hback_cons, ih fun y hy => hp y (List.mem_cons_of_mem _ hy)]
    rcases hback β had a F P W with _ | ⟨s, u, v⟩
    · rfl
    · rw [liftW_some, Option.bind_some, Option.bind_some,
        sstep_of_not _ _ _ _ _ _ _ _ (Or.inl (hp x List.mem_cons_self))]
      simp only
      rw [hstep_sign _ _ _ _ _ s u v, liftW_hshift, liftW_add]

omit [Fintype Q] [DecidableEq Q] in
theorem some_eq_liftW (x : PV Q) : (some x : PW Q) = liftW x.1 (some (false, x.2.1, x.2.2)) := by
  obtain ⟨k, u, v⟩ := x
  simp [liftW_some, sgn4]

/-- A program without phase gates acting as the identity in the signed calculus acts as the
identity with phases. -/
theorem sback_id (β had ph dg a : L → Bool) (P : List (L × Op Q))
    (hp : ∀ y ∈ P, ph y.1 = false) (hid : ∀ W, hback β had a 0 P W = W) (W : PW Q) :
    sback β had ph dg a 0 P W = W := by
  rcases W with _ | x
  · exact sback_none _ _ _ _ _ _ _
  · rw [some_eq_liftW, sback_liftW _ _ _ _ _ _ _ hp, hid]

end NoPh

/-! ### The transversal phase gate -/

section TPhase

variable {B L' : Type} [Fintype B] [DecidableEq B]

theorem sback_tph_aux (x : B) (lab : Fin 7 → L') (β had ph dg χ : L' → Bool) (d : Bool)
    (hp : ∀ i, ph (lab i) = true) (hd : ∀ i, dg (lab i) = d) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (k : ZMod 4) (u v : B × Fin 7 → Bool),
      sback β had ph dg χ 0 (is.map fun i => (lab i, .wait (x, i))) (some (k, u, v)) =
        some ((if d then k + (is.map fun i => bph (u (x, i))).sum
          else k - (is.map fun i => bph (u (x, i))).sum), u,
          fun p => if p.1 = x ∧ p.2 ∈ is then v p + u p else v p)
  | [], _, k, u, v => by cases d <;> simp [sback_nil]
  | i :: is, hnd, k, u, v => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, sback_cons, sback_tph_aux x lab β had ph dg χ d hp hd is hnd.2 k u v,
      Option.bind_some]
    simp only [hp i, hd i, sstep, ↓reduceIte, Pi.zero_apply, fsgn_zero, sact, true_and, hnd.1]
    congr 1
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · cases d <;> simp [sgn4, List.sum_cons] <;> ring
    · funext p
      obtain ⟨p1, p2⟩ := p
      simp only [Function.update_apply, Prod.mk.injEq, List.mem_cons]
      by_cases h1 : p1 = x <;> by_cases h2 : p2 = i <;> simp_all

/-- **The transversal phase gate on the block `x`**: the phase changes by the weight of the `X`
word of the block (with the sign of the dagger flag), the `X` word of the block is added to its
`Z` word. -/
theorem sback_tph (x : B) (lab : Fin 7 → L') (β had ph dg χ : L' → Bool) (d : Bool)
    (hp : ∀ i, ph (lab i) = true) (hd : ∀ i, dg (lab i) = d) (k : ZMod 4)
    (u v : B × Fin 7 → Bool) :
    sback β had ph dg χ 0 ((List.finRange 7).map fun i => (lab i, .wait (x, i))) (some (k, u, v)) =
      some ((if d then k + ((List.finRange 7).map fun i => bph (u (x, i))).sum
        else k - ((List.finRange 7).map fun i => bph (u (x, i))).sum), u,
        setW v x (fun i => v (x, i) + u (x, i))) := by
  rw [sback_tph_aux x lab β had ph dg χ d hp hd _ (List.nodup_finRange 7)]
  congr 3
  funext p
  obtain ⟨p1, p2⟩ := p
  by_cases h : p1 = x
  · subst h
    simp
  · simp [setW, h]

/-- **The weight of a Hamming codeword modulo `4`** is `0` for even parity and `3` for odd
parity. -/
theorem ham_wt : ∀ y : W7, syn y = 0 →
    ((List.finRange 7).map fun i => bph (y i)).sum = -bph (par y) := by
  decide +kernel

end TPhase

/-! ### Lifts -/

section Lift

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
  {P : List (L × Op Q)}

/-- The `X` word of the block `b` of an operator with phase. -/
def pU {B : Type} (w : PV (B × Fin 7)) (b : B) : W7 := fun i => w.2.1 (b, i)

/-- The `Z` word of the block `b` of an operator with phase. -/
def pV {B : Type} (w : PV (B × Fin 7)) (b : B) : W7 := fun i => w.2.2 (b, i)

/-- **An operator with phase of `FT(C)` lifting one of `C`**: the same phase, and the lift of
`HTower.LiftS` of the Pauli parts. -/
def Lift4 (w : PV Q) (x : PV (FQ P)) : Prop :=
  x.1 = w.1 ∧ LiftS (P := P) (false, w.2.1, w.2.2) (false, x.2.1, x.2.2)

/-- A lift of an operator or of zero. -/
def LiftO : PW Q → PW (FQ P) → Prop
  | none, none => True
  | some w, some x => Lift4 w x
  | _, _ => False

omit [Fintype Q] [Fintype L] in
theorem liftS_strip {w : HV Q} {x : HV (FQ P)} (h : LiftS w x) :
    LiftS (P := P) (false, w.2.1, w.2.2) (false, x.2.1, x.2.2) :=
  ⟨rfl, h.2⟩

omit [Fintype Q] [Fintype L] in
theorem liftO_liftW (k : ZMod 4) {W : HW Q} {X : HW (FQ P)} (h : HTower.Lift W X) :
    LiftO (liftW k W) (liftW k X) := by
  rcases W with _ | ⟨s, u, v⟩ <;> rcases X with _ | ⟨s', u', v'⟩
  · trivial
  · exact h.elim
  · exact h.elim
  · have h' : LiftS (s, u, v) (s', u', v') := h
    change Lift4 (k + sgn4 s, u, v) (k + sgn4 s', u', v')
    have h1 : s' = s := h'.1
    exact ⟨by rw [h1], liftS_strip (P := P) (w := (s, u, v)) (x := (s', u', v')) h'⟩

omit [Fintype Q] [Fintype L] in
theorem ftHad_block_ph (hP : (P.map Prod.fst).Nodup) (ph : L → Bool) {l : L} {op : Op Q}
    (hx : (l, op) ∈ P) (hS : ph l = false ∨ opWait op = false) :
    ∀ y ∈ blockProg P (l, op), ftHad P ph y.1 = false := by
  have h : isHAt P ph l = false := by
    rw [isHAt_of_mem hP ph hx]
    rcases hS with h | h <;> simp [h]
  intro y hy
  have hm := List.mem_map_of_mem (f := Prod.fst) hy
  rw [blockProg_fst, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨g, -, hg⟩ := List.mem_map.mp hm
    rw [← hg]
    rcases g with p | ⟨_ | _, i⟩
    · rfl
    · exact h
    · rfl
  · obtain ⟨k, a, -, -, he⟩ := mem_ecsOf hm
    rw [he]
    rfl

/-- **A block of a location which is not a phase gate lifts its location** (from
`HTower.lift_block`). -/
theorem lift_block4 (hP : (P.map Prod.fst).Nodup) (β had ph dg : L → Bool) (c : Site P → Bool)
    (hc : Adm P c) {l : L} {op : Op Q} (hx : (l, op) ∈ P) (hS : ph l = false ∨ opWait op = false)
    (w : PV Q) (x : PV (FQ P)) (hl : Lift4 w x) :
    LiftO (sstep (β l) (had l) (ph l) (dg l) (aOf P c l) op 0 w)
      (sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0 (blockProg P (l, op))
        (some x)) ∧
    ∀ y, sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
        (blockProg P (l, op)) (some x) = some y →
      ((∀ q, op = .prep q → pU y (Sum.inl q) = 0 ∧ pV y (Sum.inl q) = 0) ∧
      ∀ q', q' ∉ op.supp → pU y (Sum.inl q') = pU x (Sum.inl q') ∧
        pV y (Sum.inl q') = pV x (Sum.inl q')) := by
  have hnp := ftHad_block_ph hP ph hx hS
  obtain ⟨B1, B2⟩ := lift_block hP β had c hc hx (false, w.2.1, w.2.2) (false, x.2.1, x.2.2) hl.2
  have e1 : sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
      (blockProg P (l, op)) (some x) = liftW x.1 (hback (ftBasis P β false) (ftHad P had) c 0
        (blockProg P (l, op)) (some (false, x.2.1, x.2.2))) := by
    rw [some_eq_liftW x, sback_liftW _ _ _ _ _ _ _ hnp]
  have e2 : sstep (β l) (had l) (ph l) (dg l) (aOf P c l) op 0 w =
      liftW w.1 (hbase (β l) (had l) (aOf P c l) op (false, w.2.1, w.2.2)) := by
    rw [sstep_of_not _ _ _ _ _ _ _ _ hS, hstep_zero]
  rw [e1, e2, hl.1]
  refine ⟨liftO_liftW w.1 B1, fun y hy => ?_⟩
  cases hV : hback (ftBasis P β false) (ftHad P had) c 0 (blockProg P (l, op))
    (some (false, x.2.1, x.2.2)) with
  | none => rw [hV] at hy; cases hy
  | some y' =>
    rw [hV] at hy
    obtain ⟨s', u', v'⟩ := y'
    simp only [liftW_some, Option.some.injEq] at hy
    subst hy
    obtain ⟨C1, C2⟩ := B2 _ hV
    exact ⟨fun q hq => C1 q hq, fun q' hq' => C2 q' hq'⟩

/-- **The transversal phase gadget lifts the phase gate**: `(S†)^⊗7` acts on Hamming codewords as
the logical `S` (and `S^⊗7` as `S†`), by `ham_wt`. -/
theorem lift_phase (β had ph dg : L → Bool) (c : Site P → Bool) (l : L) (q : Q)
    (hS : isHAt P ph l = true) (w : PV Q) (x : PV (FQ P)) (hx : Lift4 w x) :
    ∃ y, sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
        (gadProg P l (.wait q)) (some x) = some y ∧ Lift4 (sact (dg l) q w) y ∧
      ∀ q', q' ≠ q → pU y (Sum.inl q') = pU x (Sum.inl q') ∧
        pV y (Sum.inl q') = pV x (Sum.inl q') := by
  obtain ⟨k, u, v⟩ := x
  obtain ⟨hs, hd, ha⟩ := hx.2
  simp only [getU_mk, getV_mk] at hd ha
  obtain ⟨d1, d2, d3, d4⟩ := hd q
  have hidle : ∀ (Pw : List (Site P × Op (FQ P))), (∀ y ∈ Pw, ∃ u, y.2 = .wait u) →
      (∀ y ∈ Pw, ftHad P had y.1 = false) → (∀ y ∈ Pw, ftHad P ph y.1 = false) → ∀ W,
      sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0 Pw W = W :=
    fun Pw h1 h2 h3 W => sback_id _ _ _ _ _ _ h3 (hback_waits _ _ _ _ h1 h2) W
  rw [gadProg_wait, sback_append, sback_append,
    hidle (idleW l true) (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; exact ⟨_, rfl⟩)
      (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; rfl)
      (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; rfl),
    sback_tph (Sum.inl q) (fun i => gs P l (Sum.inr (false, i))) _ _ _ _ _ (!dg l)
      (fun i => hS) (fun i => rfl),
    hidle _ (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; exact ⟨_, rfl⟩)
      (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; rfl)
      (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; rfl)]
  refine ⟨_, rfl, ⟨?_, rfl, fun q'' => ?_, fun b i => ?_⟩, fun q' hq' => ?_⟩
  · have hw := ham_wt _ d1
    rw [d2] at hw
    simp only [sact]
    rw [hw]
    cases hdl : dg l
    · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
      rw [show k = w.1 from hx.1]
      ring
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [show k = w.1 from hx.1]
      ring
  · by_cases hq : q'' = q
    · subst hq
      simp only [getU_mk, getV_mk, setW_same, sact, Function.update_self]
      refine ⟨d1, d2, ?_, ?_⟩
      · change syn ((fun i => v (Sum.inl q'', i)) + fun i => u (Sum.inl q'', i)) = 0
        rw [syn_add, d3, d1, add_zero]
      · change par ((fun i => v (Sum.inl q'', i)) + fun i => u (Sum.inl q'', i)) = _
        rw [par_add, d4, d2]
    · simp only [getU_mk, getV_mk, setW_other _ (inl_ne_inl hq), sact,
        Function.update_of_ne hq]
      exact hd q''
  · simp only [setW_other _ (inr_ne_inl b _)]
    exact ha b i
  · exact ⟨funext fun i => rfl, funext fun i => by simp [pV, setW, hq']⟩

/-- **A block of `FT(C)` lifts its location**, phase gates included. -/
theorem lift_blockS (hP : (P.map Prod.fst).Nodup) (β had ph dg : L → Bool) (c : Site P → Bool)
    (hc : Adm P c) {l : L} {op : Op Q} (hx : (l, op) ∈ P) (w : PV Q) (x : PV (FQ P))
    (hl : Lift4 w x) :
    LiftO (sstep (β l) (had l) (ph l) (dg l) (aOf P c l) op 0 w)
      (sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0 (blockProg P (l, op))
        (some x)) ∧
    ∀ y, sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
        (blockProg P (l, op)) (some x) = some y →
      ((∀ q, op = .prep q → pU y (Sum.inl q) = 0 ∧ pV y (Sum.inl q) = 0) ∧
      ∀ q', q' ∉ op.supp → pU y (Sum.inl q') = pU x (Sum.inl q') ∧
        pV y (Sum.inl q') = pV x (Sum.inl q')) := by
  by_cases hS : ph l = true ∧ opWait op = true
  · obtain ⟨hp, hwt⟩ := hS
    obtain ⟨q, rfl⟩ : ∃ q, op = .wait q := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hwt
    have hH : isHAt P ph l = true := by rw [isHAt_of_mem hP ph hx, hp]; rfl
    -- the EC gadgets of the outgoing link
    have hnpE : ∀ y ∈ ecsOf P l [q], ftHad P ph y.1 = false := by
      intro y hy
      obtain ⟨k, a, -, -, he⟩ := mem_ecsOf (List.mem_map_of_mem (f := Prod.fst) hy)
      rw [he]
      rfl
    obtain ⟨x₁, e₁, l₁, d₁⟩ := lift_ecs β had c hc.2 l (false, w.2.1, w.2.2) [q]
      (false, x.2.1, x.2.2) hl.2
    have hE : sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
        (ecsOf P l [q]) (some x) = some (x.1 + sgn4 x₁.1, x₁.2.1, x₁.2.2) := by
      rw [some_eq_liftW x, sback_liftW _ _ _ _ _ _ _ hnpE, e₁]
      rfl
    have hl₁ : Lift4 w (x.1 + sgn4 x₁.1, x₁.2.1, x₁.2.2) := by
      refine ⟨?_, liftS_strip l₁⟩
      change x.1 + sgn4 x₁.1 = w.1
      rw [l₁.1, hl.1]
      simp [sgn4]
    obtain ⟨y, ey, ly, dy⟩ := lift_phase β had ph dg c l q hH w _ hl₁
    have hstepC : sstep (β l) (had l) (ph l) (dg l) (aOf P c l) (.wait q) 0 w =
        some (sact (dg l) q w) := by
      simp only [hp, sstep, ↓reduceIte, fsgn_zero, sgn4, Bool.false_eq_true, add_zero]
    have hb : blockProg P (l, .wait q) = gadProg P l (.wait q) ++ ecsOf P l [q] := rfl
    rw [hb, sback_append, hE, ey, hstepC]
    refine ⟨ly, fun y' hy' => ⟨fun q₀ hq₀ => (by cases hq₀), fun q' hq' => ?_⟩⟩
    cases hy'
    have hne : q' ≠ q := by simpa [Op.supp] using hq'
    obtain ⟨a1, a2⟩ := dy q' hne
    obtain ⟨b1, b2⟩ := d₁ q' (by simpa using hne)
    exact ⟨a1.trans b1, a2.trans b2⟩
  · have hn : ph l = false ∨ opWait op = false := by
      by_contra hc'
      simp only [not_or, Bool.not_eq_false] at hc'
      exact hS hc'
    exact lift_block4 hP β had ph dg c hc hx hn w x hl

omit [Fintype Q] [Fintype L] in
theorem lift4_one : Lift4 (P := P) ((0, 0, 0) : PV Q) (0, 0, 0) :=
  ⟨rfl, liftS_one⟩

/-- The operator vanishes on the qubits outside `S`. -/
def ZeroP (S : Set Q) (W : PW Q) : Prop :=
  ∀ w, W = some w → ∀ q ∉ S, w.2.1 q = false ∧ w.2.2 q = false

/-- **The ideal simulation along a suffix of `C`, for a Pauli operator of the output**: if `x₀`
lifts `w₀` and both vanish on the qubits on which no location has acted, then the Heisenberg
evolution of `x₀` through the blocks of `FT(C)` of the locations of `rest` lifts that of `w₀`
through `rest`, and both vanish on the qubits not prepared before `rest`. -/
theorem lift_suffixO (hP : (P.map Prod.fst).Nodup) (β had ph dg : L → Bool) (c : Site P → Bool)
    (hc : Adm P c) {w₀ : PV Q} {x₀ : PV (FQ P)} (h₀ : Lift4 w₀ x₀) :
    ∀ (rest pre : List (L × Op Q)) (S : Set Q), pre ++ rest = P → PrepFirstS S rest →
      (∀ q, q ∉ S → (∀ y ∈ rest, q ∉ y.2.supp) → (w₀.2.1 q = false ∧ w₀.2.2 q = false) ∧
        pU x₀ (Sum.inl q) = 0 ∧ pV x₀ (Sum.inl q) = 0) →
      LiftO (sback β had ph dg (aOf P c) 0 rest (some w₀))
        (sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
          (rest.flatMap (blockProg P)) (some x₀)) ∧
      ZeroP S (sback β had ph dg (aOf P c) 0 rest (some w₀)) ∧
      ∀ y, sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
          (rest.flatMap (blockProg P)) (some x₀) = some y → ∀ q, q ∉ S →
        pU y (Sum.inl q) = 0 ∧ pV y (Sum.inl q) = 0
  | [], _, _, _, _, hz => ⟨h₀, fun w hw q hq => by cases hw; exact (hz q hq (by simp)).1,
      fun y hy q hq => by cases hy; exact (hz q hq (by simp)).2⟩
  | (l, op) :: rest, pre, S, hpre, hS, hz => by
    have hmem : (l, op) ∈ P := by rw [← hpre]; simp
    have hpre' : (pre ++ [(l, op)]) ++ rest = P := by simpa using hpre
    obtain ⟨S', hS', hsupp, hnew, hSS, hsS⟩ := PrepFirstS.exists_tail_subset hS
    obtain ⟨L1, Z1, D1⟩ := lift_suffixO hP β had ph dg c hc h₀ rest (pre ++ [(l, op)]) S' hpre' hS'
      fun q hq hr => hz q (fun h => hq (hSS h)) fun y hy => by
        rcases List.mem_cons.1 hy with rfl | hy
        · exact fun h => hq (hsS q h)
        · exact hr y hy
    rw [sback_cons, List.flatMap_cons, sback_append]
    cases hW : sback β had ph dg (aOf P c) 0 rest (some w₀) with
    | none =>
      rw [hW] at L1
      cases hV : sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
        (rest.flatMap (blockProg P)) (some x₀) with
      | none =>
        rw [sback_none]
        refine ⟨trivial, fun w hw => ?_, fun y hy => ?_⟩
        · simp at hw
        · simp at hy
      | some x => rw [hV] at L1; exact L1.elim
    | some w =>
      rw [hW] at L1 Z1
      cases hV : sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
        (rest.flatMap (blockProg P)) (some x₀) with
      | none => rw [hV] at L1; exact L1.elim
      | some x =>
        rw [hV] at L1 D1
        obtain ⟨B1, B2⟩ := lift_blockS hP β had ph dg c hc hmem w x L1
        refine ⟨B1, fun w' hw' q hq => ?_, fun y hy q hq => ?_⟩
        · rw [Option.bind_some] at hw'
          by_cases hqs : q ∈ op.supp
          · rcases hsupp q hqs with h | h
            · exact absurd h hq
            · subst h; exact sstep_prep_clear hw'
          · obtain ⟨e1, e2⟩ := sstep_local hw' hqs
            have hqS' : q ∉ S' := fun h => hqs (by rw [hnew q h hq]; simp [Op.supp])
            obtain ⟨z1, z2⟩ := Z1 w rfl q hqS'
            exact ⟨e1.trans z1, e2.trans z2⟩
        · obtain ⟨B3, B4⟩ := B2 y hy
          by_cases hqs : q ∈ op.supp
          · rcases hsupp q hqs with h | h
            · exact absurd h hq
            · exact B3 q h
          · obtain ⟨e1, e2⟩ := B4 q hqs
            have hqS' : q ∉ S' := fun h => hqs (by rw [hnew q h hq]; simp [Op.supp])
            obtain ⟨z1, z2⟩ := D1 x rfl q hqS'
            exact ⟨e1.trans z1, e2.trans z2⟩

/-- **The ideal simulation along a suffix of `C`**: `lift_suffixO` for the identity. -/
theorem lift_suffixS (hP : (P.map Prod.fst).Nodup) (β had ph dg : L → Bool) (c : Site P → Bool)
    (hc : Adm P c) (rest pre : List (L × Op Q)) (S : Set Q) (hpre : pre ++ rest = P)
    (hS : PrepFirstS S rest) :
    LiftO (sback β had ph dg (aOf P c) 0 rest (some (0, 0, 0)))
        (sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
          (rest.flatMap (blockProg P)) (some (0, 0, 0))) ∧
      ZeroP S (sback β had ph dg (aOf P c) 0 rest (some (0, 0, 0))) ∧
      ∀ y, sback (ftBasis P β false) (ftHad P had) (ftHad P ph) (ftDg P dg) c 0
          (rest.flatMap (blockProg P)) (some (0, 0, 0)) = some y → ∀ q, q ∉ S →
        pU y (Sum.inl q) = 0 ∧ pV y (Sum.inl q) = 0 :=
  lift_suffixO hP β had ph dg c hc lift4_one rest pre S hpre hS
    fun _ _ _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩

end Lift

/-! ### The ideal statistics of `FT(C)` -/

section Ideal

/-- The vacuum value of an operator with phase. -/
theorem pmatO_zz {Q : Type} [Fintype Q] [DecidableEq Q] (W : PW Q) :
    pmatO W 0 0 = match W with
      | none => 0
      | some w => if w.2.1 = 0 then Pauli.phaseChar w.1 else 0 := by
  rcases W with _ | ⟨k, u, v⟩
  · simp [pmatO]
  · simp only [pmatO, pmat4, Matrix.smul_apply, pmat_apply, smul_eq_mul, zero_add,
      dotProduct_zero, F2.sign_zero]
    by_cases hu : u = 0
    · subst hu; simp
    · have h0 : ¬ (0 : Q → F2) = toF u := fun h => hu (toF_injective (by rw [← h, toF_zero]))
      simp [h0, hu]

variable {Out : Type}

/-- **The ideal simulation in the Heisenberg picture, with a Pauli operator of the output**: if the
operator `x₀` of `FT(C)` lifts `w₀`, and both vanish on the qubits on which no location of `C`
acts, then for every admissible character `c` of the records of `FT(C)`, the vacuum value of the
Heisenberg evolution of `x₀` through `FT(C)` is that of `w₀` through `C` with the decoded character
`aOf c`, when every location of `C` acts on prepared qubits. -/
theorem sback_sft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) (c : (sft C).L → Bool)
    (hc : Adm C.prog c) {w₀ : PV C.Q} {x₀ : PV (sft C).Q} (h₀ : Lift4 (P := C.prog) w₀ x₀)
    (hz : ∀ q, (∀ y ∈ C.prog, q ∉ y.2.supp) → (w₀.2.1 q = false ∧ w₀.2.2 q = false) ∧
      pU x₀ (Sum.inl q) = 0 ∧ pV x₀ (Sum.inl q) = 0) :
    pmatO (sback (sft C).basis (sft C).had (sft C).ph (sft C).dg c 0 (sft C).prog (some x₀)) 0 0 =
      pmatO (sback C.basis C.had C.ph C.dg (aOf C.prog c) 0 C.prog (some w₀)) 0 0 := by
  obtain ⟨L1, Z1, D1⟩ := lift_suffixO C.nodup C.basis C.had C.ph C.dg c hc h₀ C.prog [] ∅ rfl hC
    fun q _ => hz q
  change pmatO (sback (ftBasis C.prog C.basis false) (ftHad C.prog C.had) (ftHad C.prog C.ph)
    (ftDg C.prog C.dg) c 0 (C.prog.flatMap (blockProg C.prog)) (some x₀)) 0 0 = _
  rw [pmatO_zz, pmatO_zz]
  cases hW : sback C.basis C.had C.ph C.dg (aOf C.prog c) 0 C.prog (some w₀) with
  | none =>
    rw [hW] at L1
    cases hV : sback (ftBasis C.prog C.basis false) (ftHad C.prog C.had) (ftHad C.prog C.ph)
      (ftDg C.prog C.dg) c 0 (C.prog.flatMap (blockProg C.prog)) (some x₀) with
    | none => rfl
    | some x => rw [hV] at L1; exact L1.elim
  | some w =>
    rw [hW] at L1 Z1
    cases hV : sback (ftBasis C.prog C.basis false) (ftHad C.prog C.had) (ftHad C.prog C.ph)
      (ftDg C.prog C.dg) c 0 (C.prog.flatMap (blockProg C.prog)) (some x₀) with
    | none => rw [hV] at L1; exact L1.elim
    | some x =>
      rw [hV] at L1 D1
      obtain ⟨hs, -, -, ha⟩ := L1
      have hw : w.2.1 = 0 := funext fun q => (Z1 w rfl q (Set.notMem_empty q)).1
      have hx : x.2.1 = 0 := by
        funext p
        obtain ⟨b, i⟩ := p
        rcases b with q | b
        · exact congrFun (D1 x rfl q (Set.notMem_empty q)).1 i
        · exact (ha b i).1
      simp only [hw, hx, ↓reduceIte, hs]

/-- **The ideal simulation in the Heisenberg picture**: for every admissible character `c` of the
records of `FT(C)`, the vacuum value of the Heisenberg evolution of the identity through `FT(C)`
is that through `C` with the decoded character `aOf c`, when every location of `C` acts on
prepared qubits. -/
theorem heis_sft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) (c : (sft C).L → Bool)
    (hc : Adm C.prog c) :
    pmatO ((sft C).heis 0 c) 0 0 = pmatO (C.heis 0 (aOf C.prog c)) 0 0 :=
  sback_sft C hC c hc lift4_one fun _ _ => ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- **The ideal statistics of `FT(C)`, decoded**: the Fourier transform of the ideal record
distribution of `FT(C)` at an admissible character is that of `C` at the decoded character. -/
theorem fhat_sft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) (c : (sft C).L → Bool)
    (hc : Adm C.prog c) :
    fhat ((sft C).recDist 0) c = fhat (C.recDist 0) (aOf C.prog c) := by
  apply Complex.ofReal_injective
  rw [(sft C).fourier_recDist, C.fourier_recDist]
  exact heis_sft C hC c hc

end Ideal

end STower
