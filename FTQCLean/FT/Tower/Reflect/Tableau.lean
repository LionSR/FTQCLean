/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Reflect.Num
import FTQCLean.FT.Tower.Tableau.Sound

/-!
# Reflection of the tableau run: signed Pauli operators as bit masks

This is the tableau part of the reflection layer: the tableau run of the flat circuit of a
fragment (`Tableau.run`, over signed Pauli operators `Tableau.SPauli`) is mirrored by a
computable run on bit masks (`Reflect.runM`), and the two are proved equal once, for every
fragment written as an instruction list (`Reflect.Num.frag`) and every numbering of its qubits
and of the reference qubits of the Choi picture (`Reflect.decP_runM`). A finite check about the
tableau run of a fragment is then a `decide` on a closed term about bit masks.

A signed Pauli operator `i^k X^x Z^z` with sign positions `r` is stored as the masks of `x` and
`z` at the numbers of the qubits, the phase `k` as a natural number, and `r` itself
(`Reflect.MP`, decoded by `Reflect.decP`). On masks the Hadamard gate exchanges two bits, the
phase gate adds the `x` bit to the `z` bit, the controlled-NOT adds bits across two qubits
(Gottesman, Table 6.1, with the phases of Gottesman, eqs. (6.6), (6.9), (6.12)), and a product
adds the masks and the phases, with the parity of `z ⬝ x'` computed along the list `pos` of the
numbers of all qubits (`Reflect.dotM`).

Runs are cut into chunks by `Tableau.run_append` (`Reflect.runM_append`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 6.4 (the
binary symplectic representation and the Gottesman–Knill simulation); S. Aaronson and
D. Gottesman, *Improved simulation of stabilizer circuits*, quant-ph/0406196 (the tableau
algorithm).

## Main definitions

* `FTQCLean.Tower.Reflect.MP`, `FTQCLean.Tower.Reflect.decP`: masked signed Pauli operators.
* `FTQCLean.Tower.Reflect.stepM`, `FTQCLean.Tower.Reflect.runM`: the mirrored run.

## Main statements

* `FTQCLean.Tower.Reflect.decP_runM`, `FTQCLean.Tower.Reflect.mem_run_of_mem_runM`: the
  mirrored run decodes to the tableau run of the flat circuit of the fragment.
* `FTQCLean.Tower.Reflect.dotM_eq`: dot products of decoded masks, for the echelon checks.
-/

open Finset Matrix FTQCLean.Semantics

set_option linter.unusedSectionVars false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace FTQCLean.Tower.Reflect

open Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### Masked signed Pauli operators -/

/-- A signed Pauli operator `i^ph X^x Z^z` stored as bit masks, with its sign positions `r`. -/
structure MP where
  /-- The mask of the `X` part. -/
  x : ℕ
  /-- The mask of the `Z` part. -/
  z : ℕ
  /-- The phase, as a power of `i`. -/
  ph : ℕ
  /-- The sign positions. -/
  r : List ℕ
  deriving DecidableEq

/-- The parity of `a ⬝ b` along the numbers `pos`. -/
def dotM (pos : List ℕ) (a b : ℕ) : Bool :=
  pos.foldr (fun i acc => (a.testBit i && b.testBit i) ^^ acc) false

/-- The product of two masked operators. -/
def mulM (pos : List ℕ) (e g : MP) : MP :=
  ⟨e.x ^^^ g.x, e.z ^^^ g.z, e.ph + g.ph + (if dotM pos e.z g.x then 2 else 0), e.r ++ g.r⟩

/-- The Hadamard gate on the qubit numbered `n`. -/
def hM (n : ℕ) (m : MP) : MP :=
  ⟨setBit m.x n (m.z.testBit n), setBit m.z n (m.x.testBit n),
    m.ph + (if m.x.testBit n && m.z.testBit n then 2 else 0), m.r⟩

/-- The phase gate on the qubit numbered `n`. -/
def sM (n : ℕ) (m : MP) : MP :=
  ⟨m.x, setBit m.z n (m.z.testBit n ^^ m.x.testBit n), m.ph + (if m.x.testBit n then 1 else 0),
    m.r⟩

/-- The controlled-NOT with control numbered `c` and target numbered `t`. -/
def cM (c t : ℕ) (m : MP) : MP :=
  ⟨setBit m.x t (m.x.testBit t ^^ m.x.testBit c), setBit m.z c (m.z.testBit c ^^ m.z.testBit t),
    m.ph, m.r⟩

/-- The measurement step: `a` reads whether an element anticommutes with the measured operator
`M`. -/
def measStepM (pos : List ℕ) (a : MP → Bool) (M : MP) (S : List MP) : List MP :=
  match S.find? a with
  | none => S ++ [M]
  | some g => S.filter (fun e => !a e) ++ (S.filter a).map (fun e => mulM pos e g) ++ [M]

/-- One mirrored step of a raw instruction at the position `n`. -/
def stepM (pos : List ℕ) (o : RawOp) (n : ℕ) (S : List MP) : List MP :=
  match o.kind with
  | .prepPlus | .H => S.map (hM o.q0)
  | .S => S.map (sM o.q0)
  | .cnot => S.map (cM o.q0 o.q1)
  | .measZ => measStepM pos (fun e => e.x.testBit o.q0) ⟨0, 2 ^ o.q0, 0, [n]⟩ S
  | .measX => measStepM pos (fun e => e.z.testBit o.q0) ⟨2 ^ o.q0, 0, 0, [n]⟩ S
  | _ => S

/-- The mirrored run of a list of raw instructions, from the position `k`. -/
def runM (pos : List ℕ) : List RawOp → ℕ → List MP → List MP
  | [], _, S => S
  | o :: L, k, S => runM pos L (k + 1) (stepM pos o k S)

theorem runM_append (pos : List ℕ) (L L' : List RawOp) (k : ℕ) (S : List MP) :
    runM pos (L ++ L') k S = runM pos L' (k + L.length) (runM pos L k S) := by
  induction L generalizing k S with
  | nil => rfl
  | cons o L ih =>
    simp only [List.cons_append, runM, ih, List.length_cons]
    congr 1
    omega

/-! ### Decoding -/

variable {Q' : Type} [Fintype Q'] [DecidableEq Q'] (N : Num Q')

/-- The signed Pauli operator of a masked operator. -/
def decP (m : MP) : SPauli Q' :=
  ⟨⟨fun q => F2.ofBool (m.x.testBit (N.ι q)), fun q => F2.ofBool (m.z.testBit (N.ι q)),
    (m.ph : ZMod 4)⟩, m.r⟩

/-- A list `pos` *enumerates* the numbering: it lists the number of every qubit exactly once
and nothing else. -/
structure Enum (pos : List ℕ) : Prop where
  nodup : pos.Nodup
  mem : ∀ q, N.ι q ∈ pos
  cover : ∀ i ∈ pos, N.ι (N.dq i) = i

theorem testBit_setBit_ι (n : ℕ) (b : Bool) (q j : Q') :
    (setBit n (N.ι j) b).testBit (N.ι q) = if q = j then b else n.testBit (N.ι q) := by
  rw [testBit_setBit]
  exact if_congr ⟨fun h => N.ι_injective h, fun h => h ▸ rfl⟩ rfl rfl

theorem b2f_and (a b : Bool) : F2.ofBool (a && b) = F2.ofBool a * F2.ofBool b := by
  cases a <;> cases b <;> decide

theorem toPhase_b2f (a : Bool) : F2.toPhase (F2.ofBool a) = ((if a then 2 else 0 : ℕ) : ZMod 4) :=
  by
  cases a <;> decide

theorem dotM_eq {pos : List ℕ} (hpos : Enum N pos) (a b : ℕ) :
    F2.ofBool (dotM pos a b) =
      (fun q => F2.ofBool (a.testBit (N.ι q))) ⬝ᵥ (fun q => F2.ofBool (b.testBit (N.ι q))) := by
  have h1 : ∀ l : List ℕ,
      F2.ofBool (dotM l a b) = (l.map fun i => F2.ofBool (a.testBit i && b.testBit i)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp [dotM, List.foldr_cons, ih] at ih ⊢
  rw [h1]
  have hs : (pos.map fun i => F2.ofBool (a.testBit i && b.testBit i)).sum =
      ∑ i ∈ pos.toFinset, F2.ofBool (a.testBit i && b.testBit i) := by
    rw [List.sum_toFinset _ hpos.nodup]
  rw [hs, dotProduct]
  have himg : pos.toFinset = Finset.univ.image N.ι := by
    ext i
    simp only [List.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨N.dq i, hpos.cover i h⟩, fun ⟨q, hq⟩ => hq ▸ hpos.mem q⟩
  rw [himg, Finset.sum_image fun x _ y _ h => N.ι_injective h]
  simp [b2f_and]

theorem b2f_ne_zero_iff (a : Bool) : F2.ofBool a ≠ 0 ↔ a = true := by
  cases a <;> decide

/-- The product of masked operators decodes to the product. -/
theorem decP_mulM {pos : List ℕ} (hpos : Enum N pos) (e g : MP) :
    decP N (mulM pos e g) = (decP N e).mul (decP N g) := by
  simp only [decP, mulM, SPauli.mul, SPauli.mk.injEq, and_true]
  ext q
  · simp [Nat.testBit_xor]
  · simp [Nat.testBit_xor]
  · simp only [GenPauli.mul_phase, Nat.cast_add]
    rw [← dotM_eq N hpos, toPhase_b2f]

/-- The Hadamard gate on masks decodes to the Hadamard gate. -/
theorem decP_hM (j : Q') (m : MP) :
    decP N (hM (N.ι j) m) = ⟨Pauli.hadamardFun j (decP N m).p, m.r⟩ := by
  simp only [decP, hM, Pauli.hadamardFun, SPauli.mk.injEq, and_true]
  ext q
  · simp only [testBit_setBit_ι, Function.update_apply]
    split_ifs <;> simp
  · simp only [testBit_setBit_ι, Function.update_apply]
    split_ifs <;> simp
  · simp only [Nat.cast_add]
    rw [← b2f_and, toPhase_b2f]

/-- The phase gate on masks decodes to the phase gate. -/
theorem decP_sM (j : Q') (m : MP) :
    decP N (sM (N.ι j) m) = ⟨Pauli.phaseFun j (decP N m).p, m.r⟩ := by
  simp only [decP, sM, Pauli.phaseFun, SPauli.mk.injEq, and_true]
  ext q
  · rfl
  · simp only [testBit_setBit_ι, Function.update_apply]
    split_ifs <;> simp
  · simp only [Nat.cast_add]
    cases m.x.testBit (N.ι j) <;> rfl

/-- The controlled-NOT on masks decodes to the controlled-NOT. -/
theorem decP_cM (c t : Q') (m : MP) :
    decP N (cM (N.ι c) (N.ι t) m) = ⟨Pauli.cnotFun c t (decP N m).p, m.r⟩ := by
  simp only [decP, cM, Pauli.cnotFun, SPauli.mk.injEq, and_true]
  ext q
  · simp only [testBit_setBit_ι, Function.update_apply]
    split_ifs <;> simp
  · simp only [testBit_setBit_ι, Function.update_apply]
    split_ifs <;> simp
  · rfl

theorem anti_Z (j : Q') (m : MP) :
    anti (Pauli.Z j) (decP N m).p = m.x.testBit (N.ι j) := by
  simp only [anti, Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, decP]
  simp [GenPauli.Z, GenPauli.ofZ, b2f_ne_zero_iff]

theorem anti_X (j : Q') (m : MP) :
    anti (Pauli.X j) (decP N m).p = m.z.testBit (N.ι j) := by
  simp only [anti, Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, decP]
  simp [GenPauli.X, GenPauli.ofX, b2f_ne_zero_iff]

theorem decP_measStepM {pos : List ℕ} (hpos : Enum N pos) (M : Pauli Q') (a : MP → Bool)
    (ha : ∀ m, anti M (decP N m).p = a m) (Mm : MP) (n : ℕ) (hM : decP N Mm = ⟨M, [n]⟩)
    (S : List MP) :
    (measStepM pos a Mm S).map (decP N) = measStep M n (S.map (decP N)) := by
  have hf : (fun e : SPauli Q' => anti M e.p) ∘ decP N = a := funext fun m => ha m
  unfold measStep measStepM
  rw [List.find?_map, hf]
  cases hfind : S.find? a with
  | none => simp [hM]
  | some g =>
    simp only [Option.map_some, List.map_append, List.map_map, List.filter_map, List.map_cons,
      List.map_nil, hM]
    have hf' : (fun e : SPauli Q' => !anti M e.p) ∘ decP N = fun e => !a e :=
      funext fun m => by simp [ha]
    rw [hf', hf]
    congr 2
    refine List.map_congr_left fun e _ => ?_
    simp [decP_mulM N hpos]

/-! ### The run of a fragment -/

section Frag

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R] (N₀ : Num Q)
  (N : Num (Q ⊕ R))

/-- The flat circuit of a list of valid raw instructions, on the qubits `Q ⊕ R`. -/
def instrsOf : (L : List RawOp) → (∀ o ∈ L, N₀.Valid o) → FlatCircuit (Q ⊕ R)
  | [], _ => []
  | o :: L, h => ((N₀.toOp o (h o List.mem_cons_self)).map Function.Embedding.inl).instr ::
      instrsOf L (fun o ho => h o (List.mem_cons_of_mem _ ho))

theorem length_instrsOf (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) :
    (instrsOf (R := R) N₀ L hL).length = L.length := by
  induction L with
  | nil => rfl
  | cons o L ih => simp [instrsOf, ih]

theorem getElem_instrsOf (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) (i : ℕ)
    (hi : i < (instrsOf (R := R) N₀ L hL).length) (hi' : i < L.length) :
    (instrsOf (R := R) N₀ L hL)[i] =
      ((N₀.toOp L[i] (hL _ (List.getElem_mem hi'))).map Function.Embedding.inl).instr := by
  induction L generalizing i with
  | nil => simp at hi'
  | cons o L ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ i (by simpa [length_instrsOf] using hi') (by simpa using hi')

/-- The flat circuit of the fragment of a list of raw instructions. -/
theorem fragCirc_frag (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) :
    fragCirc (N₀.frag L hL) R = instrsOf N₀ L hL := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · simp [fragCirc, length_instrsOf, Num.frag]
  · rw [getElem_instrsOf N₀ L hL i h2 (by simpa [fragCirc, Num.frag] using h1)]
    simp [fragCirc, Num.frag]

variable {pos : List ℕ} (hpos : Enum N pos) (hN : ∀ q, N.ι (.inl q) = N₀.ι q)
include hpos hN

/-- **One mirrored step decodes to one step of the tableau run.** -/
theorem decP_stepM (o : RawOp) (ho : N₀.Valid o) (n : ℕ) (S : List MP) :
    (stepM pos o n S).map (decP N) =
      stepI ((N₀.toOp o ho).map Function.Embedding.inl).instr n (S.map (decP N)) := by
  rcases o with ⟨k, q0, q1⟩
  have h0 : N.ι (.inl (N₀.dq q0)) = q0 := (hN _).trans ho.1
  have h1 : N.ι (.inl (N₀.dq q1)) = q1 := (hN _).trans ho.2.1
  have hZ : ∀ m : MP, m.x.testBit q0 = m.x.testBit (N.ι (.inl (N₀.dq q0))) := fun m => by rw [h0]
  have hX : ∀ m : MP, m.z.testBit q0 = m.z.testBit (N.ι (.inl (N₀.dq q0))) := fun m => by rw [h0]
  have hpow : ∀ q : Q ⊕ R, F2.ofBool ((2 ^ q0).testBit (N.ι q)) =
      (Pi.single (.inl (N₀.dq q0) : Q ⊕ R) (1 : F2) : Q ⊕ R → F2) q := by
    intro q
    rw [Nat.testBit_two_pow, Pi.single_apply]
    by_cases hq : q = .inl (N₀.dq q0)
    · subst hq; simp [h0]
    · rw [ite_eq_right hq]
      have : q0 ≠ N.ι q := fun e => hq (N.ι_injective (by rw [h0]; exact e.symm))
      simp [this]
  cases k
  · -- prep0
    change S.map (decP N) = (S.map (decP N)).map fun e => ⟨(CliffordGate.pauli 1).apply e.p, e.r⟩
    simp [CliffordGate.apply]
  · -- prepPlus
    change (S.map (hM q0)).map (decP N) = (S.map (decP N)).map
      fun e => ⟨(CliffordGate.H (.inl (N₀.dq q0))).apply e.p, e.r⟩
    conv_lhs => rw [← h0]
    simp only [List.map_map, List.map_inj_left, Function.comp_apply]
    intro a _
    rw [decP_hM]
    rfl
  · -- wait
    change S.map (decP N) = (S.map (decP N)).map fun e => ⟨(CliffordGate.pauli 1).apply e.p, e.r⟩
    simp [CliffordGate.apply]
  · -- H
    change (S.map (hM q0)).map (decP N) = (S.map (decP N)).map
      fun e => ⟨(CliffordGate.H (.inl (N₀.dq q0))).apply e.p, e.r⟩
    conv_lhs => rw [← h0]
    simp only [List.map_map, List.map_inj_left, Function.comp_apply]
    intro a _
    rw [decP_hM]
    rfl
  · -- S
    change (S.map (sM q0)).map (decP N) = (S.map (decP N)).map
      fun e => ⟨(CliffordGate.S (.inl (N₀.dq q0))).apply e.p, e.r⟩
    conv_lhs => rw [← h0]
    simp only [List.map_map, List.map_inj_left, Function.comp_apply]
    intro a _
    rw [decP_sM]
    rfl
  · -- cnot
    have hne : (.inl (N₀.dq q0) : Q ⊕ R) ≠ .inl (N₀.dq q1) := fun e =>
      ho.2.2.1 rfl (by rw [← h0, ← h1, e])
    change (S.map (cM q0 q1)).map (decP N) = (S.map (decP N)).map
      fun e => ⟨(CliffordGate.CNOT (.inl (N₀.dq q0)) (.inl (N₀.dq q1)) hne).apply e.p, e.r⟩
    conv_lhs => rw [← h0, ← h1]
    simp only [List.map_map, List.map_inj_left, Function.comp_apply]
    intro a _
    rw [decP_cM]
    rfl
  · -- measZ
    refine decP_measStepM N hpos (Pauli.Z (.inl (N₀.dq q0))) _ (fun m => ?_) _ n ?_ S
    · rw [anti_Z, hZ]
    · simp only [decP, SPauli.mk.injEq, and_true]
      ext q
      · simp [GenPauli.Z, GenPauli.ofZ]
      · exact hpow q
      · rfl
  · -- measX
    refine decP_measStepM N hpos (Pauli.X (.inl (N₀.dq q0))) _ (fun m => ?_) _ n ?_ S
    · rw [anti_X, hX]
    · simp only [decP, SPauli.mk.injEq, and_true]
      ext q
      · exact hpow q
      · simp [GenPauli.X, GenPauli.ofX]
      · rfl

/-- **The mirrored run decodes to the tableau run** of the flat circuit of the fragment. -/
theorem decP_runM (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) (k : ℕ) (S : List MP) :
    (runM pos L k S).map (decP N) = Tableau.run (fragCirc (N₀.frag L hL) R) k (S.map (decP N)) := by
  rw [fragCirc_frag]
  induction L generalizing k S with
  | nil => rfl
  | cons o L ih =>
    simp only [runM, instrsOf, Tableau.run]
    rw [ih _ (k + 1), decP_stepM N₀ N hpos hN]

/-- An element of the mirrored run decodes to an element of the tableau run. -/
theorem mem_run_of_mem_runM (L : List RawOp) (hL : ∀ o ∈ L, N₀.Valid o) (k : ℕ) (S : List MP)
    {m : MP} (hm : m ∈ runM pos L k S) :
    decP N m ∈ Tableau.run (fragCirc (N₀.frag L hL) R) k (S.map (decP N)) := by
  rw [← decP_runM N₀ N hpos hN L hL k S]
  exact List.mem_map_of_mem hm

end Frag

end FTQCLean.Tower.Reflect
