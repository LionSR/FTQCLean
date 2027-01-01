/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.RepEC
import FTQCLean.FT.Flag.Correction.Lookup

/-!
# Weight-four flagged circuits are `t`-flag circuits for every `t`

Chamberland and Beverland call a circuit for measuring `P` a `t`-flag circuit if every set of
`v ≤ t` faults that raises no flag leaves a data error `E` with `min (wt E, wt (E P)) ≤ v`
(their Definition 6). The flagged circuit of Chao and Reichardt
(`FTQCLean.FT.Flag.Schedules.LocationCircuit`) is a `1`-flag circuit for every weight. For weight
four it is a `t`-flag circuit for every `t`: the data error of a location fault is a multiple of a
suffix of the controlled Paulis plus a single-qubit error on the qubit of the gate, and for every
pair (triple) of location faults that raises no flag the suffixes and the touched qubits fit into
two (three) qubits, up to the measured operator (`PauliFrame.two_flag_comb`,
`PauliFrame.three_flag_comb`, checked by `decide`); four or more faults leave an error on the four
qubits of the operator anyway.

With the flag error sets `LocationFlagCircuit.flagErr v` of all data errors of at most `v` faults
that raise the flag (Chamberland–Beverland, Definition 9), the circuit has the `t`-flag property of
`FTQCLean.FT.Flag.Correction.RepEC`, so repeated flag error correction with the canonical decoder
corrects `t` faults for every code with weight-four generators that satisfies the flag `t`-FTEC
condition (Chamberland–Beverland, Definition 11).

## Main statements

* `PauliFrame.LocationFlagCircuit.unflagged_two`: two faults that raise no flag leave an error of
  weight at most two up to the measured operator.
* `PauliFrame.LocationFlagCircuit.unflagged_three`: the same for three faults and weight three.
* `PauliFrame.LocationFlagCircuit.isTFlagStep_four`: the `t`-flag property of weight-four flagged
  circuits, for every `t`.
* `PauliFrame.flagRepCircuits4_isFTEC`: repeated flag error correction with weight-four flagged
  circuits corrects `t` faults under the flag `t`-FTEC condition.

Sources: C. Chamberland and M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246, Definitions 6, 9, 11; R. Chao and
B. W. Reichardt, *Quantum error correction with only two extra qubits*, Phys. Rev. Lett. 121,
050502 (2018), arXiv:1705.02329.
-/

open Finset

namespace PauliFrame

section Local

variable {w : ℕ}

/-- The controlled gates whose Paulis a fault at a location copies onto the data, when the `X`
part of the fault on the ancilla is `b`. -/
def locMask : FLoc w → F2 → Fin w → F2
  | .prepA, b => fun _ => b
  | .gate j, b => b • tailPat _ j.val
  | .cnot i, b => b • tailPat _ (cnotAfter w i)
  | _, _ => 0

/-- The gate qubits on which a fault at a location leaves a single-qubit error. -/
def locJ : FLoc w → Finset (Fin w)
  | .gate j => {j}
  | _ => ∅

/-- The single-qubit error of a fault at a location, on the gate qubits. -/
def locSgl : FLoc w → LocFault → Symp (Fin w) F2
  | .gate j, v => single1 j (v 2) (v 3)
  | _, _ => 0

/-- The flag flip of a location fault in terms of its components `0` and `2`. -/
def flagB (L : FLoc w) (b c : F2) : F2 := flagEff L ![b, 0, c, 0]

theorem flagEff_eq_flagB (L : FLoc w) (v : LocFault) : flagEff L v = flagB L (v 0) (v 2) := by
  cases L <;> simp [flagB, flagEff]

theorem locSgl_supp (L : FLoc w) (v : LocFault) :
    ∀ k ∉ locJ L, locSgl L v (Sum.inl k) = 0 ∧ locSgl L v (Sum.inr k) = 0 := by
  intro k hk
  cases L with
  | gate j => exact LocationFlagCircuit.single1_supp j _ _ k (by simpa [locJ] using hk)
  | _ => exact ⟨rfl, rfl⟩

theorem mask_smul_left {κ : Type*} (b : F2) (a : κ → F2) (v : Symp κ F2) :
    mask (b • a) v = b • mask a v := by
  apply Symp.ext_xz <;> funext k <;> simp [mask]

/-- **Pairs of location faults of a weight-four flagged circuit**: if the flag flips cancel, the
suffixes and the touched qubits lie in at most two qubits, up to the measured operator. -/
theorem two_flag_comb : ∀ (L₁ L₂ : FLoc 4) (b₁ c₁ b₂ c₂ : F2), L₁ ≠ L₂ →
    flagB L₁ b₁ c₁ + flagB L₂ b₂ c₂ = 0 → ∃ a : F2,
      (univ.filter (fun k => locMask L₁ b₁ k + locMask L₂ b₂ k + a ≠ 0) ∪ locJ L₁ ∪
        locJ L₂).card ≤ 2 := by
  -- A location fault enters only through its flag flip, mask and touched qubits. Their values
  -- are those of fourteen location faults, listed with the flag flip; the kernel checks the pairs.
  obtain ⟨S, hS, key⟩ : ∃ S : List (FLoc 4 × F2 × F2),
      (∀ (L : FLoc 4) (b c : F2), ∃ y ∈ S, flagB L b c = y.2.2 ∧
        locMask L b = locMask y.1 y.2.1 ∧ locJ L = locJ y.1) ∧
      ∀ x ∈ S, ∀ y ∈ S, x.2.2 + y.2.2 = 0 → ∃ a : F2, (univ.filter (fun k =>
        locMask x.1 x.2.1 k + locMask y.1 y.2.1 k + a ≠ 0) ∪ locJ x.1 ∪ locJ y.1).card ≤ 2 :=
    ⟨[(.prepA, 0, 0), (.prepA, 0, 1), (.prepA, 1, 0), (.cnot 0, 1, 0), (.cnot 0, 1, 1),
      (.cnot 1, 1, 0), (.cnot 1, 1, 1), (.gate 0, 0, 0), (.gate 0, 1, 0), (.gate 1, 0, 0),
      (.gate 1, 1, 1), (.gate 2, 0, 0), (.gate 2, 1, 1), (.gate 3, 0, 0)],
      by decide +kernel, by decide +kernel⟩
  intro L₁ L₂ b₁ c₁ b₂ c₂ _ h
  obtain ⟨y₁, hy₁, f₁, m₁, j₁⟩ := hS L₁ b₁ c₁
  obtain ⟨y₂, hy₂, f₂, m₂, j₂⟩ := hS L₂ b₂ c₂
  rw [f₁, f₂] at h
  rw [m₁, m₂, j₁, j₂]
  exact key y₁ hy₁ y₂ hy₂ h

/-- **Triples of location faults of a weight-four flagged circuit**: if the flag flips cancel, the
suffixes and the touched qubits lie in at most three qubits, up to the measured operator. -/
theorem three_flag_comb : ∀ (L₁ L₂ L₃ : FLoc 4) (b₁ c₁ b₂ c₂ b₃ c₃ : F2),
    flagB L₁ b₁ c₁ + flagB L₂ b₂ c₂ + flagB L₃ b₃ c₃ = 0 → ∃ a : F2,
      (univ.filter (fun k => locMask L₁ b₁ k + locMask L₂ b₂ k + locMask L₃ b₃ k + a ≠ 0) ∪
        locJ L₁ ∪ locJ L₂ ∪ locJ L₃).card ≤ 3 := by
  -- A location fault enters only through its flag flip, the gates it copies onto the data and
  -- the gate qubits it touches; code the last two by numbers whose bit `k` stands for qubit `k`.
  -- Fourteen codes occur, and the kernel checks their triples.
  obtain ⟨S, hS, key⟩ : ∃ S : List (ℕ × ℕ × ℕ),
      (∀ (L : FLoc 4) (b c : F2), ∃ y ∈ S, flagB L b c = (y.1 : F2) ∧ ∀ k : Fin 4,
        locMask L b k = (if y.2.1.testBit k then 1 else 0) ∧ (k ∈ locJ L ↔ y.2.2.testBit k)) ∧
      (S.all fun x => S.all fun y => S.all fun z => (x.1 + y.1 + z.1) % 2 != 0 ||
        [false, true].any fun a => (List.range 4).any fun k =>
          !((x.2.1 ^^^ y.2.1 ^^^ z.2.1 ^^^ if a then 15 else 0) ||| x.2.2 ||| y.2.2 |||
            z.2.2).testBit k) :=
    ⟨[(0, 0, 0), (1, 0, 0), (0, 15, 0), (0, 14, 0), (1, 14, 0), (0, 8, 0), (1, 8, 0), (0, 0, 1),
      (0, 14, 1), (0, 0, 2), (1, 12, 2), (0, 0, 4), (1, 8, 4), (0, 0, 8)],
      by decide +kernel, by decide +kernel⟩
  have hsum : ∀ b₁ b₂ b₃ a : Bool, (b₁ ^^ b₂ ^^ b₃ ^^ a) = false →
      ((if b₁ then 1 else 0) + (if b₂ then 1 else 0) + (if b₃ then 1 else 0) +
        (if a then 1 else 0) : F2) = 0 := by
    decide
  have h15 : ∀ (a : Bool) (k : ℕ), k < 4 → (if a then 15 else 0 : ℕ).testBit k = a := by
    decide
  intro L₁ L₂ L₃ b₁ c₁ b₂ c₂ b₃ c₃ h
  obtain ⟨y₁, hy₁, f₁, e₁⟩ := hS L₁ b₁ c₁
  obtain ⟨y₂, hy₂, f₂, e₂⟩ := hS L₂ b₂ c₂
  obtain ⟨y₃, hy₃, f₃, e₃⟩ := hS L₃ b₃ c₃
  rw [f₁, f₂, f₃, ← Nat.cast_add, ← Nat.cast_add, ZMod.natCast_eq_zero_iff] at h
  have hkey :=
    List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 key y₁ hy₁) y₂ hy₂) y₃ hy₃
  simp only [Nat.mod_eq_zero_of_dvd h, bne_self_eq_false, Bool.false_or, List.any_eq_true,
    List.mem_range] at hkey
  obtain ⟨a, -, k, hk, hbit⟩ := hkey
  simp only [Nat.testBit_or, Nat.testBit_xor, h15 a k hk, Bool.not_eq_true', Bool.or_eq_false_iff]
    at hbit
  refine ⟨if a then 1 else 0, ?_⟩
  have hnot : (⟨k, hk⟩ : Fin 4) ∉ univ.filter (fun k => locMask L₁ b₁ k + locMask L₂ b₂ k +
      locMask L₃ b₃ k + (if a then 1 else 0) ≠ 0) ∪ locJ L₁ ∪ locJ L₂ ∪ locJ L₃ := by
    simp only [mem_union, mem_filter, mem_univ, true_and, not_or, not_not, (e₁ _).1, (e₂ _).1,
      (e₃ _).1, (e₁ _).2, (e₂ _).2, (e₃ _).2, hbit.1.1.2, hbit.1.2, hbit.2]
    exact ⟨⟨⟨hsum _ _ _ _ hbit.1.1.1, Bool.false_ne_true⟩, Bool.false_ne_true⟩,
      Bool.false_ne_true⟩
  have := card_lt_univ_of_notMem hnot
  rw [Fintype.card_fin] at this
  omega

end Local

namespace LocationFlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} (C : LocationFlagCircuit ι w)

/-- **The flag error sets** (Chamberland–Beverland, Definition 9): the data errors of fault paths
with at most `v` faults that raise the flag. -/
def flagErr (v : ℕ) : Set (Symp ι F2) :=
  {g | ∃ φ : FLoc w → LocFault, C.gadget.faults φ ≤ v ∧ C.gadget.flag φ ≠ 0 ∧
    g = ∑ L, C.dataEff L (φ L)}

omit [Fintype ι] in
/-- The data error of a location fault: the mask of its location applied to the controlled
Paulis, and its single-qubit error. -/
theorem dataEff_eq (L : FLoc w) (v : LocFault) :
    C.dataEff L v = push C.pos (mask (locMask L (v 0)) C.ctrl + locSgl L v) := by
  have h0 : mask (0 : Fin w → F2) C.ctrl = 0 := by
    rw [show (0 : Fin w → F2) = fun _ => 0 from rfl, mask_const, zero_smul]
  cases L with
  | prepA =>
    change v 0 • C.pauli = push C.pos (mask (fun _ => v 0) C.ctrl + 0)
    rw [mask_const, add_zero, map_smul, pauli]
  | gate j =>
    change v 0 • push C.pos (mask (tailPat _ j.val) C.ctrl) + push C.pos (single1 j (v 2) (v 3)) =
      push C.pos (mask (v 0 • tailPat _ j.val) C.ctrl + single1 j (v 2) (v 3))
    rw [mask_smul_left, map_add, map_smul]
  | cnot i =>
    change v 0 • push C.pos (mask (tailPat _ (cnotAfter w i)) C.ctrl) =
      push C.pos (mask (v 0 • tailPat _ (cnotAfter w i)) C.ctrl + 0)
    rw [mask_smul_left, add_zero, map_smul]
  | prepF =>
    change (0 : Symp ι F2) = push C.pos (mask 0 C.ctrl + 0)
    rw [h0, add_zero, map_zero]
  | measA =>
    change (0 : Symp ι F2) = push C.pos (mask 0 C.ctrl + 0)
    rw [h0, add_zero, map_zero]
  | measF =>
    change (0 : Symp ι F2) = push C.pos (mask 0 C.ctrl + 0)
    rw [h0, add_zero, map_zero]

/-- **Two faults that raise no flag** in a weight-four flagged circuit leave a data error of
weight at most two, up to the measured operator. -/
theorem unflagged_two (C : LocationFlagCircuit ι 4) {φ : FLoc 4 → LocFault}
    (h2 : C.gadget.faults φ = 2) (hf : C.gadget.flag φ = 0) :
    ∃ a : F2, Symp.weight (∑ L, C.dataEff L (φ L) + a • C.pauli) ≤ 2 := by
  change (univ.filter fun L => φ L ≠ 0).card = 2 at h2
  obtain ⟨L₁, L₂, hne, hS⟩ := Finset.card_eq_two.1 h2
  have hz : ∀ L, L ≠ L₁ → L ≠ L₂ → φ L = 0 := fun L h₁ h₂ => by
    by_contra h
    have : L ∈ univ.filter fun L => φ L ≠ 0 := by simp [h]
    rw [hS] at this
    simp [h₁, h₂] at this
  have hD : ∑ L, C.dataEff L (φ L) = C.dataEff L₁ (φ L₁) + C.dataEff L₂ (φ L₂) :=
    Finset.sum_eq_add L₁ L₂ hne (fun c _ hc => by rw [hz c hc.1 hc.2, C.dataEff_zero])
      (by simp) (by simp)
  have hF0 : C.gadget.flag φ = flagEff L₁ (φ L₁) + flagEff L₂ (φ L₂) :=
    Finset.sum_eq_add (s := univ) (f := fun L => flagEff L (φ L)) L₁ L₂ hne
      (fun c _ hc => by simp only [hz c hc.1 hc.2, flagEff_zero]) (by simp) (by simp)
  have hF : flagEff L₁ (φ L₁) + flagEff L₂ (φ L₂) = 0 := hF0 ▸ hf
  rw [flagEff_eq_flagB, flagEff_eq_flagB] at hF
  obtain ⟨a, ha⟩ := two_flag_comb L₁ L₂ _ _ _ _ hne hF
  refine ⟨a, ?_⟩
  have hx : ∑ L, C.dataEff L (φ L) + a • C.pauli = push C.pos
      (mask (locMask L₁ (φ L₁ 0) + locMask L₂ (φ L₂ 0) + fun _ => a) C.ctrl +
        (locSgl L₁ (φ L₁) + locSgl L₂ (φ L₂))) := by
    rw [hD, C.dataEff_eq, C.dataEff_eq, mask_add_left, mask_add_left, mask_const, pauli]
    simp only [map_add, map_smul]
    abel
  rw [hx]
  refine (weight_push_le _ _).trans ((weight_le_card_of_forall _ fun k hk => ?_).trans ha)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_not] at hk
  obtain ⟨⟨hm, hJ₁⟩, hJ₂⟩ := hk
  obtain ⟨h₁x, h₁z⟩ := locSgl_supp L₁ (φ L₁) k hJ₁
  obtain ⟨h₂x, h₂z⟩ := locSgl_supp L₂ (φ L₂) k hJ₂
  have hm' : (locMask L₁ (φ L₁ 0) + locMask L₂ (φ L₂ 0) + (fun _ => a : Fin 4 → F2)) k = 0 := by
    simpa using hm
  refine ⟨?_, ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, mask_inl, hm', zero_mul, h₁x, h₂x]
    simp
  · rw [Pi.add_apply, Pi.add_apply, mask_inr, hm', zero_mul, h₁z, h₂z]
    simp

omit [DecidableEq ι] in
/-- A sum over the locations of effects vanishing at the trivial fault is the sum over the faulty
locations. -/
theorem sum_supp {α : Type*} [AddCommMonoid α] (f : FLoc w → LocFault → α) (hf : ∀ L, f L 0 = 0)
    (φ : FLoc w → LocFault) :
    ∑ L, f L (φ L) = ∑ L ∈ univ.filter (fun L => φ L ≠ 0), f L (φ L) :=
  (Finset.sum_subset (Finset.subset_univ _) fun L _ hL => by
    rw [show φ L = 0 by simpa using hL, hf]).symm

/-- **Three faults that raise no flag** in a weight-four flagged circuit leave a data error of
weight at most three, up to the measured operator. -/
theorem unflagged_three (C : LocationFlagCircuit ι 4) {φ : FLoc 4 → LocFault}
    (h3 : C.gadget.faults φ = 3) (hf : C.gadget.flag φ = 0) :
    ∃ a : F2, Symp.weight (∑ L, C.dataEff L (φ L) + a • C.pauli) ≤ 3 := by
  change (univ.filter fun L => φ L ≠ 0).card = 3 at h3
  obtain ⟨L₁, L₂, L₃, h₁₂, h₁₃, h₂₃, hS⟩ := Finset.card_eq_three.1 h3
  have hsum : ∀ (f : FLoc 4 → LocFault → Symp ι F2), (∀ L, f L 0 = 0) →
      ∑ L, f L (φ L) = f L₁ (φ L₁) + f L₂ (φ L₂) + f L₃ (φ L₃) := fun f hf0 => by
    rw [sum_supp f hf0, hS, Finset.sum_insert (by simp [h₁₂, h₁₃]),
      Finset.sum_insert (by simp [h₂₃]), Finset.sum_singleton, add_assoc]
  have hF : flagEff L₁ (φ L₁) + flagEff L₂ (φ L₂) + flagEff L₃ (φ L₃) = 0 := by
    have h := sum_supp (fun L v => flagEff L v) flagEff_zero φ
    rw [hS, Finset.sum_insert (by simp [h₁₂, h₁₃]), Finset.sum_insert (by simp [h₂₃]),
      Finset.sum_singleton, ← add_assoc] at h
    rw [← h]
    exact hf
  rw [flagEff_eq_flagB, flagEff_eq_flagB, flagEff_eq_flagB] at hF
  obtain ⟨a, ha⟩ := three_flag_comb L₁ L₂ L₃ _ _ _ _ _ _ hF
  refine ⟨a, ?_⟩
  have hx : ∑ L, C.dataEff L (φ L) + a • C.pauli = push C.pos
      (mask (locMask L₁ (φ L₁ 0) + locMask L₂ (φ L₂ 0) + locMask L₃ (φ L₃ 0) + fun _ => a)
        C.ctrl + (locSgl L₁ (φ L₁) + locSgl L₂ (φ L₂) + locSgl L₃ (φ L₃))) := by
    rw [hsum _ C.dataEff_zero, C.dataEff_eq, C.dataEff_eq, C.dataEff_eq, mask_add_left,
      mask_add_left, mask_add_left, mask_const, pauli]
    simp only [map_add, map_smul]
    abel
  rw [hx]
  refine (weight_push_le _ _).trans ((weight_le_card_of_forall _ fun k hk => ?_).trans ha)
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or,
    not_not] at hk
  obtain ⟨⟨⟨hm, hJ₁⟩, hJ₂⟩, hJ₃⟩ := hk
  obtain ⟨h₁x, h₁z⟩ := locSgl_supp L₁ (φ L₁) k hJ₁
  obtain ⟨h₂x, h₂z⟩ := locSgl_supp L₂ (φ L₂) k hJ₂
  obtain ⟨h₃x, h₃z⟩ := locSgl_supp L₃ (φ L₃) k hJ₃
  have hm' : (locMask L₁ (φ L₁ 0) + locMask L₂ (φ L₂ 0) + locMask L₃ (φ L₃ 0) +
      (fun _ => a : Fin 4 → F2)) k = 0 := by
    simpa using hm
  refine ⟨?_, ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, mask_inl, hm', zero_mul, h₁x, h₂x, h₃x]
    simp
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, mask_inr, hm', zero_mul, h₁z, h₂z, h₃z]
    simp

/-- The data error of a weight-four flagged circuit has weight at most four. -/
theorem weight_dataEff_le_four (C : LocationFlagCircuit ι 4) (φ : FLoc 4 → LocFault) :
    Symp.weight (∑ L, C.dataEff L (φ L)) ≤ 4 := by
  rw [Finset.sum_congr rfl fun L _ => C.dataEff_eq L (φ L), ← map_sum]
  exact (weight_push_le _ _).trans ((Symp.weight_le_card _).trans (by simp))

/-- **Weight-four flagged circuits are `t`-flag circuits for every `t`** (Chamberland–Beverland,
Definitions 6 and 9): with at most `t` faults, the data error is a multiple of the measured
operator and an error of weight at most the number of faults when no flag is raised, and a flag
error of `flagErr` when it is. -/
theorem isTFlagStep_four (C : LocationFlagCircuit ι 4) (t : ℕ) :
    C.gadget.IsTFlagStep C.pauli C.flagErr t := by
  have h1 := C.isFlagStep (by norm_num)
  refine ⟨h1.clean, fun e φ _ => ?_⟩
  by_cases hf : C.gadget.flag φ = 0
  · have hout : ∀ a : F2, C.gadget.out e φ = e + a • C.pauli +
        (∑ L, C.dataEff L (φ L) + a • C.pauli) := fun a => by
      change e + ∑ L, C.dataEff L (φ L) = _
      f2_abel
    rcases Nat.lt_or_ge (C.gadget.faults φ) 2 with hlt | hge
    · obtain ⟨a, g, hout, hw, -⟩ := h1.single e φ (by omega)
      exact ⟨a, g, hout, hw, fun h => absurd hf h⟩
    rcases Nat.lt_or_ge (C.gadget.faults φ) 3 with hlt' | hge'
    · have h2 : C.gadget.faults φ = 2 := by omega
      obtain ⟨a, ha⟩ := C.unflagged_two h2 hf
      exact ⟨a, _, hout a, fun _ => by rw [h2]; exact ha, fun h => absurd hf h⟩
    rcases Nat.lt_or_ge (C.gadget.faults φ) 4 with hlt'' | hge''
    · have h3 : C.gadget.faults φ = 3 := by omega
      obtain ⟨a, ha⟩ := C.unflagged_three h3 hf
      exact ⟨a, _, hout a, fun _ => by rw [h3]; exact ha, fun h => absurd hf h⟩
    · refine ⟨0, _, hout 0, fun _ => ?_, fun h => absurd hf h⟩
      rw [zero_smul, add_zero]
      exact (C.weight_dataEff_le_four φ).trans hge''
  · refine ⟨0, ∑ L, C.dataEff L (φ L), ?_, fun h => absurd h hf,
      fun _ => ⟨φ, le_rfl, hf, rfl⟩⟩
    change e + ∑ L, C.dataEff L (φ L) = _
    rw [zero_smul, add_zero]

end LocationFlagCircuit

section Protocol

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Repeated flag error correction for `t` faults, for the code measured by the weight-four
flagged circuits `circ j`, `j < r`, with the canonical decoder and at most `N` rounds. -/
noncomputable def flagRep4CircuitsEC (circ : ℕ → LocationFlagCircuit ι 4) (r t N : ℕ) :
    ECGadget ι (FlagRepRounds ι fun _ => FLoc 4 → LocFault) :=
  flagRepEC (fun j => (circ j).gadget) r
    (flagRepDec (fun j v => (circ j).flagErr v) (fun j => (circ j).pauli) r t
      (lookup (fun j : Fin r => (circ j).pauli) ∅)) t N

/-- **Repeated flag error correction with weight-four flagged circuits corrects `t` faults**
(Chamberland–Beverland, Section 3.1): for commuting generators measured by weight-four flagged
circuits, at least `(t + 1)²` rounds, and the flag `t`-FTEC condition (errors of the flag error
sets with at most `t` faults and the same syndrome differ by a stabilizer), the protocol satisfies
ECRP and ECCP for `t` faults. -/
theorem flagRepCircuits4_isFTEC (circ : ℕ → LocationFlagCircuit ι 4) (r t : ℕ)
    (hcomm : ∀ i j : Fin r, Symp.form (circ i).pauli (circ j).pauli = 0) {N : ℕ}
    (hN : (t + 1) * (t + 1) ≤ N)
    (hdist : ∀ P E E', (∀ j ∈ P, j < r) → InFlagErr (fun j v => (circ j).flagErr v) P t E →
      InFlagErr (fun j v => (circ j).flagErr v) P t E' →
      syn (fun j : Fin r => (circ j).pauli) E = syn (fun j : Fin r => (circ j).pauli) E' →
      E + E' ∈ circSpan circ r) :
    (flagRep4CircuitsEC circ r t N).IsFTEC (circSpan circ r) t := by
  have : Nonempty ι := ⟨(circ 0).pos 0⟩
  exact flagRepDec_isFTEC (G := fun j => (circ j).gadget) (M := fun j => (circ j).pauli)
    (Hf := fun j v => (circ j).flagErr v) (Symp.span_range_le_dual hcomm)
    (fun j hj => Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩)
    (fun _ h => mem_dual_of_syn_eq_zero rfl h) (fun j => (circ j).isTFlagStep_four t)
    hN (syn_lookup_syn _ _) hdist

end Protocol

end PauliFrame
