/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadDef
/-!
# The EC gadget of a bit is correct (Section 15.3.1)

The EC gadget of a block of bits (`MFGad.ecB`: two rounds of majority voting through private
copies) satisfies the ECRP, and the ECCP up to operators diagonal in the encoded bit: a
location ideal up to phases may apply a phase depending on the bits it reads.

Every location of the gadget is a classical gate, so a nonzero entry of a Kraus operator of the
chain of its locations follows a run of the gadget on the values of the wires (`MFGad.Sem`): a
location without fault makes a transition of its ideal channel, a faulty location changes only
its own wires. A round without fault writes the majority of the data bits into every data bit.
A round with one fault from a repeated word `c⁷` ends within distance one of `c⁷`: a fault in
the copies corrupts at most the bit `i₀` of every copy, a fault in the majorities corrupts one
data bit. With one fault in two rounds, one of them is fault-free.

## Main definitions

* `MFGad.Sem`, `MFGad.Hoare`: runs of a list of locations with at most `b` faults.

## Main statements

* `MFGad.sem_of_chain`: a nonzero entry of a chain of maps is a run of its locations.
* `MFGad.sem_ecB_zero`, `MFGad.sem_ecB_one`: the runs of the EC gadget of a block of bits.
* `MFGad.ecB_length`, `MFGad.isECd_ecB`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figure 15.5), Definitions 10.10, 10.11.
-/

open Finset Matrix
open scoped Kronecker
open HilbertMB.CompiledEC (dq)

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFSteane

namespace MFGad

section Runs

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The runs of a list of locations with at most `b` faults**, on the values of the wires: a
location without fault makes a transition of its ideal channel, and a faulty location changes
only its own wires. -/
def Sem : List (WLoc W) → ℕ → (W → F2) → (W → F2) → Prop
  | [], _, y, y' => y' = y
  | k :: L, b, y, y'' =>
    (∃ y', (∃ a, k.fam.op a y' y ≠ 0) ∧ Sem L b y' y'') ∨
      ∃ b', b = b' + 1 ∧ ∃ y', (∀ w ∉ k.supp, y' w = y w) ∧ Sem L b' y' y''

/-- A run without fault is a sequence of transitions of the ideal channels. -/
theorem sem_cons_zero {k : WLoc W} {L : List (WLoc W)} {y y'' : W → F2} :
    Sem (k :: L) 0 y y'' ↔ ∃ y', (∃ a, k.fam.op a y' y ≠ 0) ∧ Sem L 0 y' y'' := by
  simp [Sem]

/-- A run with at most `b` faults has at most `b'` faults for `b ≤ b'`. -/
theorem sem_mono : ∀ {L : List (WLoc W)} {b b' : ℕ} {y y' : W → F2}, b ≤ b' →
    Sem L b y y' → Sem L b' y y'
  | [], _, _, _, _, _, h => h
  | k :: L, b, b', y, y', hb, h => by
    rcases h with ⟨z, hz, h⟩ | ⟨c, rfl, z, hz, h⟩
    · exact Or.inl ⟨z, hz, sem_mono hb h⟩
    · obtain ⟨c', rfl⟩ : ∃ c', b' = c' + 1 := ⟨b' - 1, by omega⟩
      exact Or.inr ⟨c', rfl, z, hz, sem_mono (by omega) h⟩

/-- **A run of a concatenation** is a run of the first list followed by a run of the second,
the faults shared between them. -/
theorem sem_append : ∀ {L₁ L₂ : List (WLoc W)} {b : ℕ} {y y'' : W → F2},
    Sem (L₁ ++ L₂) b y y'' →
      ∃ b₁ b₂, b₁ + b₂ = b ∧ ∃ y', Sem L₁ b₁ y y' ∧ Sem L₂ b₂ y' y''
  | [], _, b, y, _, h => ⟨0, b, Nat.zero_add b, y, rfl, h⟩
  | k :: L₁, L₂, b, y, y'', h => by
    rcases h with ⟨z, hz, h⟩ | ⟨c, rfl, z, hz, h⟩
    · obtain ⟨b₁, b₂, hb, y', h₁, h₂⟩ := sem_append h
      exact ⟨b₁, b₂, hb, y', Or.inl ⟨z, hz, h₁⟩, h₂⟩
    · obtain ⟨b₁, b₂, hb, y', h₁, h₂⟩ := sem_append h
      exact ⟨b₁ + 1, b₂, by omega, y', Or.inr ⟨b₁, rfl, z, hz, h₁⟩, h₂⟩

/-- **A run changes only the wires of its locations.** -/
theorem sem_frame : ∀ {L : List (WLoc W)} {b : ℕ} {y y' : W → F2}, Sem L b y y' →
    ∀ w, (∀ k ∈ L, w ∉ k.supp) → y' w = y w
  | [], _, _, _, h, _, _ => congrFun h _
  | k :: L, _, y, y', h, w, hw => by
    have hk : w ∉ k.supp := hw k List.mem_cons_self
    have hL : ∀ k' ∈ L, w ∉ k'.supp := fun k' hk' => hw k' (List.mem_cons_of_mem _ hk')
    rcases h with ⟨z, ⟨a, ha⟩, h⟩ | ⟨c, -, z, hz, h⟩
    · rw [sem_frame h w hL]
      by_contra hne
      exact ha ((WLoc.fam_local k a).1 z y ⟨w, hk, hne⟩)
    · rw [sem_frame h w hL, hz w hk]

/-- **A Hoare triple of runs**: every run with at most `b` faults of the list `L` from a
configuration satisfying `P` ends in a configuration satisfying `Q`. -/
def Hoare (P : (W → F2) → Prop) (L : List (WLoc W)) (b : ℕ) (Q : (W → F2) → Prop) : Prop :=
  ∀ y y', P y → Sem L b y y' → Q y'

/-- The consequence rule: a stronger precondition and a weaker postcondition. -/
theorem Hoare.mono {P P' Q Q' : (W → F2) → Prop} {L : List (WLoc W)} {b : ℕ}
    (h : Hoare P' L b Q') (hP : ∀ y, P y → P' y) (hQ : ∀ y, Q' y → Q y) : Hoare P L b Q :=
  fun y y' hy hs => hQ y' (h y y' (hP y hy) hs)

/-- Hoare triples without faults compose. -/
theorem Hoare.append0 {P Q R : (W → F2) → Prop} {L₁ L₂ : List (WLoc W)}
    (h₁ : Hoare P L₁ 0 Q) (h₂ : Hoare Q L₂ 0 R) : Hoare P (L₁ ++ L₂) 0 R := by
  intro y y'' hy h
  obtain ⟨b₁, b₂, hb, y', hs₁, hs₂⟩ := sem_append h
  obtain ⟨rfl, rfl⟩ : b₁ = 0 ∧ b₂ = 0 := by omega
  exact h₂ _ _ (h₁ _ _ hy hs₁) hs₂

/-- **Hoare triples with one fault compose**: the fault is in the first or in the second
list. -/
theorem Hoare.append1 {P Q Q' R : (W → F2) → Prop} {L₁ L₂ : List (WLoc W)}
    (h₁ : Hoare P L₁ 0 Q) (h₂ : Hoare Q L₂ 1 R) (h₁' : Hoare P L₁ 1 Q')
    (h₂' : Hoare Q' L₂ 0 R) : Hoare P (L₁ ++ L₂) 1 R := by
  intro y y'' hy h
  obtain ⟨b₁, b₂, hb, y', hs₁, hs₂⟩ := sem_append h
  rcases Nat.lt_or_ge b₁ 1 with hb₁ | hb₁
  · obtain rfl : b₁ = 0 := by omega
    exact h₂ _ _ (h₁ _ _ hy hs₁) (sem_mono (by omega) hs₂)
  · obtain ⟨rfl, rfl⟩ : b₁ = 1 ∧ b₂ = 0 := by omega
    exact h₂' _ _ (h₁' _ _ hy hs₁) hs₂

/-- **The invariant rule for runs without fault of the concatenation of `n` lists.** -/
theorem hoare_flatMap0 {I : ℕ → (W → F2) → Prop} :
    ∀ {n : ℕ} (g : Fin n → List (WLoc W)), (∀ j : Fin n, Hoare (I j) (g j) 0 (I (j + 1))) →
      Hoare (I 0) ((List.finRange n).flatMap g) 0 (I n)
  | 0, _, _ => fun y y' hy h => by
    rw [List.finRange_zero, List.flatMap_nil] at h
    exact (show y' = y from h) ▸ hy
  | n + 1, g, h => by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
    exact (hoare_flatMap0 (g ∘ Fin.castSucc) fun j => h j.castSucc).append0 (h (Fin.last n))

/-- **The invariant rule for runs with one fault of the concatenation of `n` lists**: an
invariant `C` before the fault and an invariant `D` after it. -/
theorem hoare_flatMap1 {C D : ℕ → (W → F2) → Prop} (hCD : ∀ y, C 0 y → D 0 y) :
    ∀ {n : ℕ} (g : Fin n → List (WLoc W)), (∀ j : Fin n, Hoare (C j) (g j) 0 (C (j + 1))) →
      (∀ j : Fin n, Hoare (D j) (g j) 0 (D (j + 1))) →
      (∀ j : Fin n, Hoare (C j) (g j) 1 (D (j + 1))) →
      Hoare (C 0) ((List.finRange n).flatMap g) 1 (D n)
  | 0, _, _, _, _ => fun y y' hy h => by
    rw [List.finRange_zero, List.flatMap_nil] at h
    exact (show y' = y from h) ▸ hCD y hy
  | n + 1, g, hC, hD, hC1 => by
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
    exact Hoare.append1 (hoare_flatMap0 (g ∘ Fin.castSucc) fun j => hC j.castSucc)
      (hC1 (Fin.last n))
      (hoare_flatMap1 hCD (g ∘ Fin.castSucc) (fun j => hC j.castSucc) (fun j => hD j.castSucc)
        fun j => hC1 j.castSucc)
      (hD (Fin.last n))

end Runs

section Steps

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **A transition of the reset of the bit `c`** sets it to `0`. -/
theorem eq_update_of_reset {c : W} {a : (WLoc.reset c).fam.idx} {y y' : W → F2}
    (h : (WLoc.reset c).fam.op a y' y ≠ 0) : y' = Function.update y c 0 := by
  change eraseOp {c} (fun s => if s.val c = 0 then 1 else 0) a y' y ≠ 0 at h
  obtain ⟨h1, -, h3⟩ := eraseOp_ne_zero h
  funext w
  by_cases hw : w = c
  · subst hw
    rw [Function.update_self]
    by_contra hne
    exact h3 (ite_eq_right (by simpa [labOf] using hne))
  · rw [Function.update_of_ne hw]
    exact h1 w (by simpa using hw)

/-- **A transition of a reversible gate on bits** is its map of basis states. -/
theorem eq_bgMap_of_bgate {S : Finset W} {g : Equiv.Perm (Lab S)}
    {a : (WLoc.bgate S g).fam.idx} {y y' : W → F2} (h : (WLoc.bgate S g).fam.op a y' y ≠ 0) :
    y' = bgMap S g y :=
  eq_of_permM_ne_zero (labFam_op_ne_zero h).2

omit [Fintype W] in
/-- **The gate adding a function of the other bits to the bit `c`**, on basis states. -/
theorem bgMap_addAt {S : Finset W} {c : W} (hc : c ∈ S) (f : (W → F2) → F2) (y : W → F2) :
    bgMap S (addAt S c f) y =
      Function.update y c (y c + f (Function.update (labOf S y).val c 0)) := by
  funext w
  by_cases hw : w = c
  · subst hw
    simp [bgMap, addAt, addAtFun, hc, labOf]
  · rw [Function.update_of_ne hw]
    by_cases hwS : w ∈ S
    · simp [bgMap, addAt, addAtFun, hw, hwS, labOf]
    · simp [bgMap, hwS]

/-- **A transition of the classical `CNOT`** from the bit `a` to the bit `c`. -/
theorem eq_update_of_xorG {a c : W} (hac : a ≠ c) {x : (xorG a c).fam.idx} {y y' : W → F2}
    (h : (xorG a c).fam.op x y' y ≠ 0) : y' = Function.update y c (y c + y a) := by
  rw [eq_bgMap_of_bgate h, bgMap_addAt (by simp)]
  simp [Function.update_of_ne hac, labOf]

/-- **A transition of the majority gate** adding the majority of the bits `T` to the bit `d`. -/
theorem eq_update_of_majG {d : W} {T : Fin 7 → W} (hT : ∀ i, T i ≠ d)
    {x : (majG d T).fam.idx} {y y' : W → F2} (h : (majG d T).fam.op x y' y ≠ 0) :
    y' = Function.update y d (y d + maj7 fun i => y (T i)) := by
  rw [eq_bgMap_of_bgate h, bgMap_addAt (by simp)]
  simp [Function.update_of_ne (hT _), labOf]

end Steps

/-! ### The words of a block of a bit -/

/-- The data bits of a configuration of a block. -/
def dat (y : ECQ2 → F2) : Fin 7 → F2 := fun i => y (dq i)

/-- The data wires of a block are distinct. -/
theorem dW_inj {i i' : Fin 7} : dq i = dq i' ↔ i = i' := by simp [dq]

/-- The record wires of a block are distinct. -/
theorem rW_inj {κ κ' : Fin 2} {i i' j j' : Fin 7} :
    rW κ i j = rW κ' i' j' ↔ κ = κ' ∧ i = i' ∧ j = j' := by simp [rW]

/-- A data wire is not a record wire. -/
theorem dW_ne_rW (i : Fin 7) (κ : Fin 2) (i' j : Fin 7) : dq i ≠ rW κ i' j := by simp [dq, rW]

/-- A record wire is not a data wire. -/
theorem rW_ne_dW (κ : Fin 2) (i j i' : Fin 7) : rW κ i j ≠ dq i' := by simp [dq, rW]

/-- The majority of a word differing from the repeated `c` in at most one bit is `c`. -/
theorem maj7_eq_of_ne {d : Fin 7 → F2} {c : F2} {i₀ : Fin 7} (h : ∀ i, i ≠ i₀ → d i = c) :
    maj7 d = c := by
  have hd : d = Function.update (fun _ => c) i₀ (d i₀) := by
    funext i
    by_cases hi : i = i₀
    · subst hi
      simp
    · simp [hi, h i hi]
  have key : ∀ (i₀ : Fin 7) (x c : F2), maj7 (Function.update (fun _ => c) i₀ x) = c := by
    decide
  rw [hd, key]

/-- The majority of a repeated bit is this bit. -/
theorem maj7_const (c : F2) : maj7 (fun _ => c) = c :=
  maj7_eq_of_ne (i₀ := 0) fun _ _ => rfl

/-! ### The two pairs of locations of a round -/

/-- The copy of the data bit `i` into the record bit `i` of the copy `j` without fault. -/
theorem sem_copyPair_zero {i j : Fin 7} {y y' : ECQ2 → F2}
    (h : Sem [WLoc.reset (rW 1 i j), xorG (dq i) (rW 1 i j)] 0 y y') :
    y' = Function.update y (rW 1 i j) (y (dq i)) := by
  obtain ⟨z, ⟨a, ha⟩, h⟩ := sem_cons_zero.1 h
  obtain ⟨z', ⟨a', ha'⟩, h⟩ := sem_cons_zero.1 h
  rw [show y' = z' from h, eq_update_of_xorG (dW_ne_rW i 1 i j) ha', eq_update_of_reset ha]
  simp [Function.update_of_ne (dW_ne_rW i 1 i j)]

/-- The copy of the data bit `i` into the record bit `i` of the copy `j` changes no other wire,
with any faults. -/
theorem sem_copyPair_frame {i j : Fin 7} {b : ℕ} {y y' : ECQ2 → F2}
    (h : Sem [WLoc.reset (rW 1 i j), xorG (dq i) (rW 1 i j)] b y y') (w : ECQ2)
    (h1 : w ≠ rW 1 i j) (h2 : w ≠ dq i) : y' w = y w :=
  sem_frame h w (by simp [WLoc.supp, xorG, h1, h2])

/-- The majority of the copy `j` written into the data bit `j` without fault. -/
theorem sem_majPair_zero {j : Fin 7} {y y' : ECQ2 → F2}
    (h : Sem [WLoc.reset (dq j), majG (dq j) fun i => rW 1 i j] 0 y y') :
    y' = Function.update y (dq j) (maj7 fun i => y (rW 1 i j)) := by
  obtain ⟨z, ⟨a, ha⟩, h⟩ := sem_cons_zero.1 h
  obtain ⟨z', ⟨a', ha'⟩, h⟩ := sem_cons_zero.1 h
  rw [show y' = z' from h, eq_update_of_majG (fun i => rW_ne_dW 1 i j j) ha',
    eq_update_of_reset ha]
  simp [Function.update_of_ne (rW_ne_dW 1 _ j j)]

/-- The majority of the copy `j` written into the data bit `j` changes no other wire, with any
faults. -/
theorem sem_majPair_frame {j : Fin 7} {b : ℕ} {y y' : ECQ2 → F2}
    (h : Sem [WLoc.reset (dq j), majG (dq j) fun i => rW 1 i j] b y y') (w : ECQ2)
    (h1 : w ≠ dq j) (h2 : ∀ i, w ≠ rW 1 i j) : y' w = y w :=
  sem_frame h w (by simp [WLoc.supp, majG, h1, fun i => (h2 i).symm])

/-! ### The two phases of a round -/

/-- The locations copying the data bits into the copy `j` of the word. -/
def copyL (j : Fin 7) : List (WLoc ECQ2) :=
  (List.finRange 7).flatMap fun i => [WLoc.reset (rW 1 i j), xorG (dq i) (rW 1 i j)]

/-- **The first phase of a round**: the data bits copied into the seven private copies. -/
def ecBA : List (WLoc ECQ2) := (List.finRange 7).flatMap copyL

/-- **The second phase of a round**: every data bit replaced by the majority of its copy. -/
def ecBB : List (WLoc ECQ2) :=
  (List.finRange 7).flatMap fun j => [WLoc.reset (dq j), majG (dq j) fun i => rW 1 i j]

/-- A round is its first phase followed by its second phase. -/
theorem ecB1_eq : ecB1 = ecBA ++ ecBB := rfl

/-- **The copy `j` without fault** holds the data bits, and no other wire changes. -/
theorem sem_copyL_zero {j : Fin 7} {y y' : ECQ2 → F2} (h : Sem (copyL j) 0 y y') :
    (∀ w, (∀ i, w ≠ rW 1 i j) → y' w = y w) ∧ ∀ i, y' (rW 1 i j) = y (dq i) := by
  have key := hoare_flatMap0 (I := fun n x => (∀ w, (∀ i, w ≠ rW 1 i j) → x w = y w) ∧
      ∀ i : Fin 7, i.val < n → x (rW 1 i j) = y (dq i)) _ (fun i x x' hx hs => by
    rw [sem_copyPair_zero hs]
    refine ⟨fun w hw => by rw [Function.update_of_ne (hw i), hx.1 w hw], fun i' hi' => ?_⟩
    by_cases hii : i' = i
    · subst hii
      rw [Function.update_self, hx.1 _ fun i'' => dW_ne_rW _ _ _ _]
    · rw [Function.update_of_ne (fun e => hii (rW_inj.1 e).2.1)]
      exact hx.2 i' (by have := Fin.val_ne_of_ne hii; omega))
    y y' ⟨fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ h
  exact ⟨key.1, fun i => key.2 i i.isLt⟩

/-- **The first phase without fault** copies the data bits into every copy, and no other wire
changes. -/
theorem sem_ecBA_zero {y y' : ECQ2 → F2} (h : Sem ecBA 0 y y') :
    (∀ w, (∀ i j, w ≠ rW 1 i j) → y' w = y w) ∧ ∀ i j, y' (rW 1 i j) = y (dq i) := by
  have key := hoare_flatMap0 (I := fun n x =>
      (∀ w, (∀ i (j : Fin 7), j.val < n → w ≠ rW 1 i j) → x w = y w) ∧
      ∀ i (j : Fin 7), j.val < n → x (rW 1 i j) = y (dq i)) copyL (fun j x x' hx hs => by
    obtain ⟨h1, h2⟩ := sem_copyL_zero hs
    refine ⟨fun w hw => ?_, fun i j' hj' => ?_⟩
    · rw [h1 w fun i => hw i j (by omega), hx.1 w fun i j' hj' => hw i j' (by omega)]
    · by_cases hjj : j' = j
      · subst hjj
        rw [h2, hx.1 _ fun _ _ _ => dW_ne_rW _ _ _ _]
      · rw [h1 _ fun i' e => hjj (rW_inj.1 e).2.2]
        exact hx.2 i j' (by have := Fin.val_ne_of_ne hjj; omega))
    y y' ⟨fun _ _ => rfl, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩ h
  exact ⟨fun w hw => key.1 w fun i j _ => hw i j, fun i j => key.2 i j j.isLt⟩

/-- **The second phase without fault** writes into every data bit the majority of its copy, and
no other wire changes. -/
theorem sem_ecBB_zero {y y' : ECQ2 → F2} (h : Sem ecBB 0 y y') :
    (∀ w, (∀ j, w ≠ dq j) → y' w = y w) ∧ ∀ j, y' (dq j) = maj7 fun i => y (rW 1 i j) := by
  have key := hoare_flatMap0 (I := fun n x => (∀ w, (∀ j, w ≠ dq j) → x w = y w) ∧
      ∀ j : Fin 7, j.val < n → x (dq j) = maj7 fun i => y (rW 1 i j)) _ (fun j x x' hx hs => by
    rw [sem_majPair_zero hs]
    refine ⟨fun w hw => by rw [Function.update_of_ne (hw j), hx.1 w hw], fun j' hj' => ?_⟩
    by_cases hjj : j' = j
    · subst hjj
      rw [Function.update_self]
      exact congrArg maj7 (funext fun i => hx.1 _ fun _ => rW_ne_dW _ _ _ _)
    · rw [Function.update_of_ne (fun e => hjj (dW_inj.1 e))]
      exact hx.2 j' (by have := Fin.val_ne_of_ne hjj; omega))
    y y' ⟨fun _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ h
  exact ⟨key.1, fun j => key.2 j j.isLt⟩

/-- **The copy `j` with one fault, from a repeated word**: if the data bits are `c` and the
earlier copies hold `c`, afterwards all data bits but one, `i₀`, are `c`, and every copy up to
`j` holds `c` outside the bit `i₀`. -/
theorem sem_copyL_one {j : Fin 7} {c : F2} {y y' : ECQ2 → F2} (h : Sem (copyL j) 1 y y')
    (hd : ∀ i, y (dq i) = c) (hr : ∀ i (j' : Fin 7), j'.val < j.val → y (rW 1 i j') = c) :
    ∃ i₀, (∀ i, i ≠ i₀ → y' (dq i) = c) ∧
      ∀ i, i ≠ i₀ → ∀ j' : Fin 7, j'.val < j.val + 1 → y' (rW 1 i j') = c := by
  have key := hoare_flatMap1
    (C := fun n x => ((∀ i, x (dq i) = c) ∧ ∀ i (j' : Fin 7), j'.val < j.val → x (rW 1 i j') = c) ∧
      ∀ i : Fin 7, i.val < n → x (rW 1 i j) = c)
    (D := fun n x => ∃ i₀, (∀ i, i ≠ i₀ → x (dq i) = c) ∧
      (∀ i, i ≠ i₀ → ∀ j' : Fin 7, j'.val < j.val → x (rW 1 i j') = c) ∧
      ∀ i : Fin 7, i ≠ i₀ → i.val < n → x (rW 1 i j) = c)
    (fun x hx => ⟨0, fun i _ => hx.1.1 i, fun i _ => hx.1.2 i, fun i _ hi => hx.2 i hi⟩) _
    (fun i x x' hx hs => by
      rw [sem_copyPair_zero hs]
      refine ⟨⟨fun i' => ?_, fun i' j' hj' => ?_⟩, fun i' hi' => ?_⟩
      · rw [Function.update_of_ne (dW_ne_rW _ _ _ _), hx.1.1]
      · rw [Function.update_of_ne (fun e => by have := (rW_inj.1 e).2.2; omega), hx.1.2 i' j' hj']
      · by_cases hii : i' = i
        · subst hii
          rw [Function.update_self, hx.1.1]
        · rw [Function.update_of_ne (fun e => hii (rW_inj.1 e).2.1)]
          exact hx.2 i' (by have := Fin.val_ne_of_ne hii; omega))
    (fun i x x' ⟨i₀, h1, h2, h3⟩ hs => by
      rw [sem_copyPair_zero hs]
      refine ⟨i₀, fun i' hi' => ?_, fun i' hi' j' hj' => ?_, fun i' hi' hi'' => ?_⟩
      · rw [Function.update_of_ne (dW_ne_rW _ _ _ _), h1 i' hi']
      · rw [Function.update_of_ne (fun e => by have := (rW_inj.1 e).2.2; omega), h2 i' hi' j' hj']
      · by_cases hii : i' = i
        · subst hii
          rw [Function.update_self, h1 i' hi']
        · rw [Function.update_of_ne (fun e => hii (rW_inj.1 e).2.1)]
          exact h3 i' hi' (by have := Fin.val_ne_of_ne hii; omega))
    (fun i x x' hx hs => by
      have hf := sem_copyPair_frame hs
      refine ⟨i, fun i' hi' => ?_, fun i' hi' j' hj' => ?_, fun i' hi' hi'' => ?_⟩
      · rw [hf _ (dW_ne_rW _ _ _ _) (fun e => hi' (dW_inj.1 e)), hx.1.1]
      · rw [hf _ (fun e => by have := (rW_inj.1 e).2.2; omega) (rW_ne_dW _ _ _ _),
          hx.1.2 i' j' hj']
      · rw [hf _ (fun e => hi' (rW_inj.1 e).2.1) (rW_ne_dW _ _ _ _)]
        exact hx.2 i' (by have := Fin.val_ne_of_ne hi'; omega))
    y y' ⟨⟨hd, hr⟩, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ h
  obtain ⟨i₀, h1, h2, h3⟩ := key
  refine ⟨i₀, h1, fun i hi j' hj' => ?_⟩
  by_cases hjj : j' = j
  · subst hjj
    exact h3 i hi i.isLt
  · exact h2 i hi j' (by have := Fin.val_ne_of_ne hjj; omega)

/-- **The first phase with one fault, from a repeated word**: every copy holds `c` outside
one bit `i₀`. -/
theorem sem_ecBA_one {c : F2} {y y' : ECQ2 → F2} (h : Sem ecBA 1 y y')
    (hd : ∀ i, y (dq i) = c) : ∃ i₀, ∀ i, i ≠ i₀ → ∀ j, y' (rW 1 i j) = c := by
  have key := hoare_flatMap1
    (C := fun n x => (∀ i, x (dq i) = c) ∧ ∀ i (j : Fin 7), j.val < n → x (rW 1 i j) = c)
    (D := fun n x => ∃ i₀, (∀ i, i ≠ i₀ → x (dq i) = c) ∧
      ∀ i, i ≠ i₀ → ∀ j : Fin 7, j.val < n → x (rW 1 i j) = c)
    (fun x hx => ⟨0, fun i _ => hx.1 i, fun i _ => hx.2 i⟩) copyL
    (fun j x x' hx hs => by
      obtain ⟨h1, h2⟩ := sem_copyL_zero hs
      refine ⟨fun i => ?_, fun i j' hj' => ?_⟩
      · rw [h1 _ fun _ => dW_ne_rW _ _ _ _, hx.1]
      · by_cases hjj : j' = j
        · subst hjj
          rw [h2, hx.1]
        · rw [h1 _ fun i' e => hjj (rW_inj.1 e).2.2]
          exact hx.2 i j' (by have := Fin.val_ne_of_ne hjj; omega))
    (fun j x x' ⟨i₀, hx1, hx2⟩ hs => by
      obtain ⟨h1, h2⟩ := sem_copyL_zero hs
      refine ⟨i₀, fun i hi => ?_, fun i hi j' hj' => ?_⟩
      · rw [h1 _ fun _ => dW_ne_rW _ _ _ _, hx1 i hi]
      · by_cases hjj : j' = j
        · subst hjj
          rw [h2, hx1 i hi]
        · rw [h1 _ fun i' e => hjj (rW_inj.1 e).2.2]
          exact hx2 i hi j' (by have := Fin.val_ne_of_ne hjj; omega))
    (fun j x x' hx hs => sem_copyL_one hs hx.1 hx.2)
    y y' ⟨hd, fun _ j hj => absurd hj (Nat.not_lt_zero _)⟩ h
  obtain ⟨i₀, -, h2⟩ := key
  exact ⟨i₀, fun i hi j => h2 i hi j j.isLt⟩

/-- **The second phase with one fault, from a repeated word with repeated copies**: all data
bits but one are `c`. -/
theorem sem_ecBB_one {c : F2} {y y' : ECQ2 → F2} (h : Sem ecBB 1 y y')
    (hd : ∀ j, y (dq j) = c) (hr : ∀ i j, y (rW 1 i j) = c) :
    ∃ j₀, ∀ j, j ≠ j₀ → y' (dq j) = c := by
  have key := hoare_flatMap1
    (C := fun n x => (∀ j, x (dq j) = c) ∧ ∀ i (j : Fin 7), n ≤ j.val → x (rW 1 i j) = c)
    (D := fun n x => (∃ j₀, ∀ j, j ≠ j₀ → x (dq j) = c) ∧
      ∀ i (j : Fin 7), n ≤ j.val → x (rW 1 i j) = c)
    (fun x hx => ⟨⟨0, fun j _ => hx.1 j⟩, hx.2⟩) _
    (fun j x x' hx hs => by
      rw [sem_majPair_zero hs]
      refine ⟨fun j' => ?_, fun i j' hj' => ?_⟩
      · by_cases hjj : j' = j
        · subst hjj
          rw [Function.update_self, show (fun i => x (rW 1 i j')) = fun _ => c from
            funext fun i => hx.2 i j' le_rfl, maj7_const]
        · rw [Function.update_of_ne (fun e => hjj (dW_inj.1 e)), hx.1]
      · rw [Function.update_of_ne (rW_ne_dW _ _ _ _), hx.2 i j' (by omega)])
    (fun j x x' ⟨⟨j₀, hx1⟩, hx2⟩ hs => by
      rw [sem_majPair_zero hs]
      refine ⟨⟨j₀, fun j' hj' => ?_⟩, fun i j' hj' => ?_⟩
      · by_cases hjj : j' = j
        · subst hjj
          rw [Function.update_self, show (fun i => x (rW 1 i j')) = fun _ => c from
            funext fun i => hx2 i j' le_rfl, maj7_const]
        · rw [Function.update_of_ne (fun e => hjj (dW_inj.1 e)), hx1 j' hj']
      · rw [Function.update_of_ne (rW_ne_dW _ _ _ _), hx2 i j' (by omega)])
    (fun j x x' hx hs => by
      have hf := sem_majPair_frame hs
      refine ⟨⟨j, fun j' hj' => ?_⟩, fun i j' hj' => ?_⟩
      · rw [hf _ (fun e => hj' (dW_inj.1 e)) fun _ => dW_ne_rW _ _ _ _, hx.1]
      · rw [hf _ (rW_ne_dW _ _ _ _) fun i' e => by have := (rW_inj.1 e).2.2; omega,
          hx.2 i j' (by omega)])
    y y' ⟨hd, fun i j _ => hr i j⟩ h
  exact key.1

/-! ### A round and two rounds -/

/-- **A round without fault** writes the majority of the data bits into every data bit. -/
theorem sem_ecB1_zero {y y' : ECQ2 → F2} (h : Sem ecB1 0 y y') :
    ∀ j, y' (dq j) = maj7 (dat y) := by
  rw [ecB1_eq] at h
  obtain ⟨b₁, b₂, hb, z, h₁, h₂⟩ := sem_append h
  obtain ⟨rfl, rfl⟩ : b₁ = 0 ∧ b₂ = 0 := by omega
  intro j
  rw [(sem_ecBB_zero h₂).2 j]
  exact congrArg maj7 (funext fun i => (sem_ecBA_zero h₁).2 i j)

/-- **A round with one fault, from a repeated word**: all data bits but one end equal to the
repeated bit. -/
theorem sem_ecB1_one {c : F2} {y y' : ECQ2 → F2} (h : Sem ecB1 1 y y')
    (hd : ∀ i, y (dq i) = c) : ∃ j₀, ∀ j, j ≠ j₀ → y' (dq j) = c := by
  rw [ecB1_eq] at h
  obtain ⟨b₁, b₂, hb, z, h₁, h₂⟩ := sem_append h
  rcases Nat.lt_or_ge b₁ 1 with hb₁ | hb₁
  · obtain rfl : b₁ = 0 := by omega
    obtain ⟨hA1, hA2⟩ := sem_ecBA_zero h₁
    exact sem_ecBB_one (sem_mono (by omega) h₂)
      (fun j => by rw [hA1 _ fun _ _ => dW_ne_rW _ _ _ _, hd]) fun i j => by rw [hA2, hd]
  · obtain ⟨rfl, rfl⟩ : b₁ = 1 ∧ b₂ = 0 := by omega
    obtain ⟨i₀, hi₀⟩ := sem_ecBA_one h₁ hd
    exact ⟨0, fun j _ => by
      rw [(sem_ecBB_zero h₂).2 j]
      exact maj7_eq_of_ne fun i hi => hi₀ i hi j⟩

/-- **The EC gadget of a block of bits without fault** writes the majority of the data bits into
every data bit. -/
theorem sem_ecB_zero {y y' : ECQ2 → F2} (h : Sem ecB 0 y y') :
    ∀ j, y' (dq j) = maj7 (dat y) := by
  obtain ⟨b₁, b₂, hb, z, h₁, h₂⟩ := sem_append (L₁ := ecB1) h
  obtain ⟨rfl, rfl⟩ : b₁ = 0 ∧ b₂ = 0 := by omega
  intro j
  rw [sem_ecB1_zero h₂ j, show dat z = fun _ => maj7 (dat y) from funext (sem_ecB1_zero h₁),
    maj7_const]

/-- **The EC gadget of a block of bits with one fault** ends within distance one of a repeated
word, and keeps the majority of a repeated word. -/
theorem sem_ecB_one {y y' : ECQ2 → F2} (h : Sem ecB 1 y y') :
    (∃ c j₀, ∀ j, j ≠ j₀ → y' (dq j) = c) ∧ ∀ c, (∀ i, y (dq i) = c) → maj7 (dat y') = c := by
  obtain ⟨b₁, b₂, hb, z, h₁, h₂⟩ := sem_append (L₁ := ecB1) h
  rcases Nat.lt_or_ge b₁ 1 with hb₁ | hb₁
  · obtain rfl : b₁ = 0 := by omega
    have hz : ∀ j, z (dq j) = maj7 (dat y) := sem_ecB1_zero h₁
    obtain ⟨j₀, hj₀⟩ := sem_ecB1_one (sem_mono (by omega) h₂) hz
    refine ⟨⟨_, j₀, hj₀⟩, fun c hc => ?_⟩
    rw [maj7_eq_of_ne (d := dat y') hj₀, show dat y = fun _ => c from funext hc, maj7_const]
  · obtain ⟨rfl, rfl⟩ : b₁ = 1 ∧ b₂ = 0 := by omega
    refine ⟨⟨_, 0, fun j _ => sem_ecB1_zero h₂ j⟩, fun c hc => ?_⟩
    obtain ⟨j₀, hj₀⟩ := sem_ecB1_one h₁ hc
    rw [show dat y' = fun _ => maj7 (dat z) from funext (sem_ecB1_zero h₂), maj7_const]
    exact maj7_eq_of_ne hj₀

/-! ### Runs of a chain of maps -/

section Chain

variable {W Eb : Type} [Fintype W] [DecidableEq W] [Fintype Eb] [DecidableEq Eb]

/-- A run followed by a transition of the ideal channel of a location. -/
theorem sem_append_ideal : ∀ {L : List (WLoc W)} {b : ℕ} {y z y' : W → F2} {k : WLoc W},
    Sem L b y z → (∃ a, k.fam.op a y' z ≠ 0) → Sem (L ++ [k]) b y y'
  | [], _, _, _, y', _, h, hk => (show _ = _ from h) ▸ Or.inl ⟨y', hk, rfl⟩
  | _ :: _, _, _, _, _, _, h, hk => by
    rcases h with ⟨u, hu, h⟩ | ⟨c, rfl, u, hu, h⟩
    · exact Or.inl ⟨u, hu, sem_append_ideal h hk⟩
    · exact Or.inr ⟨c, rfl, u, hu, sem_append_ideal h hk⟩

/-- A run followed by a faulty location. -/
theorem sem_append_fault : ∀ {L : List (WLoc W)} {b : ℕ} {y z y' : W → F2} {k : WLoc W},
    Sem L b y z → (∀ w ∉ k.supp, y' w = z w) → Sem (L ++ [k]) (b + 1) y y'
  | [], b, _, _, y', _, h, hk => (show _ = _ from h) ▸ Or.inr ⟨b, rfl, y', hk, rfl⟩
  | _ :: _, _, _, _, _, _, h, hk => by
    rcases h with ⟨u, hu, h⟩ | ⟨c, rfl, u, hu, h⟩
    · exact Or.inl ⟨u, hu, sem_append_fault h hk⟩
    · exact Or.inr ⟨c + 1, rfl, u, hu, sem_append_fault h hk⟩

omit [Fintype W] [DecidableEq W] [Fintype Eb] [DecidableEq Eb] in
/-- A nonzero entry of an operator acting on the wires `S` and their environments changes no
other wire. -/
theorem eq_of_isBlockLocal {M : Matrix ((W → F2) × (W → Eb)) ((W → F2) × (W → Eb)) ℂ}
    {S : Finset W} (hM : IsBlockLocal M S) {y y' : W → F2} {e e' : W → Eb}
    (h : M (y', e') (y, e) ≠ 0) : ∀ w ∉ S, y' w = y w := by
  intro w hw
  by_contra hne
  exact h (hM.1 (fun b => (y' b, e' b)) (fun b => (y b, e b))
    ⟨w, hw, fun e => hne (congrArg Prod.fst e)⟩)

omit [Fintype W] [DecidableEq W] [Fintype Eb] [DecidableEq Eb] in
/-- A nonzero entry of a coherently ideal location is a transition of its ideal channel. -/
theorem exists_ne_zero_of_cohIdealOn {G : KFam (W → F2)} {K : KFam ((W → F2) × (W → Eb))}
    (hK : KFam.CohIdealOn G K) (x : K.idx) {y y' : W → F2} {e e' : W → Eb}
    (h : K.op x (y', e') (y, e) ≠ 0) : ∃ a, G.op a y' y ≠ 0 := by
  obtain ⟨A, hA⟩ := hK x
  rw [hA, Matrix.sum_apply] at h
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [kroneckerMap_apply] at ha
  exact ⟨a, left_ne_zero_of_mul ha⟩

/-- **A nonzero entry of a chain of maps is a run of its locations**, with at most as many
faults as faulty locations: the faulty locations act on their wires and their environments,
the others are coherently ideal. -/
theorem sem_of_chain (Ls : List (WLoc W)) (f : ℕ → KFam ((W → F2) × (W → Eb))) (a0 : ℕ)
    (F : Finset ℕ)
    (hloc : ∀ l (hl : l < Ls.length), ∀ x, IsBlockLocal ((f (a0 + l)).op x) Ls[l].supp)
    (hid : ∀ l (hl : l < Ls.length), l ∉ F → KFam.CohIdealOn Ls[l].fam (f (a0 + l))) :
    ∀ m ≤ Ls.length, ∀ (p : (KFam.chain f a0 m).idx) (y y' : W → F2) (e e' : W → Eb),
      (KFam.chain f a0 m).op p (y', e') (y, e) ≠ 0 →
        Sem (Ls.take m) (F.filter (· < m)).card y y'
  | 0, _, p, y, y', e, e', h => by
    change (1 : Matrix _ _ ℂ) (y', e') (y, e) ≠ 0 at h
    rw [List.take_zero]
    by_contra hne
    exact h (Matrix.one_apply_ne fun e => hne (congrArg Prod.fst e))
  | m + 1, hm, p, y, y', e, e', h => by
    change ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) (y', e') (y, e) ≠ 0 at h
    rw [Matrix.mul_apply] at h
    obtain ⟨⟨z, ez⟩, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have ih := sem_of_chain Ls f a0 F hloc hid m (by omega) p.1 y z e ez (right_ne_zero_of_mul hz)
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some]
    by_cases hmF : m ∈ F
    · have hc : (F.filter (· < m + 1)).card = (F.filter (· < m)).card + 1 := by
        rw [← Finset.card_insert_of_notMem (s := F.filter (· < m)) (a := m) (by simp)]
        congr 1
        ext l
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hl, hlm⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hlm with hlm | rfl
          · exact Or.inr ⟨hl, hlm⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨hl, hlm⟩)
          · exact ⟨hmF, Nat.lt_succ_self _⟩
          · exact ⟨hl, by omega⟩
      rw [hc]
      exact sem_append_fault ih
        (eq_of_isBlockLocal (hloc m (by omega) p.2) (left_ne_zero_of_mul hz))
    · have hc : F.filter (· < m + 1) = F.filter (· < m) := by
        ext l
        simp only [Finset.mem_filter]
        refine and_congr_right fun hl => ⟨fun hlm => ?_, fun hlm => by omega⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlm with hlm | rfl
        · exact hlm
        · exact absurd hl hmF
      rw [hc]
      exact sem_append_ideal ih
        (exists_ne_zero_of_cohIdealOn (hid m (by omega) hmF) p.2 (left_ne_zero_of_mul hz))

end Chain

/-! ### The decoder of a block of a bit -/

/-- The syndrome of a word of seven bits under the repetition code. -/
def syn7 (d : Fin 7 → F2) : Fin 6 → F2 := fun i => d i.succ + d 0

/-- A repeated word has syndrome weight `0`. -/
theorem repWt_syn7_const (c : F2) : repWt (syn7 fun _ => c) = 0 := by
  have h : syn7 (fun _ => c) = 0 := funext fun _ => CharTwo.add_self_eq_zero c
  simp [repWt, h]

/-- A word differing from a repeated word in at most one bit has syndrome weight at most `1`. -/
theorem repWt_syn7_le_one {d : Fin 7 → F2} {c : F2} {j₀ : Fin 7}
    (h : ∀ j, j ≠ j₀ → d j = c) : repWt (syn7 d) ≤ 1 := by
  have hd : d = Function.update (fun _ => c) j₀ (d j₀) := by
    funext i
    by_cases hi : i = j₀
    · subst hi
      simp
    · simp [hi, h i hi]
  have key : ∀ (j₀ : Fin 7) (x c : F2), repWt (syn7 (Function.update (fun _ => c) j₀ x)) ≤ 1 := by
    decide
  rw [hd]
  exact key _ _ _

/-- A word of syndrome weight `0` is a repeated word. -/
theorem eq_of_repWt_syn7 {d : Fin 7 → F2} (h : repWt (syn7 d) ≤ 0) : ∀ i, d i = d 0 := by
  have h6 : hammingNorm (syn7 d) ≤ 6 := by
    simpa using hammingNorm_le_card_fintype (x := syn7 d)
  have h0 : hammingNorm (syn7 d) = 0 := by
    unfold repWt at h
    omega
  rw [hammingNorm_eq_zero] at h0
  intro i
  refine Fin.cases rfl (fun k => ?_) i
  exact CharTwo.add_eq_zero.1 (congrFun h0 k)

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The \*-decoder of a block of a bit with environments**: a nonzero entry decodes a
configuration into the majority and the syndrome of its data bits. -/
theorem decode_of_ne_zero (e₀ : ECQ2 → Eb) {x : F2 × (MRb × (ECQ2 → Eb))}
    {z : (ECQ2 → F2) × (ECQ2 → Eb)}
    (h : ((mfCode.code true).envExt (ECQ2 → Eb) e₀).D x z ≠ 0) :
    x.1 = maj7 (dat z.1) ∧ synE.symm x.2.1.1 = syn7 (dat z.1) := by
  obtain ⟨l, ⟨⟨σ, w⟩, e⟩⟩ := x
  obtain ⟨y, e'⟩ := z
  simp only [BlockCode.envExt, mfCode, mfCodeOf, BlockCode.reindexY_D, ↓reduceIte, repCode,
    BlockCode.ofDecoding_D, repEq,
    Equiv.coe_trans, Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.coe_ofBijective,
    submatrix_submatrix, CompTriple.comp_eq, submatrix_apply, Equiv.prodAssoc_symm_apply, id_eq,
    kroneckerMap_apply, Matrix.one_apply, Function.comp_apply, mul_ite, mul_one, mul_zero, ne_eq,
    ite_eq_right_iff, one_ne_zero, imp_false, not_imp, Decidable.not_not] at h
  obtain ⟨-, -, h⟩ := h
  simp only [Prod.map, Prod.mk.injEq, repMap, id] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, by rw [Equiv.symm_apply_apply]; rfl⟩

/-- **The filter of a block of a bit with environments** keeps the syndromes of weight at most
`r`. -/
theorem one_kronecker_filt_ecB (e₀ : ECQ2 → Eb) (r : ℕ) :
    (1 : Matrix F2 F2 ℂ) ⊗ₖ ((mfCode.code true).envExt (ECQ2 → Eb) e₀).filt r =
      diagonal fun x => if repWt (synE.symm x.2.1.1) ≤ r then 1 else 0 := by
  ext ⟨l, ⟨⟨σ, w⟩, e⟩⟩ ⟨l', ⟨⟨σ', w'⟩, e'⟩⟩
  simp [BlockCode.envExt, mfCode, mfCodeOf, BlockCode.reindexY_filt, repCode,
    BlockCode.ofDecoding_filt, Matrix.one_apply, diagonal_apply]
  split_ifs <;> simp_all

/-- A nonzero entry of `A N B†` comes from nonzero entries of `A`, `N` and `B`. -/
theorem exists_of_mul_conjTranspose_ne_zero {X Y : Type} [Fintype X] {A B : Matrix Y X ℂ}
    {N : Matrix X X ℂ} {x x' : Y} (h : (A * N * Bᴴ) x x' ≠ 0) :
    ∃ z z', A x z ≠ 0 ∧ N z z' ≠ 0 ∧ B x' z' ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨z', -, hz'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul hz'
  rw [Matrix.mul_apply] at h1
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  refine ⟨z, z', left_ne_zero_of_mul hz, right_ne_zero_of_mul hz, fun h0 => ?_⟩
  exact right_ne_zero_of_mul hz' (by rw [conjTranspose_apply, h0, star_zero])

/-- **An operator that keeps the first factor of a basis state is diagonal in it**: it is
`∑ₗ |l⟩⟨l| ⊗ A l`. -/
theorem exists_eq_sum_single_kronecker {Lb R : Type} [Fintype Lb] [DecidableEq Lb]
    (M : Matrix (Lb × R) (Lb × R) ℂ) (h : ∀ x x', x.1 ≠ x'.1 → M x x' = 0) :
    ∃ A : Lb → Matrix R R ℂ, M = ∑ l, Matrix.single l l 1 ⊗ₖ A l := by
  refine ⟨fun l => Matrix.of fun ρ ρ' => M (l, ρ) (l, ρ'), ?_⟩
  ext ⟨l, ρ⟩ ⟨l', ρ'⟩
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply, Matrix.single_apply, of_apply]
  by_cases hl : l = l'
  · subst hl
    simp
  · rw [h _ _ hl]
    refine (Finset.sum_eq_zero fun l₀ _ => ?_).symm
    rw [ite_eq_right fun h' => hl (h'.1.symm.trans h'.2), zero_mul]

/-- The EC gadget of a block of bits has `224` locations. -/
theorem ecB_length : ecB.length = 224 := by
  simp [ecB, ecB1, List.length_flatMap]

set_option maxRecDepth 8000 in
/-- **The EC gadget of a block of bits satisfies the ECRP, and the ECCP up to operators
diagonal in the encoded bit, with at most one fault** (Gottesman, Section 15.3.1,
Definitions 10.10, 10.11). -/
theorem isECd_ecB (W : Type) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : ECQ2 → Eb)
    (f : ℕ → KFam ((ECQ2 → F2) × (ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ)
    (hloc : ∀ l < (mfGad W).N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).ec true l).supp)
    (hid : ∀ l < (mfGad W).N, l ∉ F → KFam.CohIdealOn ((mfGad W).ec true l).fam (f (a0 + l)))
    (p : (KFam.chain f a0 (mfGad W).N).idx) :
    ((mfCode.code true).envExt (ECQ2 → Eb) e₀).IsECd 1
      ((KFam.chain f a0 (mfGad W).N).op p) F.card := by
  set Q := (mfCode.code true).envExt (ECQ2 → Eb) e₀
  set M := (KFam.chain f a0 (mfGad W).N).op p
  -- the locations of the chain: the EC gadget, then idle locations on no wire
  set Ls := ecB ++ List.replicate ((mfGad W).N - ecB.length) (WLoc.idle ∅)
  have hN : ecB.length ≤ (mfGad W).N := le_max_right _ _
  have hlen : Ls.length = (mfGad W).N := by
    simp only [Ls, List.length_append, List.length_replicate]
    omega
  have hget : ∀ l (hl : l < Ls.length), Ls[l] = (mfGad W).ec true l := by
    intro l hl
    change Ls[l] = ecB.getD l (WLoc.idle ∅)
    by_cases hl' : l < ecB.length
    · rw [List.getElem_append_left hl', List.getD_eq_getElem _ _ hl']
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        List.getD_eq_default _ _ (by omega)]
  -- a nonzero entry of the chain is a run of the EC gadget with at most `#F` faults
  have hrun : ∀ y y' e e', M (y', e') (y, e) ≠ 0 → ∃ b ≤ F.card, Sem ecB b y y' := by
    intro y y' e e' h
    have hs := sem_of_chain Ls f a0 F
      (fun l hl x => by rw [hget l hl]; exact hloc l (hlen ▸ hl) x)
      (fun l hl hlF => by rw [hget l hl]; exact hid l (hlen ▸ hl) hlF) _ hlen.ge p y y' e e' h
    rw [List.take_of_length_le hlen.le] at hs
    obtain ⟨b₁, b₂, hb, z, h₁, h₂⟩ := sem_append hs
    have hz : y' = z := funext fun w => sem_frame h₂ w fun k hk => by
      rw [List.eq_of_mem_replicate hk]
      exact Finset.notMem_empty w
    subst hz
    exact ⟨b₁, (Nat.le_add_right b₁ b₂).trans (hb ▸ Finset.card_filter_le _ _), h₁⟩
  -- the decoded entries
  have hent : ∀ x x', (Q.D * M * Q.Dᴴ) x x' ≠ 0 → ∃ y y', ∃ b ≤ F.card, Sem ecB b y y' ∧
      x.1 = maj7 (dat y') ∧ synE.symm x.2.1.1 = syn7 (dat y') ∧ x'.1 = maj7 (dat y) ∧
      synE.symm x'.2.1.1 = syn7 (dat y) := by
    intro x x' h
    obtain ⟨z, z', h1, h2, h3⟩ := exists_of_mul_conjTranspose_ne_zero h
    obtain ⟨b, hb, hs⟩ := hrun z'.1 z.1 z'.2 z.2 h2
    obtain ⟨d1, d2⟩ := decode_of_ne_zero e₀ h1
    obtain ⟨d3, d4⟩ := decode_of_ne_zero e₀ h3
    exact ⟨z'.1, z.1, b, hb, hs, d1, d2, d3, d4⟩
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · -- ECRP
    rw [one_kronecker_filt_ecB]
    ext x x'
    rw [diagonal_mul]
    by_cases h0 : (Q.D * M * Q.Dᴴ) x x' = 0
    · rw [h0, mul_zero]
    · obtain ⟨y, y', b, hb, hsem, -, hx2, -, -⟩ := hent x x' h0
      rw [ite_eq_left (?_ : repWt (synE.symm x.2.1.1) ≤ F.card), one_mul]
      rw [hx2]
      rcases Nat.lt_or_ge b 1 with hb1 | hb1
      · obtain rfl : b = 0 := by omega
        rw [show dat y' = fun _ => maj7 (dat y) from funext (sem_ecB_zero hsem),
          repWt_syn7_const]
        exact Nat.zero_le _
      · obtain rfl : b = 1 := by omega
        obtain ⟨c, j₀, hj₀⟩ := (sem_ecB_one hsem).1
        exact (repWt_syn7_le_one (d := dat y') hj₀).trans (by omega)
  · -- ECCP up to operators diagonal in the encoded bit
    refine exists_eq_sum_single_kronecker _ fun x x' hne => ?_
    rw [one_kronecker_filt_ecB, mul_diagonal]
    by_contra h0
    obtain ⟨y, y', b, hb, hsem, hx1, -, hx1', hx2'⟩ := hent x x' (left_ne_zero_of_mul h0)
    have hr' : repWt (syn7 (dat y)) ≤ r := by
      rw [← hx2']
      by_contra hc
      exact right_ne_zero_of_mul h0 (ite_eq_right hc)
    apply hne
    rw [hx1, hx1']
    rcases Nat.lt_or_ge b 1 with hb1 | hb1
    · obtain rfl : b = 0 := by omega
      rw [show dat y' = fun _ => maj7 (dat y) from funext (sem_ecB_zero hsem), maj7_const]
    · obtain rfl : b = 1 := by omega
      have h0' := eq_of_repWt_syn7 (d := dat y) (hr'.trans (by omega))
      rw [(sem_ecB_one hsem).2 (dat y 0) h0']
      exact (maj7_eq_of_ne (i₀ := 0) fun i _ => h0' i).symm

end MFGad

end HilbertMB
