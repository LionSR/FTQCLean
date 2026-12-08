/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane

/-!
# The gadgets of the Steane simulation at the level of elementary locations

This file proves, in the X picture of `FTQCLean.FT.Tower.PauliCircuit`, what the elementary
circuits of `FTQCLean.FT.Tower.Steane` do: the encoder, the preparation gadget `P0` (and `P+`,
which is `P0` with all bases exchanged), the coupling gadget (Steane measurement and the halves
of Steane error correction), with their faults. The Z picture is the X picture of the dual
circuit, so nothing more is needed. All statements are about runs of concrete lists of
elementary locations.

## Main statements

* `CSSTower.run_pos`: a transversal program acts position by position.
* `CSSTower.run_enc`, `CSSTower.encOut_exact`: the fault-free encoder outputs a codeword: in the
  X picture of `|0̄⟩` a word of the simplex code, in the X picture of `|+̄⟩` a Hamming codeword
  whose logical value is the sum of three of its fresh bits.
* `CSSTower.run_pList`: the run of `P0`/`P+`, in terms of the encoder outputs and the faults of the
  comparisons.
* `CSSTower.p0_core_clean`, `CSSTower.p0_core_single`, `CSSTower.p0_run` (**PPP and PCP for
  `P0`**, `t = 1`): without fault the output of `P0`, with the frame estimated from its
  comparisons, is a simplex codeword and the comparison records are valid; with at most one fault
  (in any of its 76 locations) it decodes to `0`.
* `CSSTower.pplus_run_clean`: without fault the output of `P+` is a codeword of value the sum of
  nine of its fresh bits.
* `CSSTower.run_hList`: the run of a coupling gadget.
* `CSSTower.half_rec`, `CSSTower.half_add` (**ECRP and ECCP** for the two halves of Steane error
  correction, `t = 1`), `CSSTower.gad_measZ`, `CSSTower.gad_measX` (**MCP** and the logical `X`
  measurement): without fault the decoded value is kept (and a syndrome half outputs a codeword);
  with one fault a codeword input stays within one error of its value.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.13, 10.14 (PPP, PCP), Section 12.3, Figure 13.3, Section 14.5.
-/

open Finset

namespace CSSTower

/-! ### Locality of the runs -/

section Generic

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem step_v_of_notMem {b : Bool} {l : L} {op : Op Q} {f : PF} {w : Bool} {s : PSt Q L}
    {u : Q} (hu : u ∉ op.supp) : (step b l op f w s).v u = s.v u := by
  cases op with
  | cnot a c h =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    cases b <;> simp [step, hu.1, hu.2]
  | _ =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
    cases b <;> simp [step, hu]

theorem step_r_of_ne {b : Bool} {l : L} {op : Op Q} {f : PF} {w : Bool} {s : PSt Q L}
    {l' : L} (h : l' ≠ l) : (step b l op f w s).r l' = s.r l' := by
  cases op <;> cases b <;> simp [step, h]

theorem step_v_congr {b : Bool} {l : L} {op : Op Q} {f : PF} {w : Bool} {s s' : PSt Q L}
    (h : ∀ u ∈ op.supp, s.v u = s'.v u) {u : Q} (hu : u ∈ op.supp) :
    (step b l op f w s).v u = (step b l op f w s').v u := by
  cases op with
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h hu
    rcases hu with rfl | rfl <;> cases b <;> simp [step, Function.update_apply, h.1, h.2]
  | _ =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h hu
    subst hu
    cases b <;> simp [step, h]

theorem step_r_congr {b : Bool} {l : L} {op : Op Q} {f : PF} {w : Bool} {s s' : PSt Q L}
    (h : ∀ u ∈ op.supp, s.v u = s'.v u) (hr : s.r l = s'.r l) :
    (step b l op f w s).r l = (step b l op f w s').r l := by
  cases op with
  | meas q =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at h
    cases b <;> simp [step, h, hr]
  | _ => cases b <;> simp [step, hr]

variable {β : L → Bool} {F : L → PF} {ω : L → Bool}

theorem run_v_of_notMem {P : List (L × Op Q)} {u : Q} (h : ∀ x ∈ P, u ∉ x.2.supp)
    (s : PSt Q L) : (run β P F ω s).v u = s.v u := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      step_v_of_notMem (h x List.mem_cons_self)]

theorem run_r_of_notMem {P : List (L × Op Q)} {l : L} (h : l ∉ P.map Prod.fst)
    (s : PSt Q L) : (run β P F ω s).r l = s.r l := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [run_cons, ih h.2, step_r_of_ne h.1]

end Generic

/-! ### Transversal programs -/

section Pos

variable {B L : Type} [DecidableEq B] [DecidableEq L] {β : L → Bool} {F : L → PF}
  {ω : L → Bool}

/-- **A transversal program acts position by position**: the location at position `i` acts on
the qubits at position `i` only. -/
theorem run_pos (lab : Fin 7 → L) (hlab : Function.Injective lab) (mk : Fin 7 → Op (B × Fin 7))
    (hsupp : ∀ i, ∀ u ∈ (mk i).supp, u.2 = i) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ s : PSt (B × Fin 7) L,
      (∀ u, (run β (is.map fun i => (lab i, mk i)) F ω s).v u =
        if u.2 ∈ is then (step (β (lab u.2)) (lab u.2) (mk u.2) (F (lab u.2)) (ω (lab u.2)) s).v u
        else s.v u) ∧
      (∀ i ∈ is, (run β (is.map fun i => (lab i, mk i)) F ω s).r (lab i) =
        (step (β (lab i)) (lab i) (mk i) (F (lab i)) (ω (lab i)) s).r (lab i)) ∧
      ∀ l, (∀ i ∈ is, l ≠ lab i) → (run β (is.map fun i => (lab i, mk i)) F ω s).r l = s.r l
  | [], _, s => ⟨fun _ => by simp, fun _ h => by simp at h, fun _ _ => rfl⟩
  | i :: is, hnd, s => by
    rw [List.nodup_cons] at hnd
    set s₁ := step (β (lab i)) (lab i) (mk i) (F (lab i)) (ω (lab i)) s with hs₁
    obtain ⟨ih1, ih2, ih3⟩ := run_pos lab hlab mk hsupp is hnd.2 s₁
    have hoff : ∀ u, u.2 ≠ i → s₁.v u = s.v u := fun u hu =>
      step_v_of_notMem fun hm => hu (hsupp i u hm)
    have hagree : ∀ j, j ≠ i → ∀ u ∈ (mk j).supp, s₁.v u = s.v u := fun j hj u hu =>
      hoff u (by rw [hsupp j u hu]; exact hj)
    simp only [List.map_cons, run_cons]
    refine ⟨fun u => ?_, fun j hj => ?_, fun l hl => ?_⟩
    · rw [ih1 u]
      by_cases hu : u.2 ∈ is
      · have hne : u.2 ≠ i := fun h => hnd.1 (h ▸ hu)
        simp only [hu, ↓reduceIte, List.mem_cons, or_true]
        by_cases hus : u ∈ (mk u.2).supp
        · exact step_v_congr (hagree u.2 hne) hus
        · rw [step_v_of_notMem hus, step_v_of_notMem hus, hoff u hne]
      · rw [ite_eq_right hu]
        by_cases hui : u.2 = i
        · rw [ite_eq_left (List.mem_cons.mpr (Or.inl hui))]
          obtain ⟨b', j⟩ := u
          simp only at hui
          subst hui
          rfl
        · rw [ite_eq_right (by simp [hui, hu]), hoff u hui]
    · rcases List.mem_cons.mp hj with rfl | hj
      · rw [ih3 (lab j) fun i' hi' he => hnd.1 (hlab he ▸ hi')]
      · have hne : j ≠ i := fun h => hnd.1 (h ▸ hj)
        rw [ih2 j hj]
        refine step_r_congr (hagree j hne) ?_
        exact step_r_of_ne fun he => hne (hlab he)
    · rw [ih3 l fun i' hi' => hl i' (List.mem_cons_of_mem _ hi')]
      exact step_r_of_ne (hl i List.mem_cons_self)

theorem run_tcnot (b : Bool) (a c : B) (hac : a ≠ c) (lab : Fin 7 → L)
    (hlab : Function.Injective lab) (hβ : ∀ i, β (lab i) = b) (s : PSt (B × Fin 7) L) :
    let s' := run β ((List.finRange 7).map fun i =>
      (lab i, .cnot (a, i) (c, i) fun h => hac (congrArg Prod.fst h))) F ω s
    (∀ i, s'.v (a, i) = s.v (a, i) + (if b then s.v (c, i) else 0) + (F (lab i)).1.1) ∧
    (∀ i, s'.v (c, i) = s.v (c, i) + (if b then 0 else s.v (a, i)) + (F (lab i)).1.2) ∧
    (∀ u, u.1 ≠ a → u.1 ≠ c → s'.v u = s.v u) ∧ s'.r = s.r := by
  obtain ⟨h1, h2, h3⟩ := run_pos (β := β) (F := F) (ω := ω) lab hlab
    (fun i => .cnot (a, i) (c, i) fun h => hac (congrArg Prod.fst h))
    (fun i u hu => by
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl <;> rfl) _ (List.nodup_finRange 7) s
  refine ⟨fun i => ?_, fun i => ?_, fun u ha hc => ?_, ?_⟩
  · rw [h1]
    simp only [List.mem_finRange, ↓reduceIte, hβ]
    cases b <;> simp [step, hac]
  · rw [h1]
    simp only [List.mem_finRange, ↓reduceIte, hβ]
    cases b <;> simp [step]
  · rw [h1]
    simp only [List.mem_finRange, ↓reduceIte]
    refine step_v_of_notMem ?_
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨fun h => ha (congrArg Prod.fst h), fun h => hc (congrArg Prod.fst h)⟩
  · funext l
    by_cases hl : ∃ i, l = lab i
    · obtain ⟨i, rfl⟩ := hl
      rw [h2 i (List.mem_finRange i), hβ]
      cases b <;> rfl
    · simp only [not_exists] at hl
      exact h3 l fun i _ => hl i

theorem run_tmeas (b : Bool) (a : B) (lab : Fin 7 → L) (hlab : Function.Injective lab)
    (hβ : ∀ i, β (lab i) = b) (s : PSt (B × Fin 7) L) :
    let s' := run β ((List.finRange 7).map fun i => (lab i, .meas (a, i))) F ω s
    (∀ i, s'.v (a, i) = s.v (a, i) + (if b then ω (lab i) else 0) + (F (lab i)).1.1) ∧
    (∀ u, u.1 ≠ a → s'.v u = s.v u) ∧
    (∀ i, s'.r (lab i) = if b then s.r (lab i) else s.v (a, i) + (F (lab i)).2) ∧
    ∀ l, (∀ i, l ≠ lab i) → s'.r l = s.r l := by
  obtain ⟨h1, h2, h3⟩ := run_pos (β := β) (F := F) (ω := ω) lab hlab (fun i => .meas (a, i))
    (fun i u hu => by
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
      rw [hu]) _ (List.nodup_finRange 7) s
  refine ⟨fun i => ?_, fun u ha => ?_, fun i => ?_, fun l hl => h3 l fun i _ => hl i⟩
  · rw [h1]
    simp only [List.mem_finRange, ↓reduceIte, hβ]
    cases b <;> simp [step]
  · rw [h1]
    simp only [List.mem_finRange, ↓reduceIte]
    refine step_v_of_notMem ?_
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false]
    exact fun h => ha (congrArg Prod.fst h)
  · rw [h2 i (List.mem_finRange i), hβ]
    cases b <;> simp [step]

theorem run_twait (a : B) (lab : Fin 7 → L) (hlab : Function.Injective lab)
    (s : PSt (B × Fin 7) L) :
    let s' := run β ((List.finRange 7).map fun i => (lab i, .wait (a, i))) F ω s
    (∀ i, s'.v (a, i) = s.v (a, i) + (F (lab i)).1.1) ∧ (∀ u, u.1 ≠ a → s'.v u = s.v u) ∧
      s'.r = s.r := by
  obtain ⟨h1, h2, h3⟩ := run_pos (β := β) (F := F) (ω := ω) lab hlab (fun i => .wait (a, i))
    (fun i u hu => by
      simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hu
      rw [hu]) _ (List.nodup_finRange 7) s
  refine ⟨fun i => ?_, fun u ha => ?_, ?_⟩
  · rw [h1]
    simp [step]
  · rw [h1]
    simp only [List.mem_finRange, ↓reduceIte]
    refine step_v_of_notMem ?_
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false]
    exact fun h => ha (congrArg Prod.fst h)
  · funext l
    by_cases hl : ∃ i, l = lab i
    · obtain ⟨i, rfl⟩ := hl
      rw [h2 i (List.mem_finRange i)]
      rfl
    · simp only [not_exists] at hl
      exact h3 l fun i _ => hl i

end Pos

section Waits

variable {Q L L' : Type} [DecidableEq Q] [DecidableEq L] {β : L → Bool} {F : L → PF}
  {ω : L → Bool}

/-- Waits on one qubit change nothing else. -/
theorem run_waits (u₀ : Q) (lab : L' → L) (gs : List L') (s : PSt Q L) :
    (∀ u, u ≠ u₀ → (run β (gs.map fun g => (lab g, .wait u₀)) F ω s).v u = s.v u) ∧
      (run β (gs.map fun g => (lab g, .wait u₀)) F ω s).r = s.r := by
  induction gs generalizing s with
  | nil => exact ⟨fun _ _ => rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨ih1, ih2⟩ := ih (step (β (lab g)) (lab g) (.wait u₀) (F (lab g)) (ω (lab g)) s)
    simp only [List.map_cons, run_cons]
    refine ⟨fun u hu => ?_, ?_⟩
    · rw [ih1 u hu]
      simp [step, hu]
    · rw [ih2]
      rfl

end Waits

/-! ### The encoder -/

/-- **The output of the fault-free encoder** in the X picture, from the fresh bits `w` of its
preparations: for `|0̄⟩` (`pol = false`) the simplex codeword of the sources `0`, `1`, `3`; for
`|+̄⟩` (`pol = true`, all bases exchanged) the Hamming codeword with information bits `2`, `4`,
`5`, `6`. -/
def encOut (pol : Bool) (w : Fin 7 → Bool) : W7 :=
  if pol then ![w 2 + w 4 + w 6, w 2 + w 5 + w 6, w 2, w 4 + w 5 + w 6, w 4, w 5, w 6]
  else ![w 0, w 1, w 0 + w 1, w 3, w 0 + w 3, w 1 + w 3, w 0 + w 1 + w 3]

/-- The logical value of the fault-free encoder output. -/
def encVal (pol : Bool) (w : Fin 7 → Bool) : Bool :=
  if pol then w 2 + w 4 + w 5 else 0

theorem encOut_exact (pol : Bool) (w : Fin 7 → Bool) : Exact (encOut pol w) (encVal pol w) := by
  cases pol <;> refine ⟨?_, ?_⟩
  · funext k
    fin_cases k <;> simp [encOut, syn] <;> grind
  · simp [encOut, encVal, par]
    grind
  · funext k
    fin_cases k <;> simp [encOut, syn] <;> grind
  · simp [encOut, encVal, par]
    grind

theorem encLabels_eq : encLabels = [Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inl 4,
    Sum.inl 5, Sum.inl 6, Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inr 3, Sum.inr 4, Sum.inr 5,
    Sum.inr 6, Sum.inr 7, Sum.inr 8] := by decide

section Map

variable {Q₁ Q₂ L : Type} [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq L]

/-- A location moved along an injective map of qubits. -/
def Op.map (ι : Q₁ → Q₂) (hι : Function.Injective ι) : Op Q₁ → Op Q₂
  | .prep q => .prep (ι q)
  | .cnot a b h => .cnot (ι a) (ι b) fun he => h (hι he)
  | .meas q => .meas (ι q)
  | .wait q => .wait (ι q)

/-- The state seen through an injective map of qubits. -/
def PSt.comap (ι : Q₁ → Q₂) (s : PSt Q₂ L) : PSt Q₁ L :=
  ⟨s.v ∘ ι, s.r⟩

theorem step_map (ι : Q₁ → Q₂) (hι : Function.Injective ι) (b : Bool) (l : L) (op : Op Q₁)
    (f : PF) (w : Bool) (s : PSt Q₂ L) :
    (step b l (op.map ι hι) f w s).comap ι = step b l op f w (s.comap ι) := by
  cases op <;> cases b <;>
    simp only [step, Op.map, PSt.comap, Bool.false_eq_true, ↓reduceIte, Function.comp_apply,
      Function.update_comp_eq_of_injective _ hι]

/-- **Localization**: a program moved along an injective map of qubits, seen through the map,
is the original program. -/
theorem run_map (ι : Q₁ → Q₂) (hι : Function.Injective ι) (β : L → Bool) (P : List (L × Op Q₁))
    (F : L → PF) (ω : L → Bool) (s : PSt Q₂ L) :
    (run β (P.map fun x => (x.1, x.2.map ι hι)) F ω s).comap ι = run β P F ω (s.comap ι) := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih => simp only [List.map_cons, run_cons, ih, step_map]

/-- A program without measurement does not change the record. -/
theorem run_r_of_noMeas (β : L → Bool) (P : List (L × Op Q₁)) (F : L → PF) (ω : L → Bool)
    (h : ∀ x ∈ P, ∀ q, x.2 ≠ .meas q) (s : PSt Q₁ L) : (run β P F ω s).r = s.r := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    obtain ⟨l, op⟩ := x
    cases op with
    | meas q => exact absurd rfl (h _ List.mem_cons_self q)
    | _ => cases β l <;> rfl

end Map

section Relabel

variable {Q L₁ L₂ : Type} [DecidableEq Q] [DecidableEq L₁] [DecidableEq L₂]

/-- The state with the record seen through a map of labels. -/
def PSt.relab (lab : L₁ → L₂) (s : PSt Q L₂) : PSt Q L₁ :=
  ⟨s.v, s.r ∘ lab⟩

theorem step_relab (lab : L₁ → L₂) (hlab : Function.Injective lab) (b : Bool) (l : L₁)
    (op : Op Q) (f : PF) (w : Bool) (s : PSt Q L₂) :
    (step b (lab l) op f w s).relab lab = step b l op f w (s.relab lab) := by
  cases op <;> cases b <;>
    simp only [step, PSt.relab, Bool.false_eq_true, ↓reduceIte,
      Function.update_comp_eq_of_injective _ hlab]

/-- **Relabelling**: a program with its labels moved along an injective map. -/
theorem run_relab (lab : L₁ → L₂) (hlab : Function.Injective lab) (β : L₂ → Bool)
    (P : List (L₁ × Op Q)) (F : L₂ → PF) (ω : L₂ → Bool) (s : PSt Q L₂) :
    (run β (P.map fun x => (lab x.1, x.2)) F ω s).relab lab =
      run (β ∘ lab) P (F ∘ lab) (ω ∘ lab) (s.relab lab) := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [List.map_cons, run_cons, ih, step_relab lab hlab, Function.comp_apply]

end Relabel

theorem false_add_bool (x : Bool) : false + x = x := by cases x <;> rfl

theorem true_add_bool (x : Bool) : true + x = !x := by cases x <;> rfl

section Enc

variable {B L : Type} [DecidableEq B] [DecidableEq L] {β : L → Bool} {F : L → PF}
  {ω : L → Bool}

/-- The locations of the encoder on its own block `Fin 7`. -/
def encOpL : EncLoc → Op (Fin 7)
  | Sum.inl i => .prep i
  | Sum.inr j => .cnot (src j) (tgt j) (src_ne_tgt j)

/-- The encoder on its own block with its own labels. -/
def encProgL : List (EncLoc × Op (Fin 7)) :=
  encLabels.map fun e => (e, encOpL e)

/-- **The fault-free encoder, locally.** -/
theorem run_encProgL (pol : Bool) (ω : EncLoc → Bool) (s : PSt (Fin 7) EncLoc) (i : Fin 7) :
    (run (fun e => pol + encBasis e) encProgL 0 ω s).v i =
      encOut pol (fun i => ω (Sum.inl i)) i := by
  cases pol <;>
    simp only [encProgL, encLabels_eq, List.map_cons, List.map_nil, run_cons, run_nil, encOpL,
      src, tgt, encBasis, step, Pi.zero_apply, false_add_bool, true_add_bool] <;>
    fin_cases i <;> simp [encOut]

/-- The program of the encoder of the copy `c` of `P0`. -/
def encList (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L) (c : Fin 3) :
    List (L × Op (B × Fin 7)) :=
  encLabels.map fun e => (lab (Sum.inl (c, e)), pOp blk hblk (Sum.inl (c, e)))

omit [DecidableEq B] in
theorem pair_injective (b : B) : Function.Injective fun i : Fin 7 => (b, i) :=
  fun _ _ h => (Prod.ext_iff.mp h).2

omit [DecidableEq B] [DecidableEq L] in
theorem encList_eq (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L)
    (c : Fin 3) : encList blk hblk lab c =
      (encProgL.map fun x => (lab (Sum.inl (c, x.1)), x.2)).map
        fun x => (x.1, x.2.map (fun i => (blk c, i)) (pair_injective (blk c))) := by
  simp only [encList, encProgL, List.map_map]
  congr 1
  funext e
  rcases e with i | j <;> rfl

/-- **The run of the encoder**: it changes only its block and no record, and without fault it
outputs `encOut`. -/
theorem run_enc (pol : Bool) (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L)
    (hlab : Function.Injective lab) (c : Fin 3)
    (hβ : ∀ e, β (lab (Sum.inl (c, e))) = pol + encBasis e) (s : PSt (B × Fin 7) L) :
    (∀ u, u.1 ≠ blk c → (run β (encList blk hblk lab c) F ω s).v u = s.v u) ∧
    (run β (encList blk hblk lab c) F ω s).r = s.r ∧
    ((∀ e, F (lab (Sum.inl (c, e))) = 0) → ∀ i,
      (run β (encList blk hblk lab c) F ω s).v (blk c, i) =
        encOut pol (fun i => ω (lab (Sum.inl (c, Sum.inl i)))) i) := by
  refine ⟨fun u hu => run_v_of_notMem (fun x hx => ?_) s, ?_, fun hF i => ?_⟩
  · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    rcases e with i | j
    · simp only [pOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false]
      intro h
      exact hu (congrArg Prod.fst h)
    · simp only [pOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨fun h => hu (congrArg Prod.fst h), fun h => hu (congrArg Prod.fst h)⟩
  · refine run_r_of_noMeas β _ F ω (fun x hx q => ?_) s
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    rcases e with i | j <;> simp [pOp]
  · have hlab' : Function.Injective fun e : EncLoc => lab (Sum.inl (c, e)) :=
      fun e e' h => by simpa using hlab h
    have h1 := congrArg (fun s' => s'.v i) (run_map (fun i => (blk c, i))
      (pair_injective (blk c)) β (encProgL.map fun x => (lab (Sum.inl (c, x.1)), x.2)) F ω s)
    have h2 := congrArg PSt.v (run_relab (fun e : EncLoc => lab (Sum.inl (c, e))) hlab' β
      encProgL F ω (s.comap fun i => (blk c, i)))
    simp only [PSt.comap, PSt.relab, Function.comp_apply] at h1 h2
    rw [encList_eq, h1, h2]
    have hβ' : (β ∘ fun e => lab (Sum.inl (c, e))) = fun e => pol + encBasis e :=
      funext fun e => hβ e
    have hF' : (F ∘ fun e => lab (Sum.inl (c, e))) = 0 := funext fun e => hF e
    rw [hβ', hF']
    exact run_encProgL pol _ _ i

end Enc

/-! ### The preparation gadget `P0` and `P+` -/

section P

variable {B L : Type} [DecidableEq B] [DecidableEq L] {β : L → Bool} {F : L → PF}
  {ω : L → Bool}

/-- The program of `P0` on the copies `blk`, with the labels `lab`. -/
def pList (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L) :
    List (L × Op (B × Fin 7)) :=
  pLabels.map fun p => (lab p, pOp blk hblk p)

/-- The transversal `CNOT` of the comparison `j` of `P0`. -/
def cmpC (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L) (j : Fin 2) :
    List (L × Op (B × Fin 7)) :=
  (List.finRange 7).map fun i => (lab (Sum.inr (j, false, i)),
    .cnot (blk 0, i) (blk j.succ, i) fun h => Fin.succ_ne_zero j (hblk (congrArg Prod.fst h)).symm)

/-- The transversal measurement of the comparison `j` of `P0`. -/
def cmpM (blk : Fin 3 → B) (lab : PLoc → L) (j : Fin 2) : List (L × Op (B × Fin 7)) :=
  (List.finRange 7).map fun i => (lab (Sum.inr (j, true, i)), .meas (blk j.succ, i))

omit [DecidableEq B] [DecidableEq L] in
theorem pList_eq (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L) :
    pList blk hblk lab = encList blk hblk lab 0 ++ encList blk hblk lab 1 ++
      encList blk hblk lab 2 ++ cmpC blk hblk lab 0 ++ cmpM blk lab 0 ++ cmpC blk hblk lab 1 ++
        cmpM blk lab 1 := by
  simp only [pList, pLabels, cmpLabels, encList, cmpC, cmpM, List.map_append, List.map_map,
    List.append_assoc]
  rfl

/-- The `X` fault on the copy `0` (the output) at the comparison `j`. -/
def fA (lab : PLoc → L) (F : L → PF) (j : Fin 2) : W7 :=
  fun i => (F (lab (Sum.inr (j, false, i)))).1.1

/-- The `X` fault on the compared copy at the comparison `j`. -/
def fT (lab : PLoc → L) (F : L → PF) (j : Fin 2) : W7 :=
  fun i => (F (lab (Sum.inr (j, false, i)))).1.2

/-- The flips of the records of the comparison `j`. -/
def fM (lab : PLoc → L) (F : L → PF) (j : Fin 2) : W7 :=
  fun i => (F (lab (Sum.inr (j, true, i)))).2

omit [DecidableEq L] in
theorem hβ_cmp {pol : Bool} {lab : PLoc → L} (hβ : ∀ p, β (lab p) = pol + p0Basis p)
    (j : Fin 2) (b : Bool) (i : Fin 7) : β (lab (Sum.inr (j, b, i))) = pol := by
  rw [hβ]
  exact add_zero pol

theorem run_cmpC (pol : Bool) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (lab : PLoc → L) (hlab : Function.Injective lab) (hβ : ∀ p, β (lab p) = pol + p0Basis p)
    (j : Fin 2) (s : PSt (B × Fin 7) L) :
    (∀ i, (run β (cmpC blk hblk lab j) F ω s).v (blk 0, i) =
      s.v (blk 0, i) + (if pol then s.v (blk j.succ, i) else 0) + fA lab F j i) ∧
    (∀ i, (run β (cmpC blk hblk lab j) F ω s).v (blk j.succ, i) =
      s.v (blk j.succ, i) + (if pol then 0 else s.v (blk 0, i)) + fT lab F j i) ∧
    (∀ u, u.1 ≠ blk 0 → u.1 ≠ blk j.succ → (run β (cmpC blk hblk lab j) F ω s).v u = s.v u) ∧
    (run β (cmpC blk hblk lab j) F ω s).r = s.r :=
  run_tcnot pol (blk 0) (blk j.succ) (fun h => Fin.succ_ne_zero j (hblk h).symm) _
    (fun i i' h => by simpa using hlab h) (fun i => hβ_cmp hβ j false i) s

theorem run_cmpM (pol : Bool) (blk : Fin 3 → B) (lab : PLoc → L)
    (hlab : Function.Injective lab) (hβ : ∀ p, β (lab p) = pol + p0Basis p) (j : Fin 2)
    (s : PSt (B × Fin 7) L) :
    (∀ u, u.1 ≠ blk j.succ → (run β (cmpM blk lab j) F ω s).v u = s.v u) ∧
    (∀ i, (run β (cmpM blk lab j) F ω s).r (lab (Sum.inr (j, true, i))) =
      if pol then s.r (lab (Sum.inr (j, true, i))) else s.v (blk j.succ, i) + fM lab F j i) ∧
    ∀ l, (∀ i, l ≠ lab (Sum.inr (j, true, i))) → (run β (cmpM blk lab j) F ω s).r l = s.r l := by
  obtain ⟨-, h2, h3, h4⟩ := run_tmeas (β := β) (F := F) (ω := ω) pol (blk j.succ)
    (fun i => lab (Sum.inr (j, true, i))) (fun i i' h => by simpa using hlab h)
    (fun i => hβ_cmp hβ j true i) s
  exact ⟨h2, h3, h4⟩

/-- **The run of `P0` (`pol = false`) and `P+` (`pol = true`)** in the X picture: in terms of the
outputs `a c` of the three encoders (which are `encOut` without fault) and the faults of the
comparisons: the output on the copy `0`, the comparison records (`P0` only), and nothing else
changes. -/
theorem run_pList (pol : Bool) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (lab : PLoc → L) (hlab : Function.Injective lab) (hβ : ∀ p, β (lab p) = pol + p0Basis p)
    (s : PSt (B × Fin 7) L) :
    ∃ a : Fin 3 → W7,
      (∀ c, (∀ e, F (lab (Sum.inl (c, e))) = 0) →
        a c = encOut pol fun i => ω (lab (Sum.inl (c, Sum.inl i)))) ∧
      (∀ i, (run β (pList blk hblk lab) F ω s).v (blk 0, i) =
        a 0 i + (if pol then a 1 i + a 2 i else 0) + fA lab F 0 i + fA lab F 1 i) ∧
      (∀ u, (∀ c, u.1 ≠ blk c) → (run β (pList blk hblk lab) F ω s).v u = s.v u) ∧
      (pol = false → ∀ i,
        (run β (pList blk hblk lab) F ω s).r (lab (Sum.inr (0, true, i))) =
          a 1 i + a 0 i + fT lab F 0 i + fM lab F 0 i ∧
        (run β (pList blk hblk lab) F ω s).r (lab (Sum.inr (1, true, i))) =
          a 2 i + a 0 i + fA lab F 0 i + fT lab F 1 i + fM lab F 1 i) ∧
      ∀ l, (∀ p, l ≠ lab p) → (run β (pList blk hblk lab) F ω s).r l = s.r l := by
  have hne : ∀ c c' : Fin 3, c ≠ c' → blk c ≠ blk c' := fun c c' h he => h (hblk he)
  have hβe : ∀ c e, β (lab (Sum.inl (c, e))) = pol + encBasis e := fun c e => hβ _
  have hlabC : ∀ j : Fin 2, Function.Injective fun i => lab (Sum.inr (j, false, i)) :=
    fun j i i' h => by simpa using hlab h
  have hlabM : ∀ j : Fin 2, Function.Injective fun i => lab (Sum.inr (j, true, i)) :=
    fun j i i' h => by simpa using hlab h
  rw [pList_eq]
  simp only [run_append]
  set s1 := run β (encList blk hblk lab 0) F ω s
  set s2 := run β (encList blk hblk lab 1) F ω s1
  set s3 := run β (encList blk hblk lab 2) F ω s2
  obtain ⟨e1, e1r, e1f⟩ := run_enc (F := F) (ω := ω) pol blk hblk lab hlab 0 (hβe 0) s
  obtain ⟨e2, e2r, e2f⟩ := run_enc (F := F) (ω := ω) pol blk hblk lab hlab 1 (hβe 1) s1
  obtain ⟨e3, e3r, e3f⟩ := run_enc (F := F) (ω := ω) pol blk hblk lab hlab 2 (hβe 2) s2
  refine ⟨![fun i => s1.v (blk 0, i), fun i => s2.v (blk 1, i), fun i => s3.v (blk 2, i)],
    fun c hc => ?_, ?_⟩
  · fin_cases c
    · funext i; exact e1f hc i
    · funext i; exact e2f hc i
    · funext i; exact e3f hc i
  have h30 : ∀ i, s3.v (blk 0, i) = s1.v (blk 0, i) := fun i => by
    rw [e3 _ (hne 0 2 (by decide)), e2 _ (hne 0 1 (by decide))]
  have h31 : ∀ i, s3.v (blk 1, i) = s2.v (blk 1, i) := fun i => e3 _ (hne 1 2 (by decide))
  have h3o : ∀ u, (∀ c, u.1 ≠ blk c) → s3.v u = s.v u := fun u hu => by
    rw [e3 u (hu 2), e2 u (hu 1), e1 u (hu 0)]
  have h3r : s3.r = s.r := by rw [e3r, e2r, e1r]
  obtain ⟨c1a, c1b, c1o, c1r⟩ := run_cmpC (F := F) (ω := ω) pol blk hblk lab hlab hβ 0 s3
  set s4 := run β (cmpC blk hblk lab 0) F ω s3
  obtain ⟨m1o, m1r, m1r'⟩ := run_cmpM (F := F) (ω := ω) pol blk lab hlab hβ 0 s4
  set s5 := run β (cmpM blk lab 0) F ω s4
  obtain ⟨c2a, c2b, c2o, c2r⟩ := run_cmpC (F := F) (ω := ω) pol blk hblk lab hlab hβ 1 s5
  set s6 := run β (cmpC blk hblk lab 1) F ω s5
  obtain ⟨m2o, m2r, m2r'⟩ := run_cmpM (F := F) (ω := ω) pol blk lab hlab hβ 1 s6
  set s7 := run β (cmpM blk lab 1) F ω s6
  have h1 : (0 : Fin 2).succ = 1 := rfl
  have h2 : (1 : Fin 2).succ = 2 := rfl
  rw [h1] at c1a c1b c1o m1o m1r
  rw [h2] at c2a c2b c2o m2o m2r
  have h50 : ∀ i, s5.v (blk 0, i) = s4.v (blk 0, i) := fun i => m1o _ (hne 0 1 (by decide))
  have h52 : ∀ i, s5.v (blk 2, i) = s3.v (blk 2, i) := fun i => by
    rw [m1o _ (hne 2 1 (by decide)), c1o _ (hne 2 0 (by decide)) (hne 2 1 (by decide))]
  have h60 : ∀ i, s7.v (blk 0, i) = s6.v (blk 0, i) := fun i => m2o _ (hne 0 2 (by decide))
  refine ⟨fun i => ?_, fun u hu => ?_, fun hpol i => ⟨?_, ?_⟩, fun l hl => ?_⟩
  · rw [h60, c2a, h50, c1a, h30, h52, h31]
    cases pol
    · simp
    · simp
      grind
  · rw [m2o u (hu 2), c2o u (hu 0) (hu 2), m1o u (hu 1), c1o u (hu 0) (hu 1), h3o u hu]
  · subst hpol
    rw [m2r' _ fun i' he => by simpa using hlab he, c2r, m1r i, c1b, h31, h30]
    simp
  · subst hpol
    rw [m2r i, c2b, h52, h50, c1a, h30]
    simp
    grind
  · rw [m2r' l fun i => hl _, c2r, m1r' l fun i => hl _, c1r, h3r]

end P

/-! ### PPP and PCP for `P0` (`t = 1`) -/

section Core

theorem sing_add (i : Fin 7) (x y : Bool) : sing i x + sing i y = sing i (x + y) := by
  funext j
  by_cases h : j = i <;> simp [sing, h]

theorem add_self_w7 (u : W7) : u + u = 0 := by
  funext j
  simp only [Pi.add_apply, Pi.zero_apply]
  grind

theorem exact_add_iff {u : W7} (hu : Exact u 0) (v : W7) : Exact (u + v) 0 ↔ Exact v 0 := by
  constructor
  · intro h
    have := hu.add h
    rwa [← add_assoc, add_self_w7, zero_add, add_zero] at this
  · intro h
    simpa using hu.add h

theorem p0est_def (ρ1 ρ2 : W7) :
    p0est ![ρ1, ρ2] = if Exact (ρ1 + ρ2) 0 then ldr ρ1 else 0 := rfl

theorem p0est_of_exact {ρ1 : W7} (h : Exact ρ1 0) (ρ2 : W7) : p0est ![ρ1, ρ2] = 0 := by
  rw [p0est_def]
  split_ifs
  · exact ldr_of_exact h
  · rfl

/-- Without fault, the comparisons of `P0` are valid and the estimated frame is zero. -/
theorem p0_core_clean {aA aB aC : W7} (hA : Exact aA 0) (hB : Exact aB 0) (hC : Exact aC 0) :
    Exact (aB + aA) 0 ∧ Exact (aC + aA) 0 ∧ p0est ![aB + aA, aC + aA] = 0 := by
  have h1 : Exact (aB + aA) 0 := by simpa using hB.add hA
  exact ⟨h1, by simpa using hC.add hA, p0est_of_exact h1 _⟩

/-- **`P0` with at most one fault decodes to `0`** (all seven cases of the position of the
fault: one of the three encoders, a comparison `CNOT`, a comparison measurement). -/
theorem p0_core_single {aA aB aC fA0 fT0 fM0 fA1 fT1 fM1 : W7}
    (h : (Exact aB 0 ∧ Exact aC 0 ∧ fA0 = 0 ∧ fT0 = 0 ∧ fM0 = 0 ∧ fA1 = 0 ∧ fT1 = 0 ∧ fM1 = 0) ∨
      (Exact aA 0 ∧ Exact aC 0 ∧ fA0 = 0 ∧ fT0 = 0 ∧ fM0 = 0 ∧ fA1 = 0 ∧ fT1 = 0 ∧ fM1 = 0) ∨
      (Exact aA 0 ∧ Exact aB 0 ∧ fA0 = 0 ∧ fT0 = 0 ∧ fM0 = 0 ∧ fA1 = 0 ∧ fT1 = 0 ∧ fM1 = 0) ∨
      (Exact aA 0 ∧ Exact aB 0 ∧ Exact aC 0 ∧ (∃ i x y, fA0 = sing i x ∧ fT0 = sing i y) ∧
        fM0 = 0 ∧ fA1 = 0 ∧ fT1 = 0 ∧ fM1 = 0) ∨
      (Exact aA 0 ∧ Exact aB 0 ∧ Exact aC 0 ∧ fA0 = 0 ∧ fT0 = 0 ∧ (∃ i z, fM0 = sing i z) ∧
        fA1 = 0 ∧ fT1 = 0 ∧ fM1 = 0) ∨
      (Exact aA 0 ∧ Exact aB 0 ∧ Exact aC 0 ∧ fA0 = 0 ∧ fT0 = 0 ∧ fM0 = 0 ∧
        (∃ i x y, fA1 = sing i x ∧ fT1 = sing i y) ∧ fM1 = 0) ∨
      (Exact aA 0 ∧ Exact aB 0 ∧ Exact aC 0 ∧ fA0 = 0 ∧ fT0 = 0 ∧ fM0 = 0 ∧ fA1 = 0 ∧
        fT1 = 0 ∧ ∃ i z, fM1 = sing i z)) :
    Near (aA + fA0 + fA1 + p0est ![aB + aA + fT0 + fM0, aC + aA + fA0 + fT1 + fM1]) 0 := by
  rcases h with ⟨hB, hC, rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨hA, hC, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨hA, hB, rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨hA, hB, hC, ⟨i, x, y, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ |
    ⟨hA, hB, hC, rfl, rfl, ⟨i, z, rfl⟩, rfl, rfl, rfl⟩ |
    ⟨hA, hB, hC, rfl, rfl, rfl, ⟨i, x, y, rfl, rfl⟩, rfl⟩ |
    ⟨hA, hB, hC, rfl, rfl, rfl, rfl, rfl, ⟨i, z, rfl⟩⟩ <;> simp only [add_zero]
  · -- the encoder of the output
    have hsum : Exact (aB + aA + (aC + aA)) 0 := by
      have := hB.add hC
      rwa [show aB + aC = aB + aA + (aC + aA) by
        funext j; simp only [Pi.add_apply]; grind, add_zero] at this
    rw [p0est_def, ite_eq_left hsum, ldr_add_of_exact hB]
    exact (exact_add_ldr aA).near
  · -- the encoder of the first compared copy
    rw [p0est_def]
    split_ifs with hs
    · have hB : Exact aB 0 := by
        have := hs.add hC
        rwa [show aB + aA + (aC + aA) + aC = aB + (aA + aA) by
          funext j; simp only [Pi.add_apply]; grind, add_self_w7, add_zero, add_zero] at this
      rw [ldr_of_exact (by simpa using hB.add hA), add_zero]
      exact hA.near
    · rw [add_zero]
      exact hA.near
  · -- the encoder of the second compared copy
    rw [p0est_of_exact (by simpa using hB.add hA), add_zero]
    exact hA.near
  · -- the first comparison `CNOT`
    have hBA : Exact (aB + aA) 0 := by simpa using hB.add hA
    rw [p0est_def]
    split_ifs with hs
    · have hxy : Exact (sing i (y + x)) 0 := by
        rw [← sing_add]
        have := (hB.add hC).add hs
        rwa [show aB + aC + (aB + aA + sing i y + (aC + aA + sing i x)) =
          sing i y + sing i x + (aA + aA) by funext j; simp only [Pi.add_apply]; grind,
          add_self_w7, add_zero, add_zero] at this
      have hyx : y = x := by
        have := (exact_sing_iff i _).mp hxy
        grind
      subst hyx
      rw [ldr_add_of_exact hBA]
      have := (hA.add (exact_add_ldr (sing i y))).near
      rwa [add_zero, ← add_assoc] at this
    · rw [add_zero]
      exact hA.near_add_sing i x
  · -- the first comparison measurement
    rw [p0est_def]
    split_ifs with hs
    · have h1 : Exact (aB + aA + sing i z) 0 := by
        have := hs.add (hC.add hA)
        have he : aB + aA + sing i z + (aC + aA) + (aC + aA) =
            aB + aA + sing i z + ((aC + aA) + (aC + aA)) := by
          funext j
          simp only [Pi.add_apply]
          grind
        rwa [he, add_self_w7, add_zero, add_zero] at this
      rw [ldr_of_exact h1, add_zero]
      exact hA.near
    · rw [add_zero]
      exact hA.near
  · -- the second comparison `CNOT`
    rw [p0est_of_exact (by simpa using hB.add hA), add_zero]
    exact hA.near_add_sing i x
  · -- the second comparison measurement
    rw [p0est_of_exact (by simpa using hB.add hA), add_zero]
    exact hA.near

end Core

/-! ### `P0` and `P+` as gadgets -/

section PGadget

variable {B L : Type} [DecidableEq B] [DecidableEq L] {β : L → Bool} {F : L → PF}
  {ω : L → Bool}

/-- The records of the comparisons of a `P0` with labels `lab`. -/
def pRecP (lab : PLoc → L) (r : L → Bool) (j : Fin 2) : W7 :=
  fun i => r (lab (Sum.inr (j, true, i)))

/-- The logical value of the fault-free `P+`: the sum of the logical values of its encoders. -/
def pVal (lab : PLoc → L) (ω : L → Bool) : Bool :=
  encVal true (fun i => ω (lab (Sum.inl (0, Sum.inl i)))) +
    encVal true (fun i => ω (lab (Sum.inl (1, Sum.inl i)))) +
      encVal true (fun i => ω (lab (Sum.inl (2, Sum.inl i))))

theorem vec_eq_sing (f : W7) (i₀ : Fin 7) (h : ∀ i, i ≠ i₀ → f i = 0) : f = sing i₀ (f i₀) := by
  funext i
  by_cases hi : i = i₀
  · subst hi; simp [sing]
  · simp [sing, hi, h i hi]

theorem vec_eq_zero (f : W7) (h : ∀ i, f i = 0) : f = 0 := funext h

/-- **PPP and PCP for `P0`** (`t = 1`, X picture): without fault the output is a simplex
codeword, the comparison records are valid and the estimated frame is zero; with at most one
fault the output, corrected by the estimated frame, decodes to `0`. -/
theorem p0_run (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L)
    (hlab : Function.Injective lab) (hβ : ∀ p, β (lab p) = false + p0Basis p)
    (s : PSt (B × Fin 7) L) :
    ((∀ p, F (lab p) = 0) →
      Exact (fun i => (run β (pList blk hblk lab) F ω s).v (blk 0, i)) 0 ∧
      Exact (pRecP lab (run β (pList blk hblk lab) F ω s).r 0) 0 ∧
      Exact (pRecP lab (run β (pList blk hblk lab) F ω s).r 1) 0 ∧
      p0est (pRecP lab (run β (pList blk hblk lab) F ω s).r) = 0) ∧
    ((∃ p₀, ∀ p, p ≠ p₀ → F (lab p) = 0) →
      Near ((fun i => (run β (pList blk hblk lab) F ω s).v (blk 0, i)) +
        p0est (pRecP lab (run β (pList blk hblk lab) F ω s).r)) 0) := by
  obtain ⟨a, ha, hout, -, hrec, -⟩ := run_pList (F := F) (ω := ω) false blk hblk lab hlab hβ s
  have hout' : (fun i => (run β (pList blk hblk lab) F ω s).v (blk 0, i)) =
      a 0 + fA lab F 0 + fA lab F 1 := by
    funext i; rw [hout i]; simp
  have hrec' : pRecP lab (run β (pList blk hblk lab) F ω s).r =
      ![a 1 + a 0 + fT lab F 0 + fM lab F 0, a 2 + a 0 + fA lab F 0 + fT lab F 1 + fM lab F 1] := by
    funext j i
    fin_cases j
    · exact (hrec rfl i).1
    · exact (hrec rfl i).2
  have hexact : ∀ c, (∀ e, F (lab (Sum.inl (c, e))) = 0) → Exact (a c) 0 := fun c hc => by
    rw [ha c hc]
    exact encOut_exact false _
  rw [hout', hrec']
  refine ⟨fun hF => ?_, fun ⟨p₀, hp₀⟩ => ?_⟩
  · have hz : ∀ j, fA lab F j = 0 ∧ fT lab F j = 0 ∧ fM lab F j = 0 := fun j =>
      ⟨vec_eq_zero _ fun i => by simp [fA, hF], vec_eq_zero _ fun i => by simp [fT, hF],
        vec_eq_zero _ fun i => by simp [fM, hF]⟩
    obtain ⟨h1, h2, h3⟩ := p0_core_clean (hexact 0 fun e => hF _) (hexact 1 fun e => hF _)
      (hexact 2 fun e => hF _)
    simp only [(hz 0).1, (hz 0).2.1, (hz 0).2.2, (hz 1).1, (hz 1).2.1, (hz 1).2.2, add_zero]
    exact ⟨hexact 0 fun e => hF _, h1, h2, h3⟩
  · have hencc : ∀ c, (∀ e, Sum.inl (c, e) ≠ p₀) → Exact (a c) 0 := fun c hc =>
      hexact c fun e => hp₀ _ (hc e)
    have hzA : ∀ j, (∀ i, Sum.inr (j, false, i) ≠ p₀) → fA lab F j = 0 := fun j hj =>
      vec_eq_zero _ fun i => by simp [fA, hp₀ _ (hj i)]
    have hzT : ∀ j, (∀ i, Sum.inr (j, false, i) ≠ p₀) → fT lab F j = 0 := fun j hj =>
      vec_eq_zero _ fun i => by simp [fT, hp₀ _ (hj i)]
    have hzM : ∀ j, (∀ i, Sum.inr (j, true, i) ≠ p₀) → fM lab F j = 0 := fun j hj =>
      vec_eq_zero _ fun i => by simp [fM, hp₀ _ (hj i)]
    refine p0_core_single ?_
    rcases p₀ with ⟨c, e₀⟩ | ⟨j, b, i₀⟩
    · have hA := fun j => hzA j fun i h => by simp at h
      have hT := fun j => hzT j fun i h => by simp at h
      have hM := fun j => hzM j fun i h => by simp at h
      fin_cases c
      · exact Or.inl ⟨hencc 1 (fun e h => by simp at h), hencc 2 (fun e h => by simp at h),
          hA 0, hT 0, hM 0, hA 1, hT 1, hM 1⟩
      · exact Or.inr (Or.inl ⟨hencc 0 (fun e h => by simp at h),
          hencc 2 (fun e h => by simp at h), hA 0, hT 0, hM 0, hA 1, hT 1, hM 1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hencc 0 (fun e h => by simp at h),
          hencc 1 (fun e h => by simp at h), hA 0, hT 0, hM 0, hA 1, hT 1, hM 1⟩))
    · have hE : ∀ c, Exact (a c) 0 := fun c => hencc c fun e h => by simp at h
      have hoff : ∀ (j' : Fin 2) (b' : Bool) (i : Fin 7), (j', b', i) ≠ (j, b, i₀) →
          F (lab (Sum.inr (j', b', i))) = 0 := fun j' b' i h => hp₀ _ (by simpa using h)
      have sA : fA lab F j = sing i₀ (fA lab F j i₀) := vec_eq_sing _ i₀ fun i hi => by
        by_cases hb : b = false
        · simp [fA, hoff j false i (by simp [hi])]
        · simp [fA, hoff j false i (by simp [hb])]
      have sT : fT lab F j = sing i₀ (fT lab F j i₀) := vec_eq_sing _ i₀ fun i hi => by
        by_cases hb : b = false
        · simp [fT, hoff j false i (by simp [hi])]
        · simp [fT, hoff j false i (by simp [hb])]
      have sM : fM lab F j = sing i₀ (fM lab F j i₀) := vec_eq_sing _ i₀ fun i hi => by
        by_cases hb : b = true
        · simp [fM, hoff j true i (by simp [hi])]
        · simp [fM, hoff j true i (by simp [hb])]
      have zo : ∀ j', j' ≠ j → fA lab F j' = 0 ∧ fT lab F j' = 0 ∧ fM lab F j' = 0 :=
        fun j' hj => ⟨vec_eq_zero _ fun i => by simp [fA, hoff j' false i (by simp [hj])],
          vec_eq_zero _ fun i => by simp [fT, hoff j' false i (by simp [hj])],
          vec_eq_zero _ fun i => by simp [fM, hoff j' true i (by simp [hj])]⟩
      have zb : b = true → fA lab F j = 0 ∧ fT lab F j = 0 := fun hb => by
        subst hb
        exact ⟨vec_eq_zero _ fun i => by simp [fA, hoff j false i (by simp)],
          vec_eq_zero _ fun i => by simp [fT, hoff j false i (by simp)]⟩
      have zm : b = false → fM lab F j = 0 := fun hb => by
        subst hb
        exact vec_eq_zero _ fun i => by simp [fM, hoff j true i (by simp)]
      fin_cases j <;> cases b
      · obtain ⟨h1, h2, h3⟩ := zo 1 (by decide)
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hE 0, hE 1, hE 2, ⟨i₀, _, _, sA, sT⟩, zm rfl,
          h1, h2, h3⟩)))
      · obtain ⟨h1, h2, h3⟩ := zo 1 (by decide)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hE 0, hE 1, hE 2, (zb rfl).1, (zb rfl).2,
          ⟨i₀, _, sM⟩, h1, h2, h3⟩))))
      · obtain ⟨h1, h2, h3⟩ := zo 0 (by decide)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hE 0, hE 1, hE 2, h1, h2, h3,
          ⟨i₀, _, _, sA, sT⟩, zm rfl⟩)))))
      · obtain ⟨h1, h2, h3⟩ := zo 0 (by decide)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hE 0, hE 1, hE 2, h1, h2, h3,
          (zb rfl).1, (zb rfl).2, ⟨i₀, _, sM⟩⟩)))))

/-- **`P+` without fault** (X picture): its output is a codeword of value `pVal`. -/
theorem pplus_run_clean (blk : Fin 3 → B) (hblk : Function.Injective blk) (lab : PLoc → L)
    (hlab : Function.Injective lab) (hβ : ∀ p, β (lab p) = true + p0Basis p)
    (hF : ∀ p, F (lab p) = 0) (s : PSt (B × Fin 7) L) :
    Exact (fun i => (run β (pList blk hblk lab) F ω s).v (blk 0, i)) (pVal lab ω) := by
  obtain ⟨a, ha, hout, -⟩ := run_pList (F := F) (ω := ω) true blk hblk lab hlab hβ s
  have hz : ∀ j, fA lab F j = 0 := fun j => vec_eq_zero _ fun i => by simp [fA, hF]
  have he : ∀ c, Exact (a c) (encVal true fun i => ω (lab (Sum.inl (c, Sum.inl i)))) :=
    fun c => by rw [ha c fun e => hF _]; exact encOut_exact true _
  have : (fun i => (run β (pList blk hblk lab) F ω s).v (blk 0, i)) = a 0 + (a 1 + a 2) := by
    funext i
    rw [hout i, hz 0, hz 1]
    simp
  rw [this, pVal, add_assoc]
  exact (he 0).add ((he 1).add (he 2))

end PGadget

/-! ### The coupling gadget -/

section H

variable {B L : Type} [DecidableEq B] [DecidableEq L] {β : L → Bool} {F : L → PF}
  {ω : L → Bool}

/-- The program of a coupling gadget. -/
def hList (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk) (hd : ∀ c, d ≠ blk c)
    (lab : HLoc → L) : List (L × Op (B × Fin 7)) :=
  gProg lab (hOp d blk hblk hd)

/-- The `CNOT`s of a coupling gadget. -/
def coupC (d : B) (blk : Fin 3 → B) (hd : ∀ c, d ≠ blk c) (lab : HLoc → L) :
    List (L × Op (B × Fin 7)) :=
  (List.finRange 7).map fun i =>
    (lab (Sum.inr (false, i)), .cnot (d, i) (blk 0, i) fun h => hd 0 (congrArg Prod.fst h))

/-- The measurements of a coupling gadget. -/
def coupM (blk : Fin 3 → B) (lab : HLoc → L) : List (L × Op (B × Fin 7)) :=
  (List.finRange 7).map fun i => (lab (Sum.inr (true, i)), .meas (blk 0, i))

omit [DecidableEq B] [DecidableEq L] in
theorem hList_eq (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (hd : ∀ c, d ≠ blk c) (lab : HLoc → L) :
    hList d blk hblk hd lab = pList blk hblk (lab ∘ Sum.inl) ++ coupC d blk hd lab ++
      coupM blk lab := by
  simp only [hList, gProg, hLabels, pList, coupC, coupM, List.map_append, List.map_map]
  rfl

/-- The fault on the data block of the `CNOT`s of a coupling gadget. -/
def fD (lab : HLoc → L) (F : L → PF) : W7 :=
  fun i => (F (lab (Sum.inr (false, i)))).1.1

/-- The fault on the ancilla of the `CNOT`s of a coupling gadget. -/
def fN (lab : HLoc → L) (F : L → PF) : W7 :=
  fun i => (F (lab (Sum.inr (false, i)))).1.2

/-- The flips of the measurements of a coupling gadget. -/
def fR (lab : HLoc → L) (F : L → PF) : W7 :=
  fun i => (F (lab (Sum.inr (true, i)))).2

theorem run_coupC (b : Bool) (d : B) (blk : Fin 3 → B) (hd : ∀ c, d ≠ blk c) (lab : HLoc → L)
    (hlab : Function.Injective lab) (hβ : ∀ i, β (lab (Sum.inr (false, i))) = b)
    (s : PSt (B × Fin 7) L) :
    (∀ i, (run β (coupC d blk hd lab) F ω s).v (d, i) =
      s.v (d, i) + (if b then s.v (blk 0, i) else 0) + fD lab F i) ∧
    (∀ i, (run β (coupC d blk hd lab) F ω s).v (blk 0, i) =
      s.v (blk 0, i) + (if b then 0 else s.v (d, i)) + fN lab F i) ∧
    (∀ u, u.1 ≠ d → u.1 ≠ blk 0 → (run β (coupC d blk hd lab) F ω s).v u = s.v u) ∧
    (run β (coupC d blk hd lab) F ω s).r = s.r :=
  run_tcnot b d (blk 0) (hd 0) _ (fun i i' h => by simpa using hlab h) hβ s

theorem run_coupM (b : Bool) (blk : Fin 3 → B) (lab : HLoc → L)
    (hlab : Function.Injective lab) (hβ : ∀ i, β (lab (Sum.inr (true, i))) = b)
    (s : PSt (B × Fin 7) L) :
    (∀ u, u.1 ≠ blk 0 → (run β (coupM blk lab) F ω s).v u = s.v u) ∧
    (∀ i, (run β (coupM blk lab) F ω s).r (lab (Sum.inr (true, i))) =
      if b then s.r (lab (Sum.inr (true, i))) else s.v (blk 0, i) + fR lab F i) ∧
    ∀ l, (∀ i, l ≠ lab (Sum.inr (true, i))) → (run β (coupM blk lab) F ω s).r l = s.r l := by
  obtain ⟨-, h2, h3, h4⟩ := run_tmeas (β := β) (F := F) (ω := ω) b (blk 0)
    (fun i => lab (Sum.inr (true, i))) (fun i i' h => by simpa using hlab h) hβ s
  exact ⟨h2, h3, h4⟩

/-- **The run of a coupling gadget** (X picture), in terms of the run `sP` of its ancilla
preparation: with the basis `b = false` the ancilla receives the data and is measured (the data
gets the faults of the `CNOT`s), with `b = true` the data receives the ancilla. -/
theorem run_hList (pol b : Bool) (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk)
    (hd : ∀ c, d ≠ blk c) (lab : HLoc → L) (hlab : Function.Injective lab)
    (hβ : ∀ g, β (lab g) = hBasis pol b g) (s : PSt (B × Fin 7) L) :
    let sP := run β (pList blk hblk (lab ∘ Sum.inl)) F ω s
    let s' := run β (hList d blk hblk hd lab) F ω s
    (∀ i, s'.v (d, i) = s.v (d, i) + (if b then sP.v (blk 0, i) else 0) + fD lab F i) ∧
    (b = false → ∀ i, s'.r (lab (Sum.inr (true, i))) =
      sP.v (blk 0, i) + s.v (d, i) + fN lab F i + fR lab F i) ∧
    (∀ p, s'.r (lab (Sum.inl p)) = sP.r (lab (Sum.inl p))) ∧
    (∀ u, u.1 ≠ d → (∀ c, u.1 ≠ blk c) → s'.v u = s.v u) ∧
    (∀ l, (∀ g, l ≠ lab g) → s'.r l = s.r l) := by
  intro sP s'
  have hlabP : Function.Injective (lab ∘ Sum.inl) := hlab.comp Sum.inl_injective
  have hβP : ∀ p, β ((lab ∘ Sum.inl) p) = pol + p0Basis p := fun p => hβ _
  obtain ⟨-, -, -, hPo, -, hPr⟩ := run_pList (F := F) (ω := ω) pol blk hblk _ hlabP hβP s
  have hPd : ∀ i, sP.v (d, i) = s.v (d, i) := fun i => hPo _ fun c => hd c
  obtain ⟨ca, cb, co, cr⟩ := run_coupC (β := β) (F := F) (ω := ω) b d blk hd lab hlab
    (fun i => hβ _) sP
  set sC := run β (coupC d blk hd lab) F ω sP with hsC
  obtain ⟨mo, mr, mr'⟩ := run_coupM (β := β) (F := F) (ω := ω) b blk lab hlab
    (fun i => hβ _) sC
  have hs' : s' = run β (coupM blk lab) F ω sC := by
    simp only [s', sC, hList_eq, run_append]
    rfl
  refine ⟨fun i => ?_, fun hb i => ?_, fun p => ?_, fun u hu hb => ?_, fun l hl => ?_⟩
  · rw [hs', mo _ (hd 0), ca, hPd]
  · subst hb
    rw [hs']
    have := mr i
    simp only [Bool.false_eq_true, ↓reduceIte] at this
    rw [this, cb, hPd]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [hs', mr' _ fun i h => by simpa using hlab h, cr]
  · rw [hs', mo u (hb 0), co u hu (hb 0), hPo u hb]
  · rw [hs', mr' l fun i => hl _, cr, hPr l fun p => hl _]

end H

/-! ### The halves of Steane error correction and the measurement gadgets, on words -/

section Words

theorem corr_eq_sing (σ : Fin 3 → Bool) : ∃ i c, corr σ = sing i c := by
  revert σ
  decide

theorem near_add_corr {v : W7} {b : Bool} (hv : Exact v b) (σ : Fin 3 → Bool) :
    Near (v + corr σ) b := by
  obtain ⟨i, c, h⟩ := corr_eq_sing σ
  rw [h]
  exact hv.near_add_sing i c

/-- **ECRP, the syndrome half, without fault**: the corrected word is a codeword of the decoded
value of the input. -/
theorem rec_clean {v A : W7} {c : Bool} (hA : Exact A c) :
    Exact (v + corr (syn (v + A))) (dec v) := by
  rw [syn_add, hA.1, add_zero]
  exact exact_add_corr v

/-- **ECCP, the syndrome half, with one fault**: a codeword input stays within one error of its
value, whether the fault is in the ancilla (any error of the ancilla), a `CNOT` or a
measurement. -/
theorem rec_single {v A fD fN fR : W7} {b : Bool} (hv : Exact v b)
    (h : (fD = 0 ∧ fN = 0 ∧ fR = 0) ∨ (∃ c, Exact A c) ∧
      ((∃ i x y, fD = sing i x ∧ fN = sing i y ∧ fR = 0) ∨
        ∃ i z, fD = 0 ∧ fN = 0 ∧ fR = sing i z)) :
    Near (v + fD + corr (syn (v + A + fN + fR))) b := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨⟨c, hA⟩, ⟨i, x, y, rfl, rfl, rfl⟩ | ⟨i, z, rfl, rfl, rfl⟩⟩
  · simp only [add_zero]
    exact near_add_corr hv _
  · rw [add_zero, syn_add, syn_add, hv.1, hA.1, zero_add, zero_add, syn_sing_corr, add_assoc,
      sing_add]
    exact hv.near_add_sing i _
  · rw [add_zero, add_zero, syn_add, syn_add, hv.1, hA.1, zero_add, zero_add, syn_sing_corr]
    exact hv.near_add_sing i z

/-- The adding half without fault does not change the decoded value. -/
theorem add_clean {v E : W7} (hE : Exact E 0) : dec (v + E) = dec v ∧
    ∀ b, Exact v b → Exact (v + E) b := by
  refine ⟨?_, fun b hv => by simpa using hv.add hE⟩
  rw [add_comm, dec_add_of_syn hE.1, hE.2, zero_add]

/-- The adding half with one fault keeps a codeword within one error of its value. -/
theorem add_single {v E fD : W7} {b : Bool} (hv : Exact v b)
    (h : (Near E 0 ∧ fD = 0) ∨ (Exact E 0 ∧ ∃ i x, fD = sing i x)) : Near (v + E + fD) b := by
  rcases h with ⟨hE, rfl⟩ | ⟨hE, i, x, rfl⟩
  · rw [add_zero]
    simpa using Near.add_exact hv hE
  · simpa using (hv.add hE).near_add_sing i x

end Words

/-! ### The coupling gadgets with their faults -/

section Split

variable {L : Type} {F : L → PF}

/-- No location of the gadget with labels `lab` is faulty. -/
def Clean (F : L → PF) (lab : HLoc → L) : Prop :=
  ∀ g, F (lab g) = 0

/-- At most one location of the gadget with labels `lab` is faulty. -/
def Single (F : L → PF) (lab : HLoc → L) : Prop :=
  ∃ g₀, ∀ g, g ≠ g₀ → F (lab g) = 0

theorem Clean.single {lab : HLoc → L} (h : Clean F lab) : Single F lab :=
  ⟨Sum.inr (false, 0), fun g _ => h g⟩

/-- A single fault of a coupling gadget is in its ancilla preparation, in one of its `CNOT`s or
in one of its measurements. -/
theorem single_split {lab : HLoc → L} (h : Single F lab) :
    ((∃ p₀, ∀ p, p ≠ p₀ → F (lab (Sum.inl p)) = 0) ∧ fD lab F = 0 ∧ fN lab F = 0 ∧
      fR lab F = 0) ∨
    ((∀ p, F (lab (Sum.inl p)) = 0) ∧ ((∃ i x y, fD lab F = sing i x ∧ fN lab F = sing i y ∧
      fR lab F = 0) ∨ ∃ i z, fD lab F = 0 ∧ fN lab F = 0 ∧ fR lab F = sing i z)) := by
  obtain ⟨g₀, hg⟩ := h
  rcases g₀ with p₀ | ⟨b, i₀⟩
  · refine Or.inl ⟨⟨p₀, fun p hp => hg _ (by simpa using hp)⟩, ?_, ?_, ?_⟩ <;>
      exact vec_eq_zero _ fun i => by simp [fD, fN, fR, hg _ (by simp : Sum.inr _ ≠ Sum.inl p₀)]
  · refine Or.inr ⟨fun p => hg _ (by simp), ?_⟩
    cases b
    · refine Or.inl ⟨i₀, _, _, vec_eq_sing _ i₀ fun i hi => ?_, vec_eq_sing _ i₀ fun i hi => ?_,
        vec_eq_zero _ fun i => by simp [fR, hg (Sum.inr (true, i)) (by simp)]⟩
      · simp [fD, hg (Sum.inr (false, i)) (by simp [hi])]
      · simp [fN, hg (Sum.inr (false, i)) (by simp [hi])]
    · refine Or.inr ⟨i₀, _, vec_eq_zero _ fun i => by simp [fD, hg (Sum.inr (false, i)) (by simp)],
        vec_eq_zero _ fun i => by simp [fN, hg (Sum.inr (false, i)) (by simp)],
        vec_eq_sing _ i₀ fun i hi => ?_⟩
      simp [fR, hg (Sum.inr (true, i)) (by simp [hi])]

theorem clean_split {lab : HLoc → L} (h : Clean F lab) :
    (∀ p, F (lab (Sum.inl p)) = 0) ∧ fD lab F = 0 ∧ fN lab F = 0 ∧ fR lab F = 0 :=
  ⟨fun p => h _, vec_eq_zero _ fun i => by simp [fD, h (Sum.inr (false, i))],
    vec_eq_zero _ fun i => by simp [fN, h (Sum.inr (false, i))],
    vec_eq_zero _ fun i => by simp [fR, h (Sum.inr (true, i))]⟩

end Split

section Halves

variable {B L : Type} [DecidableEq B] [DecidableEq L] {β : L → Bool} {F : L → PF}
  {ω : L → Bool}

variable (d : B) (blk : Fin 3 → B) (hblk : Function.Injective blk) (hd : ∀ c, d ≠ blk c)
  (lab : HLoc → L) (hlab : Function.Injective lab)

include hlab

/-- **The syndrome half of Steane error correction** (a `|+̄⟩` ancilla, `CNOT` from the data, `Z`
measurement), with the frame `e` of the data corrected by the syndrome of the record: ECRP
without fault, ECCP with one fault. -/
theorem half_rec (hβ : ∀ g, β (lab g) = hBasis true false g) (s : PSt (B × Fin 7) L) (e : W7) :
    (Clean F lab →
      Exact ((fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) +
        (e + corr (syn (hRec lab (run β (hList d blk hblk hd lab) F ω s).r + e))))
        (dec ((fun i => s.v (d, i)) + e)) ∧
      syn (hRec lab (run β (hList d blk hblk hd lab) F ω s).r) = syn fun i => s.v (d, i)) ∧
    (Single F lab → ∀ b, Exact ((fun i => s.v (d, i)) + e) b →
      Near ((fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) +
        (e + corr (syn (hRec lab (run β (hList d blk hblk hd lab) F ω s).r + e)))) b) := by
  obtain ⟨h1, h2, -, -, -⟩ := run_hList (F := F) (ω := ω) true false d blk hblk hd lab hlab hβ s
  set A : W7 := fun i => (run β (pList blk hblk (lab ∘ Sum.inl)) F ω s).v (blk 0, i)
  have hlabP : Function.Injective (lab ∘ Sum.inl) := hlab.comp Sum.inl_injective
  have hA : (∀ p, F (lab (Sum.inl p)) = 0) → ∃ c, Exact A c := fun hc =>
    ⟨_, pplus_run_clean blk hblk _ hlabP (fun p => hβ _) hc s⟩
  have hrec : hRec lab (run β (hList d blk hblk hd lab) F ω s).r =
      A + (fun i => s.v (d, i)) + fN lab F + fR lab F := by
    funext i; exact h2 rfl i
  have hout : (fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) =
      (fun i => s.v (d, i)) + fD lab F := by
    funext i; rw [h1 i]; simp
  set v := (fun i => s.v (d, i)) + e
  have key : (fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) +
      (e + corr (syn (hRec lab (run β (hList d blk hblk hd lab) F ω s).r + e))) =
      v + fD lab F + corr (syn (v + A + fN lab F + fR lab F)) := by
    have hs : A + (fun i => s.v (d, i)) + fN lab F + fR lab F + e = v + A + fN lab F + fR lab F :=
      by funext i; simp only [v, Pi.add_apply]; grind
    rw [hout, hrec, hs]
    funext i
    simp only [v, Pi.add_apply]
    grind
  rw [key, hrec]
  refine ⟨fun hc => ?_, fun hs b hv => ?_⟩
  · obtain ⟨hP, hD, hN, hR⟩ := clean_split hc
    obtain ⟨c, hAc⟩ := hA hP
    rw [hD, hN, hR]
    simp only [add_zero]
    refine ⟨rec_clean hAc, ?_⟩
    rw [syn_add, hAc.1, zero_add]
  · refine rec_single hv ?_
    rcases single_split hs with ⟨-, hD, hN, hR⟩ | ⟨hP, hf⟩
    · exact Or.inl ⟨hD, hN, hR⟩
    · exact Or.inr ⟨hA hP, hf⟩

/-- **The adding half of Steane error correction** (a `|0̄⟩` ancilla, `CNOT` into the data, `X`
measurement), with the frame `e` of the data plus the estimated frame of the ancilla: without
fault the decoded value and the codewords are kept and the records are valid; with one fault a
codeword stays within one error of its value. -/
theorem half_add (hβ : ∀ g, β (lab g) = hBasis false true g) (s : PSt (B × Fin 7) L) (e : W7) :
    (Clean F lab →
      dec ((fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) +
        (e + p0est (pRec lab (run β (hList d blk hblk hd lab) F ω s).r))) =
        dec ((fun i => s.v (d, i)) + e) ∧
      (∀ b, Exact ((fun i => s.v (d, i)) + e) b →
        Exact ((fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) +
          (e + p0est (pRec lab (run β (hList d blk hblk hd lab) F ω s).r))) b) ∧
      Exact (pRec lab (run β (hList d blk hblk hd lab) F ω s).r 0) 0 ∧
      Exact (pRec lab (run β (hList d blk hblk hd lab) F ω s).r 1) 0) ∧
    (Single F lab → ∀ b, Exact ((fun i => s.v (d, i)) + e) b →
      Near ((fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) +
        (e + p0est (pRec lab (run β (hList d blk hblk hd lab) F ω s).r))) b) := by
  obtain ⟨h1, -, h3, -, -⟩ := run_hList (F := F) (ω := ω) false true d blk hblk hd lab hlab hβ s
  have hlabP : Function.Injective (lab ∘ Sum.inl) := hlab.comp Sum.inl_injective
  obtain ⟨hPc, hPs⟩ := p0_run (F := F) (ω := ω) blk hblk _ hlabP (fun p => hβ _) s
  set A : W7 := fun i => (run β (pList blk hblk (lab ∘ Sum.inl)) F ω s).v (blk 0, i)
  have hpr : pRec lab (run β (hList d blk hblk hd lab) F ω s).r =
      pRecP (lab ∘ Sum.inl) (run β (pList blk hblk (lab ∘ Sum.inl)) F ω s).r := by
    funext j i; exact h3 _
  set E := A + p0est (pRecP (lab ∘ Sum.inl) (run β (pList blk hblk (lab ∘ Sum.inl)) F ω s).r)
  have key : (fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) +
      (e + p0est (pRec lab (run β (hList d blk hblk hd lab) F ω s).r)) =
      (fun i => s.v (d, i)) + e + E + fD lab F := by
    rw [hpr]
    funext i
    simp only [Pi.add_apply, E, A, h1 i, ↓reduceIte]
    grind
  rw [key, hpr]
  refine ⟨fun hc => ?_, fun hs b hv => ?_⟩
  · obtain ⟨hP, hD, -, -⟩ := clean_split hc
    obtain ⟨hA0, hr0, hr1, hest⟩ := hPc hP
    have hE : Exact E 0 := by
      simp only [E, hest, add_zero]
      exact hA0
    rw [hD, add_zero]
    exact ⟨(add_clean hE).1, fun b hv => (add_clean hE).2 b hv, hr0, hr1⟩
  · refine add_single hv ?_
    rcases single_split hs with ⟨hP, hD, -, -⟩ | ⟨hP, ⟨i, x, y, hD, -, -⟩ | ⟨i, z, hD, -, -⟩⟩
    · exact Or.inl ⟨hPs hP, hD⟩
    · obtain ⟨hA0, -, -, hest⟩ := hPc hP
      exact Or.inr ⟨by simp only [E, hest, add_zero]; exact hA0, i, x, hD⟩
    · obtain ⟨hA0, -, -, hest⟩ := hPc hP
      exact Or.inl ⟨by simp only [E, hest, add_zero]; exact hA0.near, hD⟩

/-- **The logical `Z` measurement gadget** (a `|0̄⟩` ancilla, `CNOT` from the data, `Z`
measurement; MCP for `t = 1`): the decoded record is the value of the data, and the data keeps its
frame (up to one error). -/
theorem gad_measZ (hβ : ∀ g, β (lab g) = hBasis false false g) (s : PSt (B × Fin 7) L)
    (e : W7) :
    (Clean F lab →
      (fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) = (fun i => s.v (d, i)) ∧
      dec (hRec lab (run β (hList d blk hblk hd lab) F ω s).r +
        p0est (pRec lab (run β (hList d blk hblk hd lab) F ω s).r) + e) =
        dec ((fun i => s.v (d, i)) + e) ∧
      syn (hRec lab (run β (hList d blk hblk hd lab) F ω s).r) = syn (fun i => s.v (d, i)) ∧
      Exact (pRec lab (run β (hList d blk hblk hd lab) F ω s).r 0) 0 ∧
      Exact (pRec lab (run β (hList d blk hblk hd lab) F ω s).r 1) 0) ∧
    (Single F lab → ∀ b, Exact ((fun i => s.v (d, i)) + e) b →
      dec (hRec lab (run β (hList d blk hblk hd lab) F ω s).r +
        p0est (pRec lab (run β (hList d blk hblk hd lab) F ω s).r) + e) = b ∧
      Near ((fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) + e) b) := by
  obtain ⟨h1, h2, h3, -, -⟩ := run_hList (F := F) (ω := ω) false false d blk hblk hd lab hlab
    hβ s
  have hlabP : Function.Injective (lab ∘ Sum.inl) := hlab.comp Sum.inl_injective
  obtain ⟨hPc, hPs⟩ := p0_run (F := F) (ω := ω) blk hblk _ hlabP (fun p => hβ _) s
  set A : W7 := fun i => (run β (pList blk hblk (lab ∘ Sum.inl)) F ω s).v (blk 0, i)
  have hpr : pRec lab (run β (hList d blk hblk hd lab) F ω s).r =
      pRecP (lab ∘ Sum.inl) (run β (pList blk hblk (lab ∘ Sum.inl)) F ω s).r := by
    funext j i; exact h3 _
  set E := A + p0est (pRecP (lab ∘ Sum.inl) (run β (pList blk hblk (lab ∘ Sum.inl)) F ω s).r)
  have hrec : hRec lab (run β (hList d blk hblk hd lab) F ω s).r =
      A + (fun i => s.v (d, i)) + fN lab F + fR lab F := by
    funext i; exact h2 rfl i
  have hout : (fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) =
      (fun i => s.v (d, i)) + fD lab F := by
    funext i; rw [h1 i]; simp
  have key : hRec lab (run β (hList d blk hblk hd lab) F ω s).r +
      p0est (pRec lab (run β (hList d blk hblk hd lab) F ω s).r) + e =
      ((fun i => s.v (d, i)) + e) + E + (fN lab F + fR lab F) := by
    rw [hrec, hpr]
    funext i
    simp only [Pi.add_apply, E]
    grind
  rw [key, hout, hrec, hpr]
  refine ⟨fun hc => ?_, fun hs b hv => ?_⟩
  · obtain ⟨hP, hD, hN, hR⟩ := clean_split hc
    obtain ⟨hA0, hr0, hr1, hest⟩ := hPc hP
    have hE : Exact E 0 := by
      simp only [E, hest, add_zero]
      exact hA0
    rw [hD, hN, hR]
    refine ⟨add_zero _, ?_, ?_, hr0, hr1⟩
    · rw [add_zero, add_zero]
      exact (add_clean hE).1
    · rw [add_zero, add_zero, syn_add, hA0.1, zero_add]
  · rcases single_split hs with ⟨hP, hD, hN, hR⟩ | ⟨hP, ⟨i, x, y, hD, hN, hR⟩ | ⟨i, z, hD, hN, hR⟩⟩
    · rw [hD, hN, hR, add_zero, add_zero, add_zero]
      have := Near.add_exact hv (hPs hP)
      rw [add_zero] at this
      exact ⟨this, hv.near⟩
    · obtain ⟨hA0, -, -, hest⟩ := hPc hP
      have hE : Exact E 0 := by simp only [E, hest, add_zero]; exact hA0
      have h1' := (hv.add hE).near_add_sing i y
      rw [add_zero] at h1'
      rw [hD, hN, hR, add_zero, add_right_comm _ (sing i x)]
      exact ⟨h1', hv.near_add_sing i x⟩
    · obtain ⟨hA0, -, -, hest⟩ := hPc hP
      have hE : Exact E 0 := by simp only [E, hest, add_zero]; exact hA0
      have h1' := (hv.add hE).near_add_sing i z
      rw [add_zero] at h1'
      rw [hD, hN, hR, zero_add, add_zero]
      exact ⟨h1', hv.near⟩

/-- **The logical `X` measurement gadget, X picture** (a `|+̄⟩` ancilla, `CNOT` into the data,
`X` measurement): the data receives the ancilla, a fresh logical value `dec A` (the ideal action
of an `X` measurement on the `X` bit: adding a fresh bit). -/
theorem gad_measX (hβ : ∀ g, β (lab g) = hBasis true true g) (s : PSt (B × Fin 7) L)
    (e : W7) :
    let A : W7 := fun i => (run β (pList blk hblk (lab ∘ Sum.inl)) F ω s).v (blk 0, i)
    (Clean F lab → Exact A (pVal (lab ∘ Sum.inl) ω) ∧
      (fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) + e =
        (fun i => s.v (d, i)) + e + A) ∧
    (Single F lab → ∀ b, Exact ((fun i => s.v (d, i)) + e) b →
      Near ((fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) + e) (b + dec A)) := by
  intro A
  obtain ⟨h1, -, -, -, -⟩ := run_hList (F := F) (ω := ω) true true d blk hblk hd lab hlab hβ s
  have hlabP : Function.Injective (lab ∘ Sum.inl) := hlab.comp Sum.inl_injective
  have hA : (∀ p, F (lab (Sum.inl p)) = 0) → Exact A (pVal (lab ∘ Sum.inl) ω) := fun hc =>
    pplus_run_clean blk hblk _ hlabP (fun p => hβ _) hc s
  have hout : (fun i => (run β (hList d blk hblk hd lab) F ω s).v (d, i)) + e =
      (fun i => s.v (d, i)) + e + A + fD lab F := by
    funext i
    simp only [Pi.add_apply, h1 i, ↓reduceIte, A]
    grind
  rw [hout]
  refine ⟨fun hc => ?_, fun hs b hv => ?_⟩
  · obtain ⟨hP, hD, -, -⟩ := clean_split hc
    rw [hD, add_zero]
    exact ⟨hA hP, rfl⟩
  · rcases single_split hs with ⟨-, hD, -, -⟩ | ⟨hP, ⟨i, x, y, hD, -, -⟩ | ⟨i, z, hD, -, -⟩⟩
    · rw [hD, add_zero, Near, dec_add_of_syn hv.1, hv.2]
    · have := (hv.add (hA hP)).near_add_sing i x
      rwa [hD, dec_of_syn (hA hP).1, (hA hP).2]
    · rw [hD, add_zero, Near, dec_add_of_syn hv.1, hv.2]

end Halves

end CSSTower
