/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.TwoLines.WordPlacement
import FTQCLean.FT.NearestNeighbor.SafeSwap.Wires
import FTQCLean.FT.Universal.Program.SharpWord

/-!
# The program of a word read at the end, on wires in cells

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.2.2. The program
`FProg.wordProg gl r` of a Clifford + `T` word whose register is read at the end has the locations
of the program of the word with final measurements, without the latter, at the same steps
(`FProg.gLab`). So it is placed in cells as that one (`CRec.inCells_auProg`): the ancilla, the
factory and the records of a gate of step `s` are in the cell of its first qubit, in the copy
`s mod (82 r + 2)`, during the steps `6 s + 1, …, 6 s + 490 r + 9`. The copies of the places are
wires that serve the gates of one step after another, so that the number of wires of a cell does
not depend on the length of the word.

## Main definitions

* `HilbertMB.MemTower.FProg.gTime`: the schedule of the program.
* `HilbertMB.MemTower.FProg.winLo`, `HilbertMB.MemTower.FProg.winHi`: the windows of its qubits.

## Main statements

* `HilbertMB.MemTower.FProg.inWindows_wordProg`: **the program of a local word in time steps is a
  circuit in cells of wires**.
-/

open Finset

namespace HilbertMB

namespace MemTower

namespace FProg

open HilbertStrip CSSTower MTower MInj DistillTower MagicRealize CDist MemEC CRec

/-! ### The records a location reads -/

section Records

variable {Out : Type} (A : FCircuit Out)

/-- **A location of the program reads the records its flag depends on.** -/
theorem readsOn_trOp (θ : A.C.L → ℕ) {x : A.C.L × Op A.C.Q} {p : QK (UQ A) × ℕ}
    (hp : p ∈ (trOp A x).zip (trTs A θ x)) :
    p.1.ReadsOn {z | ∃ w, z = .inr (some w) ∧ ¬ PhIndep A.ph w x.1} := by
  refine QK.readsOn_of_forall_ne fun u hu => ?_
  by_cases hw : ∃ w, u = .inr (some w)
  · obtain ⟨w, rfl⟩ := hw
    refine (mem_zip_trOp A θ hp).2.2.2.2 w ?_
    by_contra h
    exact hu ⟨w, rfl, h⟩
  · obtain ⟨l, op⟩ := x
    have hp' := (List.of_mem_zip hp).1
    cases op with
    | prep q =>
      obtain h : p.1 = _ := by simpa [trOp] using hp'
      rw [h]
      exact QK.readsOn_prep _ _
    | cnot a b _ =>
      obtain h : p.1 = _ := by simpa [trOp] using hp'
      rw [h]
      exact QK.readsOn_cx _ _ _
    | meas q =>
      have h : p.1 = .cx (.inl q) (.inr (some l)) ∨ p.1 = .measZ (.inr (some l)) := by
        simpa [trOp] using hp'
      rcases h with h | h <;> rw [h]
      · exact QK.readsOn_cx _ _ _
      · exact QK.readsOn_measZ _ _
    | wait q =>
      cases hh : A.had (fun _ => false) l
      · obtain h : p.1 = _ := by simpa [trOp, hh] using hp'
        rw [h]
        refine QK.readsOn_phase _ fun m m' hm => ?_
        have he : recOf A m = recOf A m' := by
          funext v
          simp only [recOf]
          rw [hm (.inr (some v)) fun e => hw ⟨v, e.symm⟩]
        rw [he]
      · obtain h : p.1 = _ := by simpa [trOp, hh] using hp'
        rw [h]
        exact QK.readsOn_had _ _

/-- **The records a location of the program reads**: none, or those the flag of its location in the
circuit depends on. -/
theorem readsOn_of_mem_progSt {J : Finset A.C.Q} {θ : A.C.L → ℕ} {p : QK (UQ A) × ℕ}
    (hp : p ∈ progSt A J θ) : (∀ S, p.1.ReadsOn S) ∨ ∃ x ∈ A.C.prog,
      (2 * θ x.1 + 2 ≤ p.2 ∧ p.2 ≤ 2 * θ x.1 + 3) ∧
        p.1.ReadsOn {z | ∃ w, z = .inr (some w) ∧ ¬ PhIndep A.ph w x.1} := by
  rw [progSt_eq] at hp
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  rcases hp with (⟨u, -, rfl⟩ | ⟨x, hx, h⟩) | rfl | rfl
  · refine Or.inl fun S => ?_
    unfold resetK
    dsimp only
    split_ifs
    · exact QK.readsOn_inj _ _
    · exact QK.readsOn_prep _ _
  · have := mem_zip_trOp A θ h
    exact Or.inr ⟨x, hx, ⟨this.1, this.2.1⟩, readsOn_trOp A θ h⟩
  · exact Or.inl fun S => QK.readsOn_phase _ fun _ _ _ => rfl
  · exact Or.inl fun S => QK.readsOn_phase _ fun _ _ _ => rfl

end Records

/-! ### The word without its final measurements -/

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The locations of the consumer without its final measurements among those with them. -/
def consEmb (g : Fin k → RGate ι) : (gcons g).C.L →
    TIdx g ⊕ ((ι ⊕ CIdx g) ⊕ (Fin k × Fin 3 ⊕ ι)) :=
  Sum.map id (Sum.map id Sum.inl)

/-- **The program of the consumer without its final measurements** is a part of its program. -/
theorem sublist_consProg (g : Fin k → RGate ι) :
    ((gcons g).C.prog.map fun x => (consEmb g x.1, x.2)).Sublist (consProg g) := by
  have e : ∀ {α β : Type} (f : α → β) (l₁ l₂ l₃ : List α),
      (l₁ ++ (l₂ ++ l₃)).map f = l₁.map f ++ (l₂.map f ++ l₃.map f) := by simp
  rw [prog_gcons]
  refine Eq.mpr (congrArg (fun l => List.Sublist l _) (e _ _ _ _)) ?_
  simp only [waitPre, prepPre, gprog, List.map_map, consProg]
  have s : ∀ {α β γ : Type} (f : α → β) (f' : β → γ) (h : α → γ) (l : List α),
      (∀ a, f' (f a) = h a) → ((l.map f).map f').Sublist (l.map h) := by
    intro α β γ f f' h l hh
    rw [List.map_map, show f' ∘ f = h from funext hh]
  exact (s _ _ _ _ fun _ => rfl).append ((s _ _ _ _ fun _ => rfl).append
    ((s _ _ _ _ fun _ => rfl).trans (List.sublist_append_left _ _)))

/-- The flags of the consumer read only the records of their own gate. -/
theorem phIndep_gcons {g : Fin k → RGate ι} {z l : (gcons g).C.L}
    (h : ∀ i jj jj', z = .inr (.inr (i, jj)) → l ≠ .inr (.inr (i, jj'))) :
    PhIndep (gcons g).ph z l := by
  intro κ κ' hκ
  rcases l with r | p | ⟨i, jj⟩
  · rfl
  · rfl
  · change (jj == 2 && (g i).ff (κ (.inr (.inr (i, 1))))) =
      (jj == 2 && (g i).ff (κ' (.inr (.inr (i, 1)))))
    exact congrArg (fun b => jj == 2 && (g i).ff b) (hκ _ fun e => h i 1 jj e.symm rfl)

/-- The flags of the consumer without its final measurements are those of the consumer. -/
theorem phIndep_gcons_of_ccirc {g : Fin k → RGate ι} {z l : (gcons g).C.L}
    (h : PhIndep (ccirc g).ph (consEmb g z) (consEmb g l)) : PhIndep (gcons g).ph z l := by
  intro κ κ' hκ
  have key := h (Sum.elim (κ ∘ Sum.inl) (Sum.elim (κ ∘ Sum.inr ∘ Sum.inl)
      (Sum.elim (κ ∘ Sum.inr ∘ Sum.inr) fun _ => false)))
    (Sum.elim (κ' ∘ Sum.inl) (Sum.elim (κ' ∘ Sum.inr ∘ Sum.inl)
      (Sum.elim (κ' ∘ Sum.inr ∘ Sum.inr) fun _ => false))) fun w hw => by
      rcases w with r | p | c | q
      · exact hκ _ fun e => hw (e ▸ rfl)
      · exact hκ _ fun e => hw (e ▸ rfl)
      · exact hκ _ fun e => hw (e ▸ rfl)
      · rfl
  rcases l with r | p | ⟨i, jj⟩
  · rfl
  · rfl
  · exact key

variable (gl : List (RGate ι)) (σ : Fin gl.length → ℕ) (r : ℕ)

/-- **The steps of the circuit of a word without its final measurements**: those of
`FProg.wordLabTime`. -/
noncomputable def gLab : (gword gl r).C.L → ℕ :=
  compTime (gcons gl.get) (Fac.depth r) (consTime gl.get σ (245 * r) ∘ consEmb gl.get)
    (facTime r) fun i => 3 * σ i.val

variable {gl σ}

/-- **The schedule of the circuit of a word in time steps without its final measurements is
valid.** -/
theorem opSched_gLab (hσ : WSched gl.get σ) :
    OpSched (gword gl r).ph (gLab gl σ r) (gword gl r).C.prog := by
  have hsub := sublist_consProg gl.get
  refine opSched_comp (gcons gl.get) (gmag gl.get) (Fac.depth r) ?_ (opSched_facTime r)
    (facTime_lt r) fun i x hx hq => ?_
  · have h1 := (opSched_consProg hσ (245 * r)).sublist hsub
    rw [List.pairwise_map] at h1
    exact h1.imp fun h hle => ⟨(h hle).1, phIndep_gcons_of_ccirc (h hle).2.1,
      phIndep_gcons_of_ccirc (h hle).2.2⟩
  · have h1 := consTime_tQ_of_mem (σ := σ) (B := 245 * r) i
      (hsub.subset (List.mem_map_of_mem (f := fun x => (consEmb gl.get x.1, x.2)) hx)) hq
    have h2 := h1.1
    dsimp only at h2
    change 3 * σ i.val + 245 * r ≤ consTime gl.get σ (245 * r) (consEmb gl.get x.1)
    omega

/-! ### The word with its final measurements -/

variable (gl)

/-- The word as an adaptive word without measurements. -/
abbrev plainW : Fin gl.length → ALetter ι Empty :=
  fun i => .gate (gl.get i)

/-- The outcomes are not used. -/
abbrev noRead : (ι → F2) → (Empty → F2) → Unit := fun _ _ => ()

/-- The locations of the circuit without final measurements among those of the circuit with them. -/
def labEmb : (gword gl r).C.L → (awCirc (plainW gl) noRead r).C.L :=
  Sum.map id (consEmb gl.get)

variable {gl}

theorem labEmb_injective : Function.Injective (labEmb gl r) := by
  rintro (x | x | x | x) (y | y | y | y) h <;> cases h <;> rfl

/-- The steps of the two circuits are the same. -/
theorem gLab_eq (l : (gword gl r).C.L) :
    gLab gl σ r l = awLabTime (plainW gl) noRead σ r (labEmb gl r l) := by
  rcases l with l | l <;> rfl

/-- **The locations of the circuit without final measurements** are locations of the circuit with
them. -/
theorem mem_awCirc {x : (gword gl r).C.L × Op (gword gl r).C.Q} (hx : x ∈ (gword gl r).C.prog) :
    ((labEmb gl r x.1, x.2) : (awCirc (plainW gl) noRead r).C.L × Op _) ∈
      (awCirc (plainW gl) noRead r).C.prog := by
  rcases DistillTower.mem_compProg hx with ⟨i, ⟨l, op⟩, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · exact mem_facBlk (accirc (plainW gl) noRead) (amag (plainW gl) noRead) (Fac.depth r) (r := i) hy
  · refine List.mem_append_right _ (List.mem_map.2 ⟨(consEmb gl.get y.1, y.2), ?_, rfl⟩)
    rw [prog_accirc]
    exact (sublist_consProg gl.get).subset
      (List.mem_map_of_mem (f := fun x => (consEmb gl.get x.1, x.2)) hy)

/-! ### The qubits of the program -/

variable (gl)

/-- **The qubit of the program with final measurements** for a qubit of the program without them. -/
def qEmb : GQ gl r → AWQ (plainW gl) noRead r :=
  Sum.map id (Option.map (labEmb gl r))

theorem qEmb_injective : Function.Injective (qEmb gl r) :=
  Function.Injective.sumMap Function.injective_id
    (Option.map_injective (labEmb_injective r))

variable {gl}

/-- The raw magic states of the factories of the word. -/
noncomputable abbrev gLeaf (gl : List (RGate ι)) (r : ℕ) : Finset (gword gl r).C.Q :=
  leafSet (gcons gl.get) (gmag gl.get) (Fac.depth r)

/-- **A `CNOT` of the program** is a `CNOT` of the program with final measurements at its step. -/
theorem cx_mem_awCirc {a b : GQ gl r} {t : ℕ}
    (h : ((QK.cx a b, t) : QK (UQ (gword gl r)) × ℕ) ∈
      progSt (gword gl r) (gLeaf gl r) (gLab gl σ r)) :
    (QK.cx (qEmb gl r a) (qEmb gl r b), t) ∈ progSt (awCirc (plainW gl) noRead r)
      (leafSet (accirc (plainW gl) noRead) (amag (plainW gl) noRead) (Fac.depth r))
        (awLabTime (plainW gl) noRead σ r) := by
  rw [progSt_eq]
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ?_))
  rcases cx_of_mem_progSt _ h with ⟨x, hx, c, d, hcd, hop, rfl, rfl, rfl⟩ |
    ⟨x, hx, q, hop, rfl, rfl, rfl⟩
  · refine ⟨_, mem_awCirc r hx, ?_⟩
    rw [gLab_eq]
    dsimp only [trOp, trTs]
    rw [hop]
    exact List.mem_singleton_self _
  · refine ⟨_, mem_awCirc r hx, ?_⟩
    rw [gLab_eq]
    dsimp only [trOp, trTs]
    rw [hop]
    exact List.mem_cons_self

/-! ### The windows -/

/-- **A flag reads only the records of its own gate.** -/
theorem exists_gate_of_not_phIndep {w l : (gword gl r).C.L}
    (h : ¬ PhIndep (gword gl r).ph w l) : ∃ i z z',
      lplace (plainW gl) r (labEmb gl r w) = .inr (i, z) ∧
        lplace (plainW gl) r (labEmb gl r l) = .inr (i, z') := by
  rcases l with ⟨i, l⟩ | l
  · have h1 := mt (phIndep_compPh_inl (gcons gl.get) (Fac.depth r)) h
    push Not at h1
    obtain ⟨l', rfl, -⟩ := h1
    exact ⟨_, _, _, rfl, rfl⟩
  · have h1 := mt (phIndep_compPh_inr (gcons gl.get) (Fac.depth r)) h
    push Not at h1
    obtain ⟨l', rfl, h2⟩ := h1
    have h3 := mt phIndep_gcons h2
    push Not at h3
    obtain ⟨i, jj, jj', rfl, rfl⟩ := h3
    exact ⟨_, _, _, rfl, rfl⟩

variable (gl σ)

/-- **The schedule of the program of a word in time steps** in cells: the resets of the unused
outputs of the factories at the first step of their gate. -/
noncomputable def gTime : Fin (lenG gl r + 2) → ℕ :=
  cleanTime (gword gl r) (gLeaf gl r) (gLab gl σ r) (gateReset (plainW gl) noRead σ r)

/-- The place of a qubit of the program. -/
def gPlace (u : GQ gl r) : Option ((ι × Fin 3) ⊕ (Fin gl.length × GLoc r)) :=
  place (plainW gl) noRead r (qEmb gl r u)

/-- **The first step of a qubit of the program**: that of its gate. -/
def winLo (u : GQ gl r) : ℕ :=
  (gPlace gl r u).elim 0 (Sum.elim (fun _ => 0) fun x => 6 * σ x.1 + 1)

/-- **The last step of a qubit of the program**: that of its gate, or the last step of all for a
qubit that belongs to the register. -/
noncomputable def winHi (u : GQ gl r) : ℕ :=
  (gPlace gl r u).elim (univ.sup (gTime gl σ r)) (Sum.elim (fun _ => univ.sup (gTime gl σ r))
    fun x => 6 * σ x.1 + 490 * r + 9)

variable {gl σ}

/-- **The window of a gate**: the locations of the program on the places of the gate `i`, and those
that read its records, run from the step `6 σ i + 1` to the step `6 σ i + 490 r + 9`. -/
theorem gTime_window {u : GQ gl r} {i : Fin gl.length} {z : GLoc r}
    (hz : gPlace gl r u = some (.inr (i, z))) {j} (hj : u ∈ (wordProg gl r).blk j) :
    6 * σ i + 1 ≤ gTime gl σ r j ∧ gTime gl σ r j ≤ 6 * σ i + 490 * r + 9 := by
  rcases u with q | _ | l
  · have hz' : qplace (plainW gl) r q = .inr (i, z) := Option.some_injective _ hz
    have := cleanTime_window (A := gword gl r) (J := gLeaf gl r) (θ := gLab gl σ r)
      (f := gateReset (plainW gl) noRead σ r) (lo := 3 * σ i) (hi := 3 * σ i + 245 * r + 3)
      (fun x hx hq => by
        obtain ⟨z', hz''⟩ := lplace_of_mem (plainW gl) noRead r (mem_awCirc r hx) hq hz'
        rw [gLab_eq]
        exact awLabTime_window (plainW gl) noRead σ r _ hz'') (by
        change Sum.elim _ _ (qplace (plainW gl) r q) = _
        rw [hz', Sum.elim_inr]
        exact congrArg some (by ring)) (by omega) hj
    change _ ≤ cleanTime _ _ _ _ _ ∧ cleanTime _ _ _ _ _ ≤ _
    omega
  · exact absurd hz.symm (Option.some_ne_none _)
  · have hz' : lplace (plainW gl) r (labEmb gl r l) = .inr (i, z) := Option.some_injective _ hz
    have h1 := awLabTime_window (plainW gl) noRead σ r _ hz'
    have h2 := step_rec _ (mem_progSt (gword gl r) (gLeaf gl r) (gLab gl σ r) j) hj
    have h3 : gTime gl σ r j = progTime (gword gl r) (gLeaf gl r) (gLab gl σ r) j :=
      cleanTime_inr hj
    rw [h3]
    rw [gLab_eq] at h2
    exact ⟨le_trans (by omega) h2.1, h2.2.trans (by omega)⟩

/-- The steps of the locations on a qubit lie in its window. -/
theorem winLo_le_le_winHi {u : GQ gl r} {j} (hj : u ∈ (wordProg gl r).blk j) :
    winLo gl σ r u ≤ gTime gl σ r j ∧ gTime gl σ r j ≤ winHi gl σ r u := by
  have hB : gTime gl σ r j ≤ univ.sup (gTime gl σ r) := le_sup (mem_univ j)
  unfold winLo winHi
  rcases hz : gPlace gl r u with _ | z | ⟨i, z⟩
  · exact ⟨Nat.zero_le _, hB⟩
  · exact ⟨Nat.zero_le _, hB⟩
  · exact gTime_window r hz hj

/-- **A location reads only the records of the qubits in whose windows it is.** -/
theorem readsOn_wordProg (j : Fin (lenG gl r + 2)) : ((wordProg gl r).kind j).ReadsOn
    {u | winLo gl σ r u ≤ gTime gl σ r j ∧ gTime gl σ r j ≤ winHi gl σ r u} := by
  rcases QSpec.retime_eq_or (prog (gword gl r) (gLeaf gl r))
    (progTime (gword gl r) (gLeaf gl r) (gLab gl σ r))
      (unusedAt (gword gl r) (gateReset (plainW gl) noRead σ r)) j with
    ht | ⟨-, -, -, -, -, h, -⟩
  swap
  · exact h _
  rcases readsOn_of_mem_progSt _ (mem_progSt (gword gl r) (gLeaf gl r) (gLab gl σ r) j) with
    h | ⟨x, hx, h1, h2⟩
  · exact h _
  refine h2.mono ?_
  rintro _ ⟨w, rfl, hw⟩
  obtain ⟨i, z, z', hz, hz'⟩ := exists_gate_of_not_phIndep r hw
  have h3 := awLabTime_window (plainW gl) noRead σ r _ hz'
  rw [← gLab_eq] at h3
  have hp : gPlace gl r (.inr (some w)) = some (.inr (i, z)) := congrArg some hz
  change gTime gl σ r j = _ at ht
  rw [← ht] at h1
  change winLo gl σ r (.inr (some w)) ≤ _ ∧ _ ≤ winHi gl σ r (.inr (some w))
  unfold winLo winHi
  rw [hp]
  simp only [Option.elim, Sum.elim_inr]
  omega

/-! ### The cells -/

variable {b h : ℕ} {c : ι → ℕ} {idx : ι → Fin b}

variable (gl σ c idx)

/-- **The cell of a qubit of the program**: the cell of its register qubit, or of the first qubit of
its gate. -/
def gCell (u : GQ gl r) : ℕ :=
  cellP (plainW gl) noRead c r (qEmb gl r u)

/-- **The offset of a qubit of the program** in its cell. -/
noncomputable def gOff (u : GQ gl r) : Fin (cellW b r) :=
  offP (plainW gl) noRead idx σ r (qEmb gl r u)

variable {gl σ c idx}

omit [Fintype ι] [DecidableEq ι] in
/-- A word in time steps is an adaptive word in time steps without measurements. -/
theorem awSched_plainW (hσ : WSched gl.get σ) : AWSched (plainW gl) σ :=
  ⟨hσ, fun _ _ _ _ _ => rfl⟩

/-- **The program of a local word in time steps is a circuit in cells of wires**
(Section 15.2.2). -/
theorem inWindows_wordProg (hσ : WSched gl.get σ) (hc : Function.Injective fun j => (c j, idx j))
    (hloc : WordLocal c h gl.get σ) (r : ℕ) :
    (wordProg gl r).InWindows (gTime gl σ r) (gCell gl r c) (gOff gl σ r idx) h
      (winLo gl σ r) (winHi gl σ r) := by
  have hS : (wordProg gl r).IsSched (gTime gl σ r) := isSched_cleanTime (opSched_gLab r hσ) _
  have key : ∀ j x y, (wordProg gl r).kind j = .cx x y →
      (QK.cx (qEmb gl r x) (qEmb gl r y), gTime gl σ r j) ∈ progSt (awCirc (plainW gl) noRead r)
        (leafSet (accirc (plainW gl) noRead) (amag (plainW gl) noRead) (Fac.depth r))
          (awLabTime (plainW gl) noRead σ r) := by
    intro j x y hj
    have hp := mem_progSt (gword gl r) (gLeaf gl r) (gLab gl σ r) j
    have ht : gTime gl σ r j = progTime (gword gl r) (gLeaf gl r) (gLab gl σ r) j :=
      cleanTime_cx hj
    change ((wordProg gl r).kind j, _) ∈ _ at hp
    rw [hj, ← ht] at hp
    exact cx_mem_awCirc r hp
  refine ⟨hS, ⟨fun j q hq => winLo_le_le_winHi r hq, readsOn_wordProg r, fun u u' hne he => ?_⟩,
    fun j x y hj => walkDist_cellP_le (plainW gl) noRead hloc (key j x y hj),
    fun j j' x y x' y' hne ht hj hj' hxy hxy' => ?_⟩
  · have h1 := (gOff gl σ r idx u).isLt
    have h2 := (gOff gl σ r idx u').isLt
    have hcell : gCell gl r c u = gCell gl r c u' := by
      have := congrArg (· / cellW b r) he
      simpa only [Nat.mul_add_div (Nat.zero_lt_of_lt h1), Nat.div_eq_of_lt h1,
        Nat.div_eq_of_lt h2, add_zero] using this
    have hoff : gOff gl σ r idx u = gOff gl σ r idx u' := by
      rw [hcell] at he
      exact Fin.ext (Nat.add_left_cancel he)
    rcases eq_or_window (plainW gl) noRead (awSched_plainW hσ) hc hcell hoff with
      h3 | ⟨i, z, i', z', h3, h4, h5⟩
    · exact absurd (qEmb_injective gl r h3) hne
    · change gPlace gl r u = _ at h3
      change gPlace gl r u' = _ at h4
      unfold winLo winHi
      rw [h3, h4]
      simp only [Option.elim, Sum.elim_inr]
      omega
  · refine colSep_cellP (plainW gl) noRead hloc (key j x y hj) (key j' x' y' hj') ?_ ht hxy hxy'
    intro e
    obtain rfl := qEmb_injective gl r e
    have hm : x ∈ (wordProg gl r).blk j := by simp [QSpec.blk, hj, QK.supp, QK.op, QOp.supp]
    have hm' : x ∈ (wordProg gl r).blk j' := by simp [QSpec.blk, hj', QK.supp, QK.op, QOp.supp]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact disjoint_left.1 (hS j j' hlt ht.ge).1 hm hm'
    · exact disjoint_left.1 (hS j' j hlt ht.le).1 hm' hm

end Word

end FProg

end MemTower

end HilbertMB
