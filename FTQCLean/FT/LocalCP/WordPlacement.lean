/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalCP.Parallel
import FTQCLean.FT.Universal.CrBook
import FTQCLean.FT.Universal.LinWord

/-!
# The program of an adaptive word placed in cells on a line

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.2.2. An adaptive word
in time steps, whose register qubits sit in cells on a line, has `CNOT`s between cells only where
its own `CNOT`s join two cells (`CRec.WordLocal`). Its program with `r` rounds of distillation keeps
this property: the ancilla, the factory and the records of a gate are put into the cell of its first
qubit. A cell has `82 r + 2` copies of the places of one gate, used in turn by the gates of
successive steps, so that a gate finds its places free although its factory runs for about `82 r`
steps of the word.

So the gates of one step of the word run at the same steps of the program, factories included, and
the program of a word in time steps is a circuit in cells (`QSpec.InCells`) at the schedule of
`CRec.awordTime`, only the resets of the unused outputs of the factories moved.

## Main definitions

* `CRec.WordLocal`: a word in time steps with gates local on a line of cells.
* `CRec.LayersLocal`: a circuit in time steps local on a line.
* `CRec.cellP`, `CRec.offP`: the cell and the offset of a qubit of the program.
* `CRec.cellTime`: the schedule of the program.

## Main statements

* `CRec.wordLocal_layerWord`: the compiled word of a circuit local on a line is local.
* `CRec.inCells_auProg`: the program of a local word in time steps is a circuit in cells.
-/

open Finset

namespace HilbertMB.MemTower.FProg

open HilbertStrip CSSTower MTower MemEC

variable {Out : Type} (A : FCircuit Out)

/-- **The steps on a record qubit**: within three steps of its location. -/
theorem step_rec {J : Finset A.C.Q} {θ : A.C.L → ℕ} {p : QK (UQ A) × ℕ} (hp : p ∈ progSt A J θ)
    {l : A.C.L} (hl : .inr (some l) ∈ p.1.supp) : 2 * θ l + 1 ≤ p.2 ∧ p.2 ≤ 2 * θ l + 3 := by
  rcases mem_progSt_supp A hp hl with h | ⟨x, -, hx⟩ | ⟨h, -⟩
  · simp only [resetT] at h
    omega
  · obtain ⟨h1, h2, h3, -⟩ := mem_zip_trOp A θ hx
    rcases h3 _ hl with ⟨q, -, e, -⟩ | e
    · exact absurd e Sum.inr_ne_inl
    · obtain rfl : l = x.1 := Option.some_injective _ (Sum.inr_injective e)
      omega
  · simp at h

/-- **The location of the program on a qubit without a location in the circuit** is its reset. -/
theorem eq_reset_of_unused {J : Finset A.C.Q} {θ : A.C.L → ℕ} {p : QK (UQ A) × ℕ}
    (hp : p ∈ progSt A J θ) {q : A.C.Q} (hq : .inl q ∈ p.1.supp)
    (hu : ∀ x ∈ A.C.prog, q ∉ x.2.supp) : p.1 = .prep (.inl q) ∨ p.1 = .inj (.inl q) := by
  rw [progSt_eq] at hp
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false] at hp
  rcases hp with (⟨u', -, rfl⟩ | ⟨x, hx, h⟩) | rfl | rfl
  · rw [supp_resetK, Finset.mem_singleton] at hq
    subst hq
    unfold resetK
    dsimp only
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · rcases (mem_zip_trOp A θ h).2.2.1 _ hq with ⟨q', hq', e, -⟩ | e
    · exact absurd (Sum.inl_injective e ▸ hq') (hu x hx)
    · exact absurd e Sum.inl_ne_inr
  · rw [QK.supp_idle, Finset.mem_singleton] at hq
    exact absurd hq Sum.inl_ne_inr
  · rw [QK.supp_idle, Finset.mem_singleton] at hq
    exact absurd hq Sum.inl_ne_inr

/-- **The `CNOT`s of the program**: those of the circuit at their steps, and one from the qubit to
the record qubit for every measurement. -/
theorem cx_of_mem_progSt {J : Finset A.C.Q} {θ : A.C.L → ℕ} {a b : UQ A} {t : ℕ}
    (hp : (QK.cx a b, t) ∈ progSt A J θ) :
    (∃ x ∈ A.C.prog, ∃ c d h, x.2 = .cnot c d h ∧ a = .inl c ∧ b = .inl d ∧ t = 2 * θ x.1 + 2) ∨
      ∃ x ∈ A.C.prog, ∃ q, x.2 = .meas q ∧ a = .inl q ∧ b = .inr (some x.1) ∧
        t = 2 * θ x.1 + 2 := by
  rw [progSt_eq] at hp
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_nil_iff,
    or_false, Prod.mk.injEq] at hp
  rcases hp with (⟨u', -, h, -⟩ | ⟨x, hx, h⟩) | ⟨h, -⟩ | ⟨h, -⟩
  · unfold resetK at h
    split_ifs at h
  · obtain ⟨l, op⟩ := x
    cases op with
    | prep q => simp [trOp, trTs] at h
    | cnot c d hcd =>
      simp only [trOp, trTs, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
        Prod.mk.injEq, QK.cx.injEq] at h
      exact Or.inl ⟨_, hx, c, d, hcd, rfl, h.1.1, h.1.2, h.2⟩
    | meas q =>
      simp only [trOp, trTs, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
        List.mem_nil_iff, or_false, Prod.mk.injEq, QK.cx.injEq, reduceCtorEq, false_and] at h
      exact Or.inr ⟨_, hx, q, rfl, h.1.1, h.1.2, h.2⟩
    | wait q => cases hh : A.had (fun _ => false) l <;> simp [trOp, trTs, hh] at h
  · simp [QK.idle] at h
  · simp [QK.idle] at h

/-! ### Moved resets -/

open Classical in
/-- **The qubits whose reset is moved**: a qubit `q` without a location in the circuit, to the step
`f q`. -/
noncomputable def unusedAt (f : A.C.Q → Option ℕ) : UQ A → Option ℕ :=
  Sum.elim (fun q => if ∃ y ∈ A.C.prog, q ∈ y.2.supp then none else f q) fun _ => none

/-- **The schedule of a program with moved resets**: a qubit `q` without a location in the circuit
is reset at the step `f q`. -/
noncomputable def cleanTime (J : Finset A.C.Q) (θ : A.C.L → ℕ) (f : A.C.Q → Option ℕ) :
    Fin ((progKs A J).length + 2) → ℕ :=
  (prog A J).retime (progTime A J θ) (unusedAt A f)

variable {A} {J : Finset A.C.Q} {θ : A.C.L → ℕ} {f : A.C.Q → Option ℕ}

/-- **A qubit with a moved reset has no other location.** -/
theorem eq_of_unusedAt (hθ : OpSched A.ph θ A.C.prog) (u : UQ A) (t : ℕ)
    (h : unusedAt A f u = some t) (j j') (hj : u ∈ (prog A J).blk j)
    (hj' : u ∈ (prog A J).blk j') : j = j' := by
  rcases u with q | o
  swap
  · exact absurd h.symm (Option.some_ne_none t)
  have hu : ∀ y ∈ A.C.prog, q ∉ y.2.supp := fun y hy hq => by
    rw [unusedAt, Sum.elim_inl, ite_eq_left ⟨y, hy, hq⟩] at h
    exact absurd h.symm (Option.some_ne_none t)
  have key : ∀ j, .inl q ∈ (prog A J).blk j → progTime A J θ j = 2 * firstT θ A.C.prog q + 1 := by
    intro j hj
    rcases step_inl _ (mem_progSt _ _ θ j) hj with h | ⟨x, hx, hq, -⟩
    · exact h
    · exact absurd hq (hu x hx)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact Finset.disjoint_left.1
      (isSched_progTime A J hθ j j' hlt (by rw [key j hj, key j' hj'])).1 hj hj'
  · exact Finset.disjoint_left.1
      (isSched_progTime A J hθ j' j hlt (by rw [key j hj, key j' hj'])).1 hj' hj

/-- **The schedule with moved resets is valid.** -/
theorem isSched_cleanTime (hθ : OpSched A.ph θ A.C.prog) (f : A.C.Q → Option ℕ) :
    (prog A J).IsSched (cleanTime A J θ f) :=
  QSpec.isSched_retime (isSched_progTime A J hθ) (eq_of_unusedAt hθ)

/-- The `CNOT`s are not moved. -/
theorem cleanTime_cx {a b : UQ A} {j} (hj : (prog A J).kind j = .cx a b) :
    cleanTime A J θ f j = progTime A J θ j := by
  unfold cleanTime QSpec.retime
  rw [hj]

/-- The locations on a record qubit are not moved. -/
theorem cleanTime_inr {o : Option A.C.L} {j} (hj : .inr o ∈ (prog A J).blk j) :
    cleanTime A J θ f j = progTime A J θ j :=
  QSpec.retime_eq_of_none hj rfl

/-- **The window of a qubit of the circuit**: if its locations have the steps `lo, …, hi`, and its
reset is moved to `2 lo + 1` when it has none, the locations of the program on it run from the step
`2 lo + 1` to the step `2 hi + 2`. -/
theorem cleanTime_window {q : A.C.Q} {lo hi : ℕ}
    (hw : ∀ x ∈ A.C.prog, q ∈ x.2.supp → lo ≤ θ x.1 ∧ θ x.1 ≤ hi) (hf : f q = some (2 * lo + 1))
    (hle : lo ≤ hi) {j} (hj : .inl q ∈ (prog A J).blk j) :
    2 * lo + 1 ≤ cleanTime A J θ f j ∧ cleanTime A J θ f j ≤ 2 * hi + 2 := by
  have hp := mem_progSt A J θ j
  by_cases hu : ∃ y ∈ A.C.prog, q ∈ y.2.supp
  · have hm : unusedAt A f (.inl q) = none := by
      rw [unusedAt, Sum.elim_inl, ite_eq_left hu]
    rw [cleanTime, QSpec.retime_eq_of_none hj hm]
    rcases step_inl _ hp hj with h | ⟨x, hx, hq, h⟩
    · obtain ⟨y, hy, hq⟩ := hu
      obtain ⟨⟨x₀, hx₀, hq₀, e⟩, -⟩ := firstT_spec θ hy hq
      have := hw x₀ hx₀ hq₀
      change progTime A J θ j = _ at h
      rw [h, e]
      omega
    · have := hw x hx hq
      change progTime A J θ j = _ at h
      rw [h]
      omega
  · have hm : unusedAt A f (.inl q) = some (2 * lo + 1) := by
      rw [unusedAt, Sum.elim_inl, ite_eq_right hu, hf]
    have hr := eq_reset_of_unused _ hp hj fun x hx hq => hu ⟨x, hx, hq⟩
    have ht : cleanTime A J θ f j = 2 * lo + 1 := by
      unfold cleanTime QSpec.retime
      change (prog A J).kind j = _ ∨ (prog A J).kind j = _ at hr
      rcases hr with hr | hr <;> rw [hr] <;> exact congrArg (Option.getD · _) hm
    omega

end HilbertMB.MemTower.FProg

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist MemEC

variable {ι R : Type} {k : ℕ}

/-- **The first qubit of a gate.** -/
def gbase : RGate ι → ι
  | .had j => j
  | .t j => j
  | .tdg j => j
  | .cx c _ _ => c

theorem gbase_mem (a : RGate ι) : gbase a ∈ gateQs a := by
  cases a <;> simp [gbase, gateQs]

/-- **A word in time steps with gates local on a line of cells** (Section 15.2.2), the qubit `j` in
the cell `c j`: the qubits of a `CNOT` are at most `h` cells apart, and the cells between the qubits
of two `CNOT`s of one step do not meet, `CNOT`s within a cell excepted. -/
def WordLocal (c : ι → ℕ) (h : ℕ) (g : Fin k → RGate ι) (σ : Fin k → ℕ) : Prop :=
  (∀ i a b hab, g i = .cx a b hab → walkDist c a b ≤ h) ∧
    ∀ i i' a b hab a' b' hab', i ≠ i' → σ i = σ i' → g i = .cx a b hab → g i' = .cx a' b' hab' →
      c a ≠ c b → c a' ≠ c b' → QSpec.ColSep c a b a' b'

/-- Two gates with their steps whose `CNOT`s between cells at one step do not meet. -/
def SepOrd (c : ι → ℕ) (p q : RGate ι × ℕ) : Prop :=
  ∀ a b hab a' b' hab', p.2 = q.2 → p.1 = .cx a b hab → q.1 = .cx a' b' hab' →
    c a ≠ c b → c a' ≠ c b' → QSpec.ColSep c a b a' b'

/-- Gates at distinct steps satisfy `SepOrd`. -/
theorem sepOrd_of_lt {c : ι → ℕ} {p q : RGate ι × ℕ} (h : p.2 < q.2) : SepOrd c p q :=
  fun _ _ _ _ _ _ he => absurd he h.ne

/-- **The gates of two instructions**, one to the left of the other if they act on several qubits
each, satisfy `SepOrd`. -/
theorem sepOrd_of_foot {J : Type} {pos : J → ℕ} {f : ι → J} {F F' : Finset J} {p q : RGate ι × ℕ}
    (hF : ∀ x ∈ gateQs p.1, f x ∈ F) (hF' : ∀ x ∈ gateQs q.1, f x ∈ F')
    (h : 1 < F.card → 1 < F'.card →
      (∀ x ∈ F, ∀ y ∈ F', pos x < pos y) ∨ ∀ x ∈ F, ∀ y ∈ F', pos y < pos x) :
    SepOrd (pos ∘ f) p q := by
  intro a b hab a' b' hab' _ hp hq hne hne'
  rw [hp] at hF
  rw [hq] at hF'
  have ha := hF a (by simp [gateQs])
  have hb := hF b (by simp [gateQs])
  have ha' := hF' a' (by simp [gateQs])
  have hb' := hF' b' (by simp [gateQs])
  rcases h (Finset.one_lt_card.2 ⟨_, ha, _, hb, fun e => hne (congrArg pos e)⟩)
    (Finset.one_lt_card.2 ⟨_, ha', _, hb', fun e => hne' (congrArg pos e)⟩) with h3 | h3
  · left
    exact max_lt (lt_min (h3 _ ha _ ha') (h3 _ ha _ hb')) (lt_min (h3 _ hb _ ha') (h3 _ hb _ hb'))
  · right
    exact max_lt (lt_min (h3 _ ha _ ha') (h3 _ hb _ ha')) (lt_min (h3 _ ha _ hb') (h3 _ hb _ hb'))

/-- **A word given by a list of letters and a list of steps is local on a line of cells** if its
`CNOT`s are, and every two letters with their steps satisfy `SepOrd`. -/
theorem wordLocal_of_pairwise {α : Type} {F : α → RGate ι} {gl : List α} {S : List ℕ}
    {c : ι → ℕ} {h : ℕ} (hS : S.length = gl.length)
    (hn : ∀ i a b hab, F (gl.get i) = .cx a b hab → walkDist c a b ≤ h)
    (hP : (gl.zip S).Pairwise fun p q => SepOrd c (F p.1, p.2) (F q.1, q.2)) :
    WordLocal c h (fun i => F (gl.get i)) fun i => S.getD i.val 0 := by
  have key : ∀ i i' : Fin gl.length, i < i' →
      SepOrd c (F (gl.get i), S.getD i.val 0) (F (gl.get i'), S.getD i'.val 0) := by
    intro i i' hlt
    have hi : i.val < (gl.zip S).length := by simp [hS]
    have hi' : i'.val < (gl.zip S).length := by simp [hS]
    have h := List.pairwise_iff_getElem.mp hP i i' hi hi' hlt
    simp only [List.getElem_zip] at h
    rwa [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  refine ⟨hn, fun i i' a b hab a' b' hab' hne he hs hs' hx hx' => ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact key i i' hlt a b hab a' b' hab' he hs hs' hx hx'
  · exact (key i' i hlt a' b' hab' a b hab he.symm hs' hs hx' hx).symm

/-! ### Ideal circuits local on a line -/

/-- **A circuit in time steps local on a line**, the qubit `x` at the place `pos x`: the qubits of
an instruction are at most `h` places apart, and of two instructions of one step on several qubits
each, one is to the left of the other. -/
def LayersLocal {α : Type} (foot : α → Finset ι) (pos : ι → ℕ) (h : ℕ) (c : List (List α)) :
    Prop :=
  ∀ L ∈ c, (∀ a ∈ L, ∀ x ∈ foot a, ∀ y ∈ foot a, pos x ≤ pos y + h) ∧
    L.Pairwise fun a a' => 1 < (foot a).card → 1 < (foot a').card →
      (∀ x ∈ foot a, ∀ y ∈ foot a', pos x < pos y) ∨ ∀ x ∈ foot a, ∀ y ∈ foot a', pos y < pos x

/-- **Gates on one qubit or two neighbouring qubits are local on the line** (`h = 1`): two gates of
one step act on disjoint pairs of neighbours, so one is to the left of the other. -/
theorem layersLocal_of_neighbours {α : Type} {foot : α → Finset ι} {c : List (List α)}
    (hd : LayersDisj foot c) {pos : ι → ℕ} (hpos : Function.Injective pos)
    (hc : ∀ L ∈ c, ∀ a ∈ L, ∃ i, ∀ x ∈ foot a, pos x = i ∨ pos x = i + 1) :
    LayersLocal foot pos 1 c := by
  intro L hL
  refine ⟨fun a ha x hx y hy => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := hc L hL a ha
    have := hi x hx
    have := hi y hy
    omega
  · refine (List.pairwise_iff_forall_sublist.2 fun {a a'} hs => ?_)
    have hmem : a ∈ L ∧ a' ∈ L := ⟨hs.subset (by simp), hs.subset (by simp)⟩
    have hd := List.pairwise_iff_forall_sublist.1 (hd L hL) hs
    intro h1 h1'
    have both : ∀ b ∈ L, 1 < (foot b).card → ∃ i, (∃ x ∈ foot b, pos x = i) ∧
        (∃ x ∈ foot b, pos x = i + 1) ∧ ∀ x ∈ foot b, pos x = i ∨ pos x = i + 1 := by
      intro b hb hcard
      obtain ⟨i, hi⟩ := hc L hL b hb
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 hcard
      have hne : pos x ≠ pos y := hpos.ne hxy
      rcases hi x hx with h | h <;> rcases hi y hy with h' | h'
      · exact absurd (h.trans h'.symm) hne
      · exact ⟨i, ⟨x, hx, h⟩, ⟨y, hy, h'⟩, hi⟩
      · exact ⟨i, ⟨y, hy, h'⟩, ⟨x, hx, h⟩, hi⟩
      · exact absurd (h.trans h'.symm) hne
    obtain ⟨i, ⟨x₀, hx₀, e₀⟩, ⟨x₁, hx₁, e₁⟩, hi⟩ := both a hmem.1 h1
    obtain ⟨i', ⟨y₀, hy₀, f₀⟩, ⟨y₁, hy₁, f₁⟩, hi'⟩ := both a' hmem.2 h1'
    have hne : ∀ x ∈ foot a, ∀ y ∈ foot a', pos x ≠ pos y := fun x hx y hy he =>
      Finset.disjoint_left.1 hd hx (hpos he ▸ hy)
    have g1 := hne x₀ hx₀ y₀ hy₀
    have g2 := hne x₀ hx₀ y₁ hy₁
    have g3 := hne x₁ hx₁ y₀ hy₀
    rcases lt_or_gt_of_ne (show i ≠ i' by omega) with hlt | hlt
    · left
      intro x hx y hy
      have := hi x hx
      have := hi' y hy
      omega
    · right
      intro x hx y hy
      have := hi x hx
      have := hi' y hy
      omega

/-- **A circuit run one instruction at a time** acts on disjoint qubits at every step. -/
theorem layersDisj_singletons {α : Type} (foot : α → Finset ι) (l : List α) :
    LayersDisj foot (l.map fun a => [a]) := by
  intro L hL
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hL
  exact List.pairwise_singleton _ _

/-- **A circuit on `q` places run one instruction at a time** is local on the line, with the range
`q - 1` (Proposition 15.3). -/
theorem layersLocal_singletons {α : Type} (foot : α → Finset ι) (l : List α) {pos : ι → ℕ} {q : ℕ}
    (hpos : ∀ x, pos x < q) : LayersLocal foot pos (q - 1) (l.map fun a => [a]) := by
  intro L hL
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hL
  refine ⟨fun _ _ x _ y _ => ?_, List.pairwise_singleton _ _⟩
  have := hpos x
  omega

/-- The instructions of a circuit run one at a time. -/
theorem flatten_singletons {α : Type} (l : List α) : (l.map fun a => [a]).flatten = l := by
  rw [← List.flatMap_def, List.flatMap_singleton']

/-- **The compiled word of a circuit in time steps local on a line** is local on the line. -/
theorem wordLocal_layerWord {G : Type} {κ : G → Type} [∀ g, Fintype (κ g)]
    {w : ∀ g, List (RGate (κ g))} {L : ℕ} (hw : ∀ g, (w g).length ≤ L)
    {c : List (List (Σ g, κ g ↪ ι))} {pos : ι → ℕ} {h : ℕ} (hc : LayersLocal gFoot pos h c) :
    WordLocal pos h (layerWord w c).get (layerSched w L c) := by
  refine wordLocal_of_pairwise (F := id) (length_layerSteps w L c) (fun i a b hab hi => ?_) ?_
  · obtain ⟨t, ht, x, hx, j, -, a', -, ha⟩ := exists_of_layerWord w L c i
    have hL : c.getD t [] ∈ c := by
      rw [List.getD_eq_getElem _ _ ht]
      exact List.getElem_mem ht
    have hf : ∀ q ∈ gateQs (.cx a b hab), q ∈ gFoot x := fun q hq =>
      mem_gFoot_of_mem_gateQs (a := a') (by rwa [← ha, show (layerWord w c).get i = _ from hi])
    have h1 := (hc _ hL).1 x hx _ (hf a (by simp [gateQs])) _ (hf b (by simp [gateQs]))
    have h2 := (hc _ hL).1 x hx _ (hf b (by simp [gateQs])) _ (hf a (by simp [gateQs]))
    simp only [walkDist]
    rcases le_total (pos a) (pos b) with h3 | h3 <;> omega
  · rw [zip_layerWord_layerSteps, List.pairwise_flatMap]
    refine ⟨fun Lt hLt => ?_, ?_⟩
    · have hLc : Lt.1 ∈ c := by
        rw [← List.zipIdx_map_fst 0 c]
        exact List.mem_map_of_mem hLt
      rw [List.pairwise_flatMap]
      refine ⟨fun x _ => ?_, (hc _ hLc).2.imp ?_⟩
      · have hP : ((((w x.1).map (rmap x.2)).zip ((List.range (w x.1).length).map
            fun j => Lt.2 * L + j)).map Prod.snd).Pairwise (· < ·) := by
          rw [List.map_snd_zip (by simp)]
          exact List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h => by omega)
        exact (List.pairwise_map.mp hP).imp sepOrd_of_lt
      · rintro x x' hxx' ⟨a, s⟩ hp ⟨b, s'⟩ hq
        obtain ⟨a', -, rfl⟩ := List.mem_map.mp (List.of_mem_zip hp).1
        obtain ⟨b', -, rfl⟩ := List.mem_map.mp (List.of_mem_zip hq).1
        exact sepOrd_of_foot (f := id) (fun _ h => mem_gFoot_of_mem_gateQs h)
          (fun _ h => mem_gFoot_of_mem_gateQs h) hxx'
    · have hP : (c.zipIdx.map Prod.snd).Pairwise (· < ·) := by
        rw [List.zipIdx_map_snd]
        exact List.pairwise_lt_range'
      refine (List.pairwise_map.mp hP).imp ?_
      rintro Lt Lt' hlt ⟨a, s⟩ hp ⟨b, s'⟩ hq
      refine sepOrd_of_lt ?_
      obtain ⟨x, -, hx⟩ := List.mem_flatMap.mp hp
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.of_mem_zip hx).2
      obtain ⟨x', -, hx'⟩ := List.mem_flatMap.mp hq
      obtain ⟨j', -, rfl⟩ := List.mem_map.mp (List.of_mem_zip hx').2
      have h1 := (List.mem_range.mp hj).trans_le (hw x.1)
      have h2 : (Lt.2 + 1) * L ≤ Lt'.2 * L := Nat.mul_le_mul_right L hlt
      rw [Nat.add_mul, one_mul] at h2
      dsimp only [id]
      omega

/-! ### The places -/

/-- **The places of one gate**: the ancilla, the records of the input wait and of the preparation,
the records of the three locations of the gadget, the qubits and the records of the factory. -/
abbrev GLoc (r : ℕ) : Type :=
  (Fin 3 ⊕ Fin 3) ⊕ ((Fac.depth r).Q ⊕ (Fac.depth r).L)

variable [Fintype ι] [DecidableEq ι] [DecidableEq R] (g : Fin k → ALetter ι R)
  {Out : Type} (rd : (ι → F2) → (R → F2) → Out)

/-- **The place of a qubit of the circuit**: a register qubit, or a place of a gate. -/
def qplace (r : ℕ) : (ι ⊕ Fin k) ⊕ (TIdx (sh g) × (Fac.depth r).Q) →
    (ι × Fin 3) ⊕ (Fin k × GLoc r)
  | .inl (.inl j) => .inl (j, 0)
  | .inl (.inr i) => .inr (i, .inl (.inl 0))
  | .inr (i, q) => .inr (i.val, .inr (.inl q))

/-- **The place of the record qubit of a location of the circuit.** -/
def lplace (r : ℕ) : (TIdx (sh g) × (Fac.depth r).L) ⊕
      (TIdx (sh g) ⊕ ((ι ⊕ CIdx (sh g)) ⊕ (Fin k × Fin 3 ⊕ ι))) →
    (ι × Fin 3) ⊕ (Fin k × GLoc r)
  | .inl (i, l) => .inr (i.val, .inr (.inr l))
  | .inr (.inl i) => .inr (i.val, .inl (.inl 1))
  | .inr (.inr (.inl (.inl j))) => .inl (j, 1)
  | .inr (.inr (.inl (.inr c))) => .inr (c.val, .inl (.inl 2))
  | .inr (.inr (.inr (.inl (i, jj)))) => .inr (i, .inl (.inr jj))
  | .inr (.inr (.inr (.inr j))) => .inl (j, 2)

/-- **The place of a qubit of the program**; none for the spare qubit. -/
def place (r : ℕ) (u : AWQ g rd r) : Option ((ι × Fin 3) ⊕ (Fin k × GLoc r)) :=
  Sum.elim (fun q => some (qplace g r q)) (Option.map (lplace g r)) u

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
theorem qplace_injective (r : ℕ) : Function.Injective (qplace g r) := by
  rintro ((j | i) | ⟨⟨i, hi⟩, q⟩) ((j' | i') | ⟨⟨i', hi'⟩, q'⟩) h <;> cases h <;> rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
theorem lplace_injective (r : ℕ) : Function.Injective (lplace g r) := by
  rintro (⟨⟨i, hi⟩, l⟩ | ⟨i, hi⟩ | (j | ⟨i, hi⟩) | ⟨i, jj⟩ | j)
    (⟨⟨i', hi'⟩, l'⟩ | ⟨i', hi'⟩ | (j' | ⟨i', hi'⟩) | ⟨i', jj'⟩ | j') h <;> cases h <;> rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
theorem qplace_ne_lplace (r : ℕ) (q : (ι ⊕ Fin k) ⊕ (TIdx (sh g) × (Fac.depth r).Q))
    (l : (TIdx (sh g) × (Fac.depth r).L) ⊕
      (TIdx (sh g) ⊕ ((ι ⊕ CIdx (sh g)) ⊕ (Fin k × Fin 3 ⊕ ι)))) :
    qplace g r q ≠ lplace g r l := by
  rcases q with (j | i) | ⟨⟨i, hi⟩, q⟩ <;>
    rcases l with ⟨⟨i', hi'⟩, l'⟩ | ⟨i', hi'⟩ | (j' | ⟨i', hi'⟩) | ⟨i', jj'⟩ | j' <;>
    intro h <;> cases h

/-- **Distinct qubits of the program have distinct places.** -/
theorem place_injective (r : ℕ) : Function.Injective (place g rd r) := by
  rintro (q | _ | l) (q' | _ | l') h
  · exact congrArg Sum.inl (qplace_injective g r (Option.some_injective _ h))
  · exact absurd h (Option.some_ne_none _)
  · exact absurd (Option.some_injective _ h) (qplace_ne_lplace g r q l')
  · exact absurd h.symm (Option.some_ne_none _)
  · rfl
  · exact absurd h.symm (Option.some_ne_none _)
  · exact absurd (Option.some_injective _ h).symm (qplace_ne_lplace g r q' l)
  · exact absurd h (Option.some_ne_none _)
  · exact congrArg (Sum.inr ∘ some) (lplace_injective g r (Option.some_injective _ h))

/-! ### The gates and their places -/

/-- The register qubit a place belongs to: the qubit of a register place, the first qubit of the
gate of a gate place. -/
def placeBase (r : ℕ) (z : (ι × Fin 3) ⊕ (Fin k × GLoc r)) : ι :=
  Sum.elim Prod.fst (fun x => gbase (sh g x.1)) z

/-- **A location on a place of a gate belongs to that gate.** -/
theorem lplace_of_mem (r : ℕ) {x : (awCirc g rd r).C.L × Op (awCirc g rd r).C.Q}
    (hx : x ∈ (awCirc g rd r).C.prog) {q : (awCirc g rd r).C.Q} (hq : q ∈ x.2.supp) {i : Fin k}
    {z : GLoc r} (hz : qplace g r q = .inr (i, z)) : ∃ z', lplace g r x.1 = .inr (i, z') := by
  rcases mem_compProg hx with ⟨r', y, hy, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [supp_opMap] at hq
    obtain ⟨a, -, e⟩ := List.mem_map.1 hq
    refine ⟨.inr (.inr y.1), ?_⟩
    have hi : r'.val = i := by
      rcases q with b | ⟨r'', a'⟩
      · obtain rfl := gr_eq_inl e
        exact congrArg Prod.fst (Sum.inr_injective hz)
      · obtain ⟨rfl, -⟩ := gr_eq_inr e
        exact congrArg Prod.fst (Sum.inr_injective hz)
    subst hi
    rfl
  · rw [supp_opMap] at hq
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hq
    rw [prog_accirc] at hy
    obtain ⟨y', hy', e1, e2⟩ := exists_mem_consProg g hy
    replace hb : b ∈ y'.2.supp := by
      rw [e2]
      exact hb
    have hb' : b = .inr i := by
      rcases b with j | i'
      · exact absurd hz Sum.inl_ne_inr
      · exact congrArg Sum.inr (congrArg Prod.fst (Sum.inr_injective hz))
    subst hb'
    suffices h : ∃ z', lplace g r (.inr y'.1) = .inr (i, z') by
      rw [e1] at h
      exact h
    rcases mem_consProg hy' with ⟨r', rfl⟩ | ⟨p, rfl⟩ | ⟨i', jj, rfl⟩ | ⟨j, rfl⟩
    · have hi : i = r'.val := Sum.inr_injective (List.mem_singleton.1 hb)
      subst hi
      exact ⟨_, rfl⟩
    · have hp : .inr i = pQ (sh g) p := List.mem_singleton.1 hb
      rcases p with j | c
      · exact absurd hp Sum.inr_ne_inl
      · have hi : i = c.val := Sum.inr_injective hp
        subst hi
        exact ⟨_, rfl⟩
    · obtain rfl := inr_mem_ops hb
      exact ⟨_, rfl⟩
    · exact absurd (List.mem_singleton.1 hb) Sum.inr_ne_inl

/-- **The steps of the locations of a gate** `i`: at most `245 r + 3` steps from the step
`3 σ i`. -/
theorem awLabTime_window (σ : Fin k → ℕ) (r : ℕ) (l : (awCirc g rd r).C.L) {i : Fin k}
    {z : GLoc r} (hz : lplace g r l = .inr (i, z)) :
    3 * σ i ≤ awLabTime g rd σ r l ∧ awLabTime g rd σ r l ≤ 3 * σ i + 245 * r + 3 := by
  rcases l with ⟨i', l⟩ | i' | (j | c) | ⟨i', jj⟩ | j
  · obtain rfl : i'.val = i := congrArg Prod.fst (Sum.inr_injective hz)
    have := facTime_lt r l
    change _ ≤ 3 * σ i'.val + facTime r l ∧ 3 * σ i'.val + facTime r l ≤ _
    omega
  · obtain rfl : i'.val = i := congrArg Prod.fst (Sum.inr_injective hz)
    change _ ≤ 245 * r + 3 * σ i'.val ∧ 245 * r + 3 * σ i'.val ≤ _
    omega
  · exact absurd hz Sum.inl_ne_inr
  · obtain rfl : c.val = i := congrArg Prod.fst (Sum.inr_injective hz)
    change _ ≤ 245 * r + 3 * σ c.val ∧ 245 * r + 3 * σ c.val ≤ _
    omega
  · obtain rfl : i' = i := congrArg Prod.fst (Sum.inr_injective hz)
    have := jj.isLt
    change _ ≤ 245 * r + 1 + 3 * σ i' + jj.val ∧ 245 * r + 1 + 3 * σ i' + jj.val ≤ _
    omega
  · exact absurd hz Sum.inl_ne_inr

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- The first qubit of the shape of a letter is the qubit of its gadget. -/
theorem meas_ops {α : Type} {G : ALetter ι R} {i : α} {jj : Fin 3} {q : ι ⊕ α}
    (h : G.ops i jj = .meas q) : q = .inl (gbase G.shape) ∨ q = .inr i := by
  rcases G with (j | j | j | ⟨c, u, h'⟩) | ⟨q', s⟩ | ⟨q', f⟩ <;> fin_cases jj <;>
    simp_all [ALetter.ops, RGate.ops, gbase, ALetter.shape, eq_comm]

omit [Fintype ι] [DecidableEq ι] [DecidableEq R] in
/-- **The `CNOT`s of a gadget**: from the qubit of an injection to its ancilla, or the `CNOT` of the
letter, at its first location. -/
theorem cnot_ops {α : Type} {G : ALetter ι R} {i : α} {jj : Fin 3} {a b : ι ⊕ α} {hab : a ≠ b}
    (h : G.ops i jj = .cnot a b hab) : (a = .inl (gbase G.shape) ∧ b = .inr i) ∨
      ∃ c u hcu, G.shape = .cx c u hcu ∧ a = .inl c ∧ b = .inl u ∧ jj = 0 := by
  rcases G with (j | j | j | ⟨c, u, h'⟩) | ⟨q', s⟩ | ⟨q', f⟩ <;> fin_cases jj <;>
    simp_all [ALetter.ops, RGate.ops, gbase, ALetter.shape, eq_comm]

omit [DecidableEq ι] [DecidableEq R] in
/-- **The locations of the consumer of an adaptive word**: an input wait, a preparation, a location
of a gadget or a final measurement. -/
theorem mem_aconsProg
    {x : (TIdx (sh g) ⊕ ((ι ⊕ CIdx (sh g)) ⊕ (Fin k × Fin 3 ⊕ ι))) × Op (ι ⊕ Fin k)}
    (hx : x ∈ aconsProg g) :
    (∃ i, x.2 = .wait i) ∨ (∃ i, x.2 = .prep i) ∨
      (∃ i jj, x = (.inr (.inr (.inl (i, jj))), (g i).ops i jj)) ∨
        ∃ q, x = (.inr (.inr (.inr q)), .meas (.inl q)) := by
  simp only [aconsProg, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, List.mem_product, List.mem_finRange, and_true, Prod.exists] at hx
  rcases hx with ⟨r, rfl⟩ | ⟨p, rfl⟩ | ⟨i, jj, rfl⟩ | ⟨q, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inl ⟨_, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨i, jj, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨q, rfl⟩))

/-- **The qubits of a `CNOT` of the program belong to one register qubit**, unless it is a `CNOT` of
the word: then they are its qubits, and it runs in the middle of the locations of its gate. -/
theorem placeBase_of_cx (σ : Fin k → ℕ) (r : ℕ) {a b : AWQ g rd r} {t : ℕ}
    (h : (QK.cx a b, t) ∈ progSt (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
      (awLabTime g rd σ r)) :
    (∃ z z', place g rd r a = some z ∧ place g rd r b = some z' ∧
      placeBase g r z = placeBase g r z') ∨
      ∃ i c u hcu, sh g i = .cx c u hcu ∧ place g rd r a = some (.inl (c, 0)) ∧
        place g rd r b = some (.inl (u, 0)) ∧ t = 6 * σ i + 490 * r + 4 := by
  rcases cx_of_mem_progSt _ h with ⟨x, hx, c, d, hcd, hop, rfl, rfl, ht⟩ |
    ⟨x, hx, q, hop, rfl, rfl, -⟩
  · rcases mem_compProg hx with ⟨r', y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · refine Or.inl ⟨_, _, rfl, rfl, ?_⟩
      have key : ∀ e ∈ (y.2.map (gr (accirc g rd) (amag g rd) (Fac.depth r) r')
          (gr_injective _ _ _ _)).supp, placeBase g r (qplace g r e) = gbase (sh g r'.val) := by
        intro e he
        rw [supp_opMap] at he
        obtain ⟨a, -, e'⟩ := List.mem_map.1 he
        rcases e with b | ⟨r'', a'⟩
        · obtain rfl := gr_eq_inl e'
          rfl
        · obtain ⟨rfl, -⟩ := gr_eq_inr e'
          rfl
      dsimp only at hop
      rw [hop] at key
      rw [key c (by simp [Op.supp]), key d (by simp [Op.supp])]
    · obtain ⟨l, op⟩ := y
      cases op with
      | cnot a b hab =>
        obtain ⟨rfl, rfl⟩ : .inl a = c ∧ .inl b = d := by simpa [Op.map] using hop
        rw [prog_accirc] at hy
        rcases mem_aconsProg g hy with ⟨i, h'⟩ | ⟨i, h'⟩ | ⟨i, jj, h'⟩ | ⟨i, h'⟩
        · cases h'
        · cases h'
        swap
        · cases h'
        obtain ⟨rfl, hG⟩ := Prod.mk.inj h'
        rcases cnot_ops hG.symm with ⟨rfl, rfl⟩ | ⟨c, u, hcu, hs, rfl, rfl, rfl⟩
        · exact Or.inl ⟨_, _, rfl, rfl, rfl⟩
        · refine Or.inr ⟨i, c, u, hcu, hs, rfl, rfl, ht.trans ?_⟩
          change 2 * (245 * r + 1 + 3 * σ i + 0) + 2 = _
          omega
      | _ => simp [Op.map] at hop
  · refine Or.inl ⟨_, _, rfl, rfl, ?_⟩
    rcases mem_compProg hx with ⟨r', y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have hq : q ∈ (y.2.map (gr (accirc g rd) (amag g rd) (Fac.depth r) r')
          (gr_injective _ _ _ _)).supp := by
        dsimp only at hop
        simp [hop, Op.supp]
      rw [supp_opMap] at hq
      obtain ⟨a, -, e'⟩ := List.mem_map.1 hq
      rcases q with b | ⟨r'', a'⟩
      · obtain rfl := gr_eq_inl e'
        rfl
      · obtain ⟨rfl, -⟩ := gr_eq_inr e'
        rfl
    · obtain ⟨l, op⟩ := y
      cases op with
      | meas a =>
        obtain rfl : .inl a = q := by simpa [Op.map] using hop
        rw [prog_accirc] at hy
        rcases mem_aconsProg g hy with ⟨i, h'⟩ | ⟨i, h'⟩ | ⟨i, jj, h'⟩ | ⟨i, h'⟩
        · cases h'
        · cases h'
        · obtain ⟨rfl, hG⟩ := Prod.mk.inj h'
          rcases meas_ops hG.symm with rfl | rfl <;> rfl
        · cases h'
          rfl
      | _ => simp [Op.map] at hop

/-! ### The schedule -/

/-- The step of the reset of a qubit of a gate without another location (the output of a factory,
in place of which the ancilla is used): the first step of its gate. -/
def gateReset (σ : Fin k → ℕ) (r : ℕ) (q : (awCirc g rd r).C.Q) : Option ℕ :=
  Sum.elim (fun _ => none) (fun x => some (6 * σ x.1 + 1)) (qplace g r q)

/-- **The schedule of the program of an adaptive word in cells**: `CRec.awordTime` with the resets
of the unused qubits moved. -/
noncomputable def cellTime (σ : Fin k → ℕ) (r : ℕ) :=
  cleanTime (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) (awLabTime g rd σ r)
    (gateReset g rd σ r)

/-- **The schedule of the program in cells is valid.** -/
theorem isSched_cellTime {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    (auProg g rd r).IsSched (cellTime g rd σ r) :=
  isSched_cleanTime (opSched_awLabTime g rd hσ r) _

/-- **The window of a gate**: the locations of the program on the places of the gate `i` run from
the step `6 σ i + 1` to the step `6 σ i + 490 r + 9`. -/
theorem cellTime_window (σ : Fin k → ℕ) (r : ℕ) {u : AWQ g rd r} {i : Fin k} {z : GLoc r}
    (hz : place g rd r u = some (.inr (i, z))) {j} (hj : u ∈ (auProg g rd r).blk j) :
    6 * σ i + 1 ≤ cellTime g rd σ r j ∧ cellTime g rd σ r j ≤ 6 * σ i + 490 * r + 9 := by
  rcases u with q | _ | l
  · have hz' : qplace g r q = .inr (i, z) := Option.some_injective _ hz
    have := cleanTime_window (θ := awLabTime g rd σ r) (f := gateReset g rd σ r)
      (lo := 3 * σ i) (hi := 3 * σ i + 245 * r + 3) (fun x hx hq => by
        obtain ⟨z', hz''⟩ := lplace_of_mem g rd r hx hq hz'
        exact awLabTime_window g rd σ r x.1 hz'') (by
        rw [gateReset, hz', Sum.elim_inr]
        exact congrArg some (by ring)) (by omega) hj
    change _ ≤ cleanTime _ _ _ _ _ ∧ cleanTime _ _ _ _ _ ≤ _
    omega
  · exact absurd hz.symm (Option.some_ne_none _)
  · have hz' : lplace g r l = .inr (i, z) := Option.some_injective _ hz
    have h1 := awLabTime_window g rd σ r l hz'
    have h2 := step_rec _ (mem_progSt _ _ (awLabTime g rd σ r) j) hj
    change _ ≤ cleanTime _ _ _ _ _ ∧ cleanTime _ _ _ _ _ ≤ _
    rw [cleanTime_inr hj]
    change _ ≤ progTime _ _ _ _ ∧ progTime _ _ _ _ ≤ _ at h2
    omega

/-! ### The cells -/

variable {b : ℕ}

/-- **The offsets in a cell** of at most `b` register qubits: three for a register qubit (itself,
the records of its preparation and of its final measurement), the places of a gate for each register
qubit as the first qubit of the gate and each of `82 r + 2` successive steps, and one for the spare
qubit. -/
abbrev COff (b r : ℕ) : Type :=
  (Fin b × Fin 3) ⊕ ((Fin b × Fin (82 * r + 2) × GLoc r) ⊕ Unit)

/-- **The width of a cell.** -/
noncomputable def cellW (b r : ℕ) : ℕ :=
  Fintype.card (COff b r)

/-- The offset of a place: a gate `i` uses the copy `σ i mod (82 r + 2)` of its places. -/
def coff (idx : ι → Fin b) (σ : Fin k → ℕ) (r : ℕ) :
    Option ((ι × Fin 3) ⊕ (Fin k × GLoc r)) → COff b r
  | none => .inr (.inr ())
  | some (.inl (j, s)) => .inl (idx j, s)
  | some (.inr (i, z)) =>
    .inr (.inl (idx (gbase (sh g i)), ⟨σ i % (82 * r + 2), Nat.mod_lt _ (by omega)⟩, z))

/-- **The cell of a qubit of the program**, for the register qubit `j` in the cell `c j`: the cell
of its register qubit, or of the first qubit of its gate. -/
def cellP (c : ι → ℕ) (r : ℕ) (u : AWQ g rd r) : ℕ :=
  (place g rd r u).elim 0 fun z => c (placeBase g r z)

/-- **The offset of a qubit of the program** in its cell, for the register qubit `j` at the place
`idx j` of its cell. -/
noncomputable def offP (idx : ι → Fin b) (σ : Fin k → ℕ) (r : ℕ) (u : AWQ g rd r) :
    Fin (cellW b r) :=
  Fintype.equivFin (COff b r) (coff g idx σ r (place g rd r u))

variable {σ : Fin k → ℕ} {c : ι → ℕ} {idx : ι → Fin b} {h r : ℕ}

/-- **Two qubits of the program at one place of a cell** are one qubit, or qubits of two gates whose
windows come one after the other. -/
theorem eq_or_window (hσ : AWSched g σ) (hc : Function.Injective fun j => (c j, idx j))
    {u u' : AWQ g rd r} (hcell : cellP g rd c r u = cellP g rd c r u')
    (hoff : offP g rd idx σ r u = offP g rd idx σ r u') : u = u' ∨ ∃ i z i' z',
      place g rd r u = some (.inr (i, z)) ∧ place g rd r u' = some (.inr (i', z')) ∧
        (6 * σ i + 490 * r + 9 < 6 * σ i' + 1 ∨ 6 * σ i' + 490 * r + 9 < 6 * σ i + 1) := by
  have hoff' := (Fintype.equivFin (COff b r)).injective hoff
  unfold cellP at hcell
  rcases hz : place g rd r u with _ | ⟨j, s⟩ | ⟨i, z⟩ <;>
    rcases hz' : place g rd r u' with _ | ⟨j', s'⟩ | ⟨i', z'⟩ <;>
    rw [hz, hz'] at hoff' hcell <;> simp only [coff, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, Fin.mk.injEq] at hoff'
  · exact Or.inl (place_injective g rd r (hz.trans hz'.symm))
  · simp only [placeBase, Option.elim, Sum.elim_inl] at hcell
    refine Or.inl (place_injective g rd r ?_)
    rw [hz, hz', hc (Prod.ext hcell hoff'.1), hoff'.2]
  · simp only [placeBase, Option.elim, Sum.elim_inr] at hcell
    obtain ⟨h1, h2, rfl⟩ := hoff'
    have hb : gbase (sh g i) = gbase (sh g i') := hc (Prod.ext hcell h1)
    by_cases hi : i = i'
    · subst hi
      exact Or.inl (place_injective g rd r (hz.trans hz'.symm))
    refine Or.inr ⟨i, z, i', z, rfl, rfl, ?_⟩
    have hs : σ i ≠ σ i' := by
      intro hs
      have hm := gbase_mem (sh g i)
      have hm' := gbase_mem (sh g i')
      rcases lt_or_gt_of_ne hi with hlt | hlt
      · exact hσ.1 i i' hlt hs.ge hm (hb ▸ hm')
      · exact hσ.1 i' i hlt hs.le hm' (hb ▸ hm)
    have e1 := Nat.div_add_mod (σ i) (82 * r + 2)
    have e2 := Nat.div_add_mod (σ i') (82 * r + 2)
    rw [h2] at e1
    rcases lt_trichotomy (σ i / (82 * r + 2)) (σ i' / (82 * r + 2)) with hlt | he | hlt
    · have := Nat.mul_le_mul_left (82 * r + 2) hlt
      rw [Nat.mul_succ] at this
      omega
    · rw [he] at e1
      omega
    · have := Nat.mul_le_mul_left (82 * r + 2) hlt
      rw [Nat.mul_succ] at this
      omega

/-- **The qubits of a `CNOT` of the program** are at most `h` cells apart. -/
theorem walkDist_cellP_le (hloc : WordLocal c h (sh g) σ) {x y : AWQ g rd r} {t : ℕ}
    (hp : (QK.cx x y, t) ∈ progSt (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) (awLabTime g rd σ r)) :
    walkDist (cellP g rd c r) x y ≤ h := by
  rcases placeBase_of_cx g rd σ r hp with ⟨z, z', h1, h2, h3⟩ | ⟨i, a, u, hxu, hs, h1, h2, -⟩
  · simp [walkDist, cellP, h1, h2, h3]
  · have := hloc.1 i a u hxu hs
    simpa [walkDist, cellP, h1, h2, placeBase] using this

/-- **The cells between the qubits of two `CNOT`s of the program** between cells at one step do not
meet. -/
theorem colSep_cellP (hloc : WordLocal c h (sh g) σ) {x y x' y' : AWQ g rd r} {t t' : ℕ}
    (hp : (QK.cx x y, t) ∈ progSt (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) (awLabTime g rd σ r))
    (hp' : (QK.cx x' y', t') ∈ progSt (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) (awLabTime g rd σ r))
    (hne : x ≠ x') (ht : t = t') (hxy : cellP g rd c r x ≠ cellP g rd c r y)
    (hxy' : cellP g rd c r x' ≠ cellP g rd c r y') :
    QSpec.ColSep (cellP g rd c r) x y x' y' := by
  have key : ∀ x y t, (QK.cx x y, t) ∈ progSt (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r)) (awLabTime g rd σ r) →
        cellP g rd c r x ≠ cellP g rd c r y → ∃ i a b hab, sh g i = .cx a b hab ∧
          place g rd r x = some (.inl (a, 0)) ∧ place g rd r y = some (.inl (b, 0)) ∧
            t = 6 * σ i + 490 * r + 4 := by
    intro x y t hp hxy
    rcases placeBase_of_cx g rd σ r hp with ⟨z, z', h1, h2, h3⟩ | h
    · exact absurd (by simp [cellP, h1, h2, h3]) hxy
    · exact h
  obtain ⟨i, a, b, hab, hs, h1, h2, h3⟩ := key x y t hp hxy
  obtain ⟨i', a', b', hab', hs', h1', h2', h3'⟩ := key x' y' t' hp' hxy'
  have hi : i ≠ i' := by
    rintro rfl
    have e := hs.symm.trans hs'
    cases e
    exact hne (place_injective g rd r (h1.trans h1'.symm))
  have := hloc.2 i i' a b hab a' b' hab' hi (by omega) hs hs'
    (by simpa [cellP, h1, h2, placeBase] using hxy)
    (by simpa [cellP, h1', h2', placeBase] using hxy')
  simpa [QSpec.ColSep, cellP, h1, h2, h1', h2', placeBase] using this

/-- **The program of a local adaptive word in time steps is a circuit in cells** (Section 15.2.2),
its register qubits in cells of at most `b` qubits. -/
theorem inCells_auProg (hσ : AWSched g σ) (hc : Function.Injective fun j => (c j, idx j))
    (hloc : WordLocal c h (sh g) σ) (r : ℕ) :
    (auProg g rd r).InCells (cellTime g rd σ r) (cellP g rd c r) (offP g rd idx σ r) h where
  sched := isSched_cellTime g rd hσ r
  near j a b hj := by
    have hp := mem_progSt (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
      (awLabTime g rd σ r) j
    change ((auProg g rd r).kind j, _) ∈ _ at hp
    rw [hj] at hp
    exact walkDist_cellP_le g rd hloc hp
  live u u' t hne hu hu' hcell hoff := by
    have hwin : ∀ v i z, place g rd r v = some (.inr (i, z)) →
        (auProg g rd r).Live (cellTime g rd σ r) v t → 6 * σ i + 1 ≤ t ∧
          t ≤ 6 * σ i + 490 * r + 9 := by
      rintro v i z hz ⟨j₁, j₂, -, h1, h2, h3, h4, -⟩
      have := cellTime_window g rd σ r hz h1
      have := cellTime_window g rd σ r hz h2
      omega
    rcases eq_or_window g rd hσ hc hcell hoff with h1 | ⟨i, z, i', z', h1, h2, h3⟩
    · exact hne h1
    · have := hwin u i z h1 hu
      have := hwin u' i' z' h2 hu'
      omega
  sep j j' x y x' y' hne ht hj hj' hxy hxy' := by
    have key : ∀ j x y, (auProg g rd r).kind j = .cx x y → (QK.cx x y, cellTime g rd σ r j) ∈
        progSt (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
          (awLabTime g rd σ r) := by
      intro j x y hj
      have hp := mem_progSt (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
        (awLabTime g rd σ r) j
      change ((auProg g rd r).kind j, awordTime g rd σ r j) ∈ _ at hp
      have ht : cellTime g rd σ r j = awordTime g rd σ r j := cleanTime_cx hj
      rwa [hj, ← ht] at hp
    refine colSep_cellP g rd hloc (key j x y hj) (key j' x' y' hj') ?_ ht hxy hxy'
    rintro rfl
    have hm : x ∈ (auProg g rd r).blk j := by simp [QSpec.blk, hj, QK.supp, QK.op, QOp.supp]
    have hm' : x ∈ (auProg g rd r).blk j' := by simp [QSpec.blk, hj', QK.supp, QK.op, QOp.supp]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact Finset.disjoint_left.1 (isSched_cellTime g rd hσ r j j' hlt ht.ge).1 hm hm'
    · exact Finset.disjoint_left.1 (isSched_cellTime g rd hσ r j' j hlt ht.le).1 hm' hm

end CRec
