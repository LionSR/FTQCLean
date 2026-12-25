/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadBorn
import FTQCLean.ForMathlib.Combinatorics.ListReorder

/-!
# The order of the events does not matter

The probabilities `ConstantOverheadProtocol.circuitProb` do not depend on the order in which the
events with commuting operators act. In particular the factories can act one after another
before the main computation.

## Main statements

* `ConstantOverheadProtocol.circuitProb_eq`: two orders give the same probabilities.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2–7. The source describes the protocol in words. The register, the
operators and the order of the events are the formulation of this library.
-/


open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower QCoh
open scoped ComplexOrder

namespace ConstantOverheadProtocol

section Circuit

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  (G : ∀ x, List (RGate (FacReg act Q D a x))) (k : ℕ)

variable {G k} {pt : β → Fin D} {clk : JointClock G k pt}
  {Z : Type} [Fintype Z] [DecidableEq Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)} {V : Type} [DecidableEq V]
  (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

/-! ### The order does not matter -/

/-- **An order in which the circuit gives the same probabilities**: the locations of a factory that
share a qubit act in the order of its program, and an event of the main computation comes after all
events with an earlier time. The factories can be in any order. -/
structure IsCausalOrder (clk : JointClock G k pt) (w : List (Event G k)) : Prop where
  nodup : w.Nodup
  complete : ∀ v, v ∈ w
  prog : ∀ x, (facC G k x).C.prog.Pairwise fun p p' => Disjoint (opSupp p.2) (opSupp p'.2) ∨
    List.Sublist [.inl ⟨x, p.1⟩, .inl ⟨x, p'.1⟩] w
  main : ∀ v c, Event.time clk v < Event.time clk (.inr c) → List.Sublist [v, .inr c] w

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
theorem IsOrder.isCausalOrder {w : List (Event G k)} (h : IsOrder clk w) :
    IsCausalOrder clk w where
  nodup := h.nodup
  complete := h.complete
  prog := h.prog
  main v c hv := (List.pair_sublist_or (h.complete v) (h.complete (.inr c))
    fun e => (e ▸ hv).false).resolve_right fun h' =>
      hv.not_ge (List.pairwise_iff_forall_sublist.1 h.sorted h')

/-- An operator lifted along `g` acts only on the images of the qubits on which it acts. -/
theorem isLocalMat_liftM_image {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (g : A → B) {K : Matrix (A → F2) (A → F2) ℂ} {T : Finset A}
    (h : IsLocalMat T K) : IsLocalMat (T.image g) (DistillTower.liftM g K) := by
  classical
  refine ⟨fun x y ⟨q, hq, hxy⟩ => ?_, fun x y z hz => ?_⟩
  · simp only [DistillTower.liftM, of_apply]
    split_ifs with ho
    · by_cases hr : ∃ a, g a = q
      · obtain ⟨a, rfl⟩ := hr
        exact h.1 _ _ ⟨a, fun ha => hq (mem_image_of_mem _ ha), hxy⟩
      · exact absurd (ho q fun a ha => hr ⟨a, ha⟩) hxy
    · rfl
  · have h2 : Off g (x + z) (y + z) ↔ Off g x y := by simp [Off]
    simp only [DistillTower.liftM, of_apply]
    exact if_congr h2 (h.2 (x ∘ g) (y ∘ g) (z ∘ g) fun a ha => hz _ (mem_image_of_mem _ ha)) rfl

/-- An operator lifted along `g` acts only on the image of `g`. -/
theorem isLocalMat_liftM {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (g : A → B) (K : Matrix (A → F2) (A → F2) ℂ) {T : Finset B} (h : ∀ a, g a ∈ T) :
    IsLocalMat T (DistillTower.liftM g K) :=
  (isLocalMat_liftM_image g (T := univ)
    ⟨fun _ _ ⟨q, hq, _⟩ => absurd (mem_univ q) hq, fun x y z hz => by
      rw [show z = 0 from funext fun q => hz q (mem_univ q), add_zero, add_zero]⟩).mono
    (image_subset_iff.2 fun a _ => h a)

theorem useStep_home (ctrl : ℕ → Fin a) {n : ℕ} {b : β} (hb : (pt b).val ≤ n) (q : Q) :
    useStep pt (home G k ctrl n (b, q)).1 ≤ n := by
  suffices h : ∀ m ≤ n, useStep pt (home G k ctrl m (b, q)).1 ≤ n from h n le_rfl
  intro m
  induction m with
  | zero => exact fun _ => hb
  | succ m ih =>
    intro hm
    rw [home]
    split_ifs
    · exact (Nat.lt_of_succ_le hm).le
    · exact ih (Nat.le_of_succ_le hm)

/-- The qubits that the operator of an event of the main computation can touch: those of the
factories whose outputs are used up to the step `t`. -/
noncomputable def usedBy (pt : β → Fin D) (t : ℕ) : Finset (Phy G k) :=
  univ.filter fun q => useStep pt q.1 ≤ t

theorem isLocalMat_roundOp (ctrl : ℕ → Fin a) (e : RegLoc β Q Cp Cb S D → Pauli2)
    (y : JointRecord G k Cp Cb) (t : Fin D) :
    IsLocalMat (usedBy pt t) (roundOp G k Pp τp Pb τb pt ctrl e y t) := by
  unfold roundOp
  split_ifs
  · exact isLocalMat_liftM _ _ fun x => mem_filter.2
      ⟨mem_univ _, useStep_home ctrl (Nat.le_of_lt_succ x.1.property) _⟩
  · exact isLocalMat_zero _

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
theorem isLocalMat_teleOp (hact : ∀ t b, act t b → (pt b).val < t + 1) (ctrl : ℕ → Fin a)
    (e : RegLoc β Q Cp Cb S D → Pauli2) (y : JointRecord G k Cp Cb) (t : Fin D) :
    IsLocalMat (usedBy pt t) (teleOp G k ctrl e y t) := by
  have h : ∀ w, useStep pt (telePlace G k (act := act) (Q := Q) ctrl t w).1 ≤ t := by
    intro w
    obtain ⟨i, b, q⟩ := w
    fin_cases i
    · exact useStep_home ctrl (Nat.le_of_lt_succ (hact _ _ b.property)) _
    · exact le_rfl
    · exact le_rfl
  unfold teleOp
  exact isLocalMat_liftM _ _ fun w => mem_filter.2 ⟨mem_univ _, h w⟩

theorem isLocalMat_facOp (s : FacRecord G k) (F : ∀ x, FacLoc G k x → Fault) (m : FacRecord G k)
    (l : Σ x, FacLoc G k x) : IsLocalMat ((opSupp ((facC G k l.1).C.opAt l.2)).image (Sigma.mk l.1))
      (facOp G k s F m l) := by
  have h := isLocalMat_skraus_fault
    (((facC G k l.1).slice ((facC G k l.1).dec (s l.1))).basis l.2)
    (((facC G k l.1).slice ((facC G k l.1).dec (s l.1))).had l.2)
    (((facC G k l.1).slice ((facC G k l.1).dec (s l.1))).ph l.2)
    (((facC G k l.1).slice ((facC G k l.1).dec (s l.1))).dg l.2)
    ((facC G k l.1).C.opAt l.2) (F l.1 l.2) (m l.1 l.2)
  exact isLocalMat_liftM_image (fun q => (⟨l.1, q⟩ : Phy G k)) h

omit [DecidableEq Z] in
/-- An event of the main computation and a factory location that is not earlier act on different
qubits. -/
theorem commute_main (hact : ∀ t b, act t b → (pt b).val < t + 1)
    (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (E : JointStrategy clk d Φ)
    (y : JointRecord G k Cp Cb) (m : FacRecord G k) (l : Σ x, FacLoc G k x) (c : Fin D ⊕ Fin D)
    (h : ¬ Event.time clk (.inl l) < Event.time clk (.inr c)) :
    Commute (eventOp Pp τp Pb τb ctrl E y m (.inl l))
      (eventOp Pp τp Pb τb ctrl E y m (.inr c)) := by
  obtain ⟨t, ht, hl⟩ : ∃ t : ℕ, clk.check t ≤ Event.time clk (.inr c) ∧
      IsLocalMat (usedBy pt t) (eventOp Pp τp Pb τb ctrl E y m (.inr c)) := by
    rcases c with t | t
    · exact ⟨t, le_rfl, isLocalMat_roundOp Pp τp Pb τb _ _ _ _⟩
    · exact ⟨t, (clk.check_lt t).le, isLocalMat_teleOp hact _ _ _ _⟩
  refine (isLocalMat_facOp _ _ _ _).commute hl (disjoint_left.2 fun q hq hq' => h ?_)
  obtain ⟨a, -, rfl⟩ := mem_image.1 hq
  exact (clk.deliver l.1 l.2).trans_le ((clk.check_mono (mem_filter.1 hq').2).trans ht)

omit [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
/-- Different events of the main computation have different times. -/
theorem time_main_injective (clk : JointClock G k pt) :
    Function.Injective fun c : Fin D ⊕ Fin D => Event.time clk (.inr c) := by
  have hb : ∀ {s t : ℕ}, s < t → clk.bell s < clk.check t := fun h =>
    (clk.bell_lt _).trans_le (clk.check_mono h)
  have hc := clk.check_lt
  rintro (s | s) (t | t) h <;> simp only [Event.time] at h <;>
    have h2 := hc s <;> have h3 := hc t <;>
    rcases lt_trichotomy s.val t.val with h' | h' | h'
  all_goals first
    | exact congrArg _ (Fin.ext h')
    | (have h1 := hb h'; omega)
    | (rw [h'] at h h2; omega)

omit [DecidableEq Z] in
/-- **The state at the end does not depend on the order.** -/
theorem endState_eq (hact : ∀ t b, act t b → (pt b).val < t + 1)
    (ctrl : Record β Q Cp Cb act D → ℕ → Fin a) (E : JointStrategy clk d Φ)
    {w w' : List (Event G k)} (hw : IsCausalOrder clk w) (hw' : IsCausalOrder clk w')
    (y : JointRecord G k Cp Cb) (m : FacRecord G k) :
    endState Pp τp Pb τb ctrl E w y m = endState Pp τp Pb τb ctrl E w' y m := by
  classical
  let K := eventOp Pp τp Pb τb ctrl E y m
  have hf : ∀ (w : List (Event G k)) (ρ : Matrix (Phy G k → F2) (Phy G k → F2) ℂ),
      w.foldl (fun ρ v => K v * ρ * (K v)ᴴ) ρ =
        (w.reverse.map K).prod * ρ * ((w.reverse.map K).prod)ᴴ := by
    intro w
    induction w with
    | nil => intro ρ; simp
    | cons v w ih =>
      intro ρ
      rw [List.foldl_cons, ih, List.reverse_cons, List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_singleton, conjTranspose_mul,
        Matrix.mul_assoc]
  have hp : (w.reverse.map K).prod = (w'.reverse.map K).prod := by
    refine List.prod_map_eq_of_perm_of_commute K (List.nodup_reverse.2 hw.nodup)
      ((List.perm_ext_iff_of_nodup (List.nodup_reverse.2 hw.nodup)
        (List.nodup_reverse.2 hw'.nodup)).2 fun v => by simp [hw.complete v, hw'.complete v]) ?_
    refine List.pairwise_reverse.2 (List.pairwise_iff_forall_sublist.2 fun {v v'} h => ?_)
    have hr : [v, v'].Sublist w' → [v', v].Sublist w'.reverse := fun h => by
      simpa using List.reverse_sublist.2 h
    have hne : ¬ [v', v].Sublist w := hw.nodup.not_pair_sublist_swap h
    rcases v' with ⟨x', l'⟩ | c'
    · rcases v with ⟨x, l⟩ | c
      · by_cases hx : x = x'
        · subst hx
          by_cases hl : Disjoint (opSupp ((facC G k x).C.opAt l)) (opSupp ((facC G k x).C.opAt l'))
          · refine Or.inl ((isLocalMat_facOp _ _ _ ⟨x, l'⟩).commute
              (isLocalMat_facOp _ _ _ ⟨x, l⟩) ?_)
            refine disjoint_left.2 fun q hq hq' => ?_
            obtain ⟨b, hb, rfl⟩ := mem_image.1 hq
            obtain ⟨b', hb', h1⟩ := mem_image.1 hq'
            obtain rfl : b' = b := by simpa using h1
            exact disjoint_left.1 hl hb' hb
          · refine Or.inr (hr ?_)
            have hll : (l, (facC G k x).C.opAt l) ≠ (l', (facC G k x).C.opAt l') := fun e => by
              obtain rfl : l = l' := congrArg Prod.fst e
              exact hne h
            rcases List.pair_sublist_or ((facC G k x).C.opAt_mem l) ((facC G k x).C.opAt_mem l') hll
              with h1 | h1
            · exact (List.pairwise_iff_forall_sublist.1 (hw'.prog x) h1).resolve_left hl
            · exact absurd ((List.pairwise_iff_forall_sublist.1 (hw.prog x) h1).resolve_left
                fun h => hl h.symm) hne
        · refine Or.inl ((isLocalMat_facOp _ _ _ ⟨x', l'⟩).commute (isLocalMat_facOp _ _ _ ⟨x, l⟩)
            (disjoint_left.2 fun q hq hq' => hx ?_))
          obtain ⟨a, -, rfl⟩ := mem_image.1 hq
          obtain ⟨a', -, h1⟩ := mem_image.1 hq'
          exact congrArg Sigma.fst h1
      · by_cases ht : Event.time clk (.inl ⟨x', l'⟩) < Event.time clk (.inr c)
        · exact absurd (hw.main _ _ ht) hne
        · exact Or.inl (commute_main Pp τp Pb τb hact ctrl E y m _ _ ht)
    · by_cases ht : Event.time clk v < Event.time clk (.inr c')
      · exact Or.inr (hr (hw'.main _ _ ht))
      · rcases v with l | c
        · exact Or.inl (commute_main Pp τp Pb τb hact ctrl E y m _ _ ht).symm
        · rcases (not_lt.1 ht).lt_or_eq with h1 | h1
          · exact absurd (hw.main _ _ h1) hne
          · have h2 := time_main_injective clk h1
            have h3 := hw.nodup.sublist h
            simp [h2] at h3
  exact (hf w _).trans (hp ▸ (hf w' _).symm)

omit [DecidableEq Z] in
/-- **The probabilities do not depend on the order of the events.** -/
theorem circuitProb_eq (hact : ∀ t b, act t b → (pt b).val < t + 1)
    (decB : ∀ T, Decoder (spacetime Pb T)) (ctrl : Record β Q Cp Cb act D → ℕ → Fin a)
    (read : Record β Q Cp Cb act D → (β × Q → F2) → V) (E : JointStrategy clk d Φ)
    {w w' : List (Event G k)} (hw : IsCausalOrder clk w) (hw' : IsCausalOrder clk w')
    (y : JointRecord G k Cp Cb) (v : V) :
    circuitProb Pp τp Pb τb decB ctrl read E w y v =
      circuitProb Pp τp Pb τb decB ctrl read E w' y v := by
  unfold circuitProb
  simp only [endState_eq Pp τp Pb τb hact ctrl E hw hw' y]

end Circuit

end ConstantOverheadProtocol
