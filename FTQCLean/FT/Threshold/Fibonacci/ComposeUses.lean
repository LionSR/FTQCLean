/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.ComposeWires

/-!
# Every wire of a composed circuit has one place of use

A wire of a circuit without choices is used where its qubit is used next. In a circuit composed of
postselected attempts (`CSSTower.SelectCircuit.compose`) a wire of an attempt is used inside the
attempt, or it leaves the attempt on an output qubit; then it is used, if its attempt is the chosen
one, where the slot of this output qubit is used first. This place does not depend on the attempt or
on the choices, so the composed circuit is once used when its parts are
(`CSSTower.SelectCircuit.onceUsed_compose`).

## Main definitions

* `CSSTower.target`: the next use of a qubit along a program.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section III; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Definitions 14.2, 14.3.
-/

open Finset

namespace CSSTower

section Target

variable {Q L κ : Type} [DecidableEq Q]

open Classical in
/-- **The next use of a qubit** along a list of locations: the first location that acts on it with
the position of the qubit, or the output that it is at the end. -/
noncomputable def target (out : κ → Q) : List (L × Op Q) → Q → Option ((L × Bool) ⊕ κ)
  | [], q => if h : ∃ x, out x = q then some (Sum.inr h.choose) else none
  | x :: P, q => match x.2.port q with
    | some j => some (Sum.inl (x.1, j))
    | none => target out P q

theorem target_cons_of_port {out : κ → Q} {x : L × Op Q} {P : List (L × Op Q)} {q : Q} {j : Bool}
    (h : x.2.port q = some j) : target out (x :: P) q = some (Sum.inl (x.1, j)) := by
  rw [target, h]

theorem target_cons_of_none {out : κ → Q} {x : L × Op Q} {P : List (L × Op Q)} {q : Q}
    (h : x.2.port q = none) : target out (x :: P) q = target out P q := by
  rw [target, h]

omit [DecidableEq Q] in
theorem target_nil [DecidableEq Q] {out : κ → Q} (hout : Function.Injective out) (x : κ) :
    target (L := L) out [] (out x) = some (Sum.inr x) := by
  have h : ∃ y, out y = out x := ⟨x, rfl⟩
  rw [target, dite_eq_left h]
  exact congrArg (fun y => some (Sum.inr y)) (hout h.choose_spec)

end Target

namespace SelectCircuit

section Compose

variable {ι : Type} [Fintype ι] [DecidableEq ι] {O : ι → Type} {S : ∀ i, SelectCircuit (O i)}
  {κ : ι → Type} [∀ i, Fintype (κ i)] {out : ∀ i, κ i → (S i).Q} {ok : ∀ i, O i → Bool} {M : ℕ}
  {Out : Type} {W : Circuit ((∀ i, O i) → Out)} {slot : (Σ i, κ i) → W.Q}
  {κ' : Type} {out' : κ' → W.Q}

local notation "𝒞" => compose S out ok W slot M

/-- The next use of a qubit of `W` in the composed circuit. -/
noncomputable def topTarget (out' : κ' → W.Q) (P : List (W.L × Op W.Q)) (q : W.Q) :
    Option ((CL S M W × Bool) ⊕ κ') :=
  (target out' P q).map (Sum.map (Prod.map Sum.inr id) id)

variable (S M) in
/-- **The use of a wire of the composed circuit**: for a wire of an attempt its use in the attempt
or, when it leaves the attempt, the first use of its slot in `W`; for a wire of `W` the next use of
its qubit. -/
noncomputable def useOf (consS : ∀ i, (S i).L × Bool → ((S i).L × Bool) ⊕ κ i)
    (slot : (Σ i, κ i) → W.Q) (out' : κ' → W.Q) :
    CL S M W × Bool → (CL S M W × Bool) ⊕ κ'
  | (Sum.inl ⟨i, k, l⟩, j) => match consS i (l, j) with
    | Sum.inl y => Sum.inl (inL i k y.1, y.2)
    | Sum.inr x => (topTarget out' W.prog (slot ⟨i, x⟩)).getD (Sum.inl (inL i k l, j))
  | (Sum.inr l, j) => match W.prog.dropWhile fun y => decide (y.1 ≠ l) with
    | [] => Sum.inl (Sum.inr l, j)
    | x :: P => (topTarget out' P (x.2.qubit j)).getD (Sum.inl (Sum.inr l, j))

variable {consS : ∀ i, (S i).L × Bool → ((S i).L × Bool) ⊕ κ i}

variable (consS slot out') in
/-- A wire is used where the qubit `q` of `W` is used next along `P`. -/
def UsedAt (P : List (W.L × Op W.Q)) (q : W.Q) (w : CL S M W × Bool) : Prop :=
  ∀ y, topTarget out' P q = some y → useOf S M consS slot out' w = y

/-! ### The locations of `W` -/

omit [Fintype ι] [(i : ι) → Fintype (κ i)] in
theorem port_top_inr (x : W.L × Op W.Q) (q : W.Q) :
    (x.2.map (Sum.inr : W.Q → CQ S M W) Sum.inr_injective).port (Sum.inr q) = x.2.port q :=
  Op.port_map _ _ _ _

theorem uses_top (hout' : Function.Injective out') (c : Choice (CQ S M W) (CL S M W))
    (P : List (W.L × Op W.Q)) : ∀ (pre : List (W.L × Op W.Q)), W.prog = pre ++ P →
      ∀ h : CQ S M W → Option (CL S M W × Bool),
        (∀ q w, h (Sum.inr q) = some w → UsedAt slot out' consS P q w) →
        UsesTo 𝒞 c (useOf S M consS slot out')
            (P.map fun x => (Sum.inr x.1, x.2.map Sum.inr Sum.inr_injective)) h ∧
          ∀ x w, wires 𝒞 c (P.map fun x => (Sum.inr x.1, x.2.map Sum.inr Sum.inr_injective)) h
            (Sum.inr (out' x)) = some w → useOf S M consS slot out' w = Sum.inr x := by
  induction P with
  | nil =>
    intro pre _ h hh
    refine ⟨trivial, fun x w hw => hh (out' x) w hw _ ?_⟩
    rw [topTarget, target_nil hout']
    rfl
  | cons x P ih =>
    intro pre hpre h hh
    have hd : W.prog.dropWhile (fun y => decide (y.1 ≠ x.1)) = x :: P := by
      rw [hpre]
      exact (takeWhile_split (hpre ▸ W.nodup)).2
    have hstep : ∀ q w, wireStep 𝒞 c h
        ((Sum.inr x.1, x.2.map Sum.inr Sum.inr_injective) : CL S M W × Op (CQ S M W))
          (Sum.inr q) = some w → UsedAt slot out' consS P q w := by
      intro q w hw y hy
      change (((x.2.map (Sum.inr : W.Q → CQ S M W) Sum.inr_injective).port (Sum.inr q)).map
        (Prod.mk (Sum.inr x.1))).or (h (Sum.inr q)) = some w at hw
      rw [port_top_inr] at hw
      cases hp : x.2.port q with
      | some j =>
        rw [hp] at hw
        obtain rfl := Option.some.inj hw
        change (match W.prog.dropWhile fun y => decide (y.1 ≠ x.1) with
          | [] => Sum.inl (Sum.inr x.1, j)
          | x' :: P' => (topTarget out' P' (x'.2.qubit j)).getD (Sum.inl (Sum.inr x.1, j))) = y
        rw [hd]
        change (topTarget out' P (x.2.qubit j)).getD (Sum.inl (Sum.inr x.1, j)) = y
        rw [Op.qubit_of_port hp, hy]
        rfl
      | none =>
        rw [hp] at hw
        refine hh q w hw y ?_
        rw [topTarget, target_cons_of_none hp]
        exact hy
    obtain ⟨h1, h2⟩ := ih (pre ++ [x]) (by rw [hpre]; simp) _ hstep
    refine ⟨⟨fun q j w hq hw => ?_, h1⟩, h2⟩
    rcases q with q | q
    · exfalso
      have : (Sum.inl q : CQ S M W) ∈ (x.2.map (Sum.inr : W.Q → CQ S M W)
          Sum.inr_injective).supp := by
        by_contra hn
        rw [Op.port_eq_none.mpr hn] at hq
        exact Option.some_ne_none j hq.symm
      rw [CSSTower.Op.supp_map] at this
      obtain ⟨q', -, hq'⟩ := List.mem_map.mp this
      exact Sum.inr_ne_inl hq'
    · refine hh q w hw _ ?_
      rw [port_top_inr] at hq
      rw [topTarget, target_cons_of_port hq]
      rfl

/-! ### The attempts -/

/-- The wires of an attempt. -/
def liftW (i : ι) (k : Fin (M + 1)) (w : (S i).L × Bool) : CL S M W × Bool :=
  (inL i k w.1, w.2)

/-- The fixed choices of an attempt. -/
def partChoice (c : Choice (CQ S M W) (CL S M W)) (i : ι) (k : Fin (M + 1)) :
    Choice (S i).Q (S i).L :=
  fun g => c (liftSel i k g)

theorem moves_lift (c : Choice (CQ S M W) (CL S M W)) (i : ι) (k : Fin (M + 1))
    (gs : List (Select (S i).Q (S i).L)) (h : CQ S M W → Option (CL S M W × Bool))
    (h' : (S i).Q → Option ((S i).L × Bool)) (hh : ∀ q, h (inQ i k q) = (h' q).map (liftW i k))
    (q : (S i).Q) : (gs.map (liftSel i k)).foldl (moveOf 𝒞 c) h (inQ i k q) =
      (gs.foldl ((S i).moveOf (partChoice c i k)) h' q).map (liftW i k) := by
  induction gs generalizing h h' with
  | nil => exact hh q
  | cons g gs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    refine ih _ _ fun q => ?_
    change Select.moveV ((g.slot.map (inQ i k)).zip ((g.blk _).map (inQ i k))) h h (inQ i k q) =
      Option.map (liftW i k) (Select.moveV (g.slot.zip (g.blk _)) h' h' q)
    rw [List.zip_map, ← Select.moveV_comp (Option.map (liftW i k))]
    exact (Select.moveV_map (inQ i k) (inQ_injective i k) _ _ _ (fun _ => True) _ _
      (fun p _ => (hh p.2).symm) (fun q _ => (hh q).symm) q (Or.inl trivial)).symm

/-- The choices after a location of an attempt, without the choice of the attempt. -/
theorem wireStep_liftLoc (c : Choice (CQ S M W) (CL S M W)) (i : ι) (k : Fin (M + 1))
    (x : (S i).L × Op (S i).Q) (h : CQ S M W → Option (CL S M W × Bool)) :
    wireStep 𝒞 c h (liftLoc i k x) = (if k = Fin.last M ∧
        (S i).prog.getLast?.map Prod.fst = some x.1 then [pick out ok slot i] else []).foldl
      (moveOf 𝒞 c) ((((S i).sel x.1).map (liftSel i k)).foldl (moveOf 𝒞 c)
        fun q => (((liftLoc (W := W) i k x).2.port q).map (Prod.mk (inL i k x.1))).or (h q)) := by
  rw [wireStep, sel_liftLoc, List.foldl_append]
  rfl

theorem foldl_pick_inQ (c : Choice (CQ S M W) (CL S M W)) (i i' : ι) (k' : Fin (M + 1))
    (p : Prop) [Decidable p] (h : CQ S M W → Option (CL S M W × Bool)) (q : (S i').Q) :
    (if p then [pick out ok slot i] else []).foldl (moveOf 𝒞 c) h (inQ i' k' q) =
      h (inQ i' k' q) := by
  refine foldl_moveOf_off 𝒞 c _ h fun g hg hq => ?_
  split_ifs at hg
  · obtain rfl := List.mem_singleton.mp hg
    obtain ⟨x, -, hx⟩ := List.mem_map.mp hq
    exact Sum.inr_ne_inl hx
  · exact absurd hg List.not_mem_nil

theorem wireStep_lift (c : Choice (CQ S M W) (CL S M W)) (i : ι) (k : Fin (M + 1))
    (x : (S i).L × Op (S i).Q) (h : CQ S M W → Option (CL S M W × Bool))
    (h' : (S i).Q → Option ((S i).L × Bool)) (hh : ∀ q, h (inQ i k q) = (h' q).map (liftW i k))
    (q : (S i).Q) : wireStep 𝒞 c h (liftLoc i k x) (inQ i k q) =
      ((S i).wireStep (partChoice c i k) h' x q).map (liftW i k) := by
  rw [wireStep_liftLoc, foldl_pick_inQ, wireStep]
  refine moves_lift c i k _ _ _ (fun q => ?_) q
  change (((x.2.map (inQ i k) (inQ_injective i k)).port (inQ i k q)).map _).or (h (inQ i k q)) = _
  rw [Op.port_map, hh]
  cases x.2.port q <;> rfl

/-- **The wires and their uses in an attempt** are those of the part. -/
theorem wires_lift (c : Choice (CQ S M W) (CL S M W)) (i : ι) (k : Fin (M + 1))
    (P : List ((S i).L × Op (S i).Q)) (h : CQ S M W → Option (CL S M W × Bool))
    (h' : (S i).Q → Option ((S i).L × Bool))
    (hh : ∀ q, h (inQ i k q) = (h' q).map (liftW i k)) :
    (∀ q, wires 𝒞 c (P.map (liftLoc i k)) h (inQ i k q) =
        ((S i).wires (partChoice c i k) P h' q).map (liftW i k)) ∧
      ((S i).UsesTo (partChoice c i k) (consS i) P h' →
        UsesTo 𝒞 c (useOf S M consS slot out') (P.map (liftLoc i k)) h) := by
  induction P generalizing h h' with
  | nil => exact ⟨hh, fun _ => trivial⟩
  | cons x P ih =>
    obtain ⟨h1, h2⟩ := ih _ _ (wireStep_lift (out := out) (ok := ok) (slot := slot) c i k x h h' hh)
    refine ⟨h1, fun hu => ⟨fun q j w hq hw => ?_, h2 hu.2⟩⟩
    have hs : q ∈ (liftLoc (W := W) i k x).2.supp := by
      by_contra hn
      rw [Op.port_eq_none.mpr hn] at hq
      exact Option.some_ne_none j hq.symm
    rw [liftLoc, CSSTower.Op.supp_map] at hs
    obtain ⟨q', -, rfl⟩ := List.mem_map.mp hs
    change (x.2.map (inQ i k) (inQ_injective i k)).port (inQ i k q') = some j at hq
    rw [Op.port_map] at hq
    rw [hh] at hw
    obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
    have := hu.1 q' j w' hq hw'
    change (match consS i w' with
      | Sum.inl y => Sum.inl (inL i k y.1, y.2)
      | Sum.inr x => (topTarget out' W.prog (slot ⟨i, x⟩)).getD (Sum.inl (inL i k w'.1, w'.2))) = _
    rw [this]
    rfl

/-- The other attempts keep their wires. -/
theorem wires_lift_of_ne (c : Choice (CQ S M W) (CL S M W)) {i i' : ι} {k k' : Fin (M + 1)}
    (hne : ¬ (i' = i ∧ k' = k)) (P : List ((S i).L × Op (S i).Q))
    (h : CQ S M W → Option (CL S M W × Bool)) (q : (S i').Q) :
    wires 𝒞 c (P.map (liftLoc i k)) h (inQ i' k' q) = h (inQ i' k' q) := by
  induction P generalizing h with
  | nil => rfl
  | cons x P ih =>
    refine (ih _).trans ?_
    rw [wireStep_liftLoc, foldl_pick_inQ, foldl_moveOf_off 𝒞 c _ _ fun g hg hq => ?_]
    · rw [Op.port_eq_none.mpr fun hq => ?_]
      · rfl
      · rw [liftLoc, CSSTower.Op.supp_map] at hq
        obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
        exact inQ_ne (fun h => hne ⟨h.1.symm, h.2.symm⟩) _ _ hq'
    · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
      obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
      exact inQ_ne (fun h => hne ⟨h.1.symm, h.2.symm⟩) _ _ hq'

variable (consS slot out' out) in
/-- The wires held by the slots of `W` and by the output qubits of the attempts are used where the
slots are used first. -/
def SlotInv (h : CQ S M W → Option (CL S M W × Bool)) : Prop :=
  (∀ q w, h (Sum.inr q) = some w → UsedAt slot out' consS W.prog q w) ∧
    ∀ i k x w, h (inQ i k (out i x)) = some w → UsedAt slot out' consS W.prog (slot ⟨i, x⟩) w

/-- A qubit of `W` holds after an attempt its wire or, when the attempt is chosen, the wire of an
output qubit of an attempt at its slot. -/
theorem wires_top_cases (c : Choice (CQ S M W) (CL S M W)) (i : ι) (k : Fin (M + 1))
    (h : CQ S M W → Option (CL S M W × Bool)) (hne : (S i).prog ≠ []) (q : W.Q) :
    wires 𝒞 c ((S i).prog.map (liftLoc i k)) h (Sum.inr q) = h (Sum.inr q) ∨
      ∃ k' x, q = slot ⟨i, x⟩ ∧ wires 𝒞 c ((S i).prog.map (liftLoc i k)) h (Sum.inr q) =
        wires 𝒞 c ((S i).prog.map (liftLoc i k)) h (inQ i k' (out i x)) := by
  obtain ⟨pre, z, hz⟩ : ∃ pre z, (S i).prog = pre ++ [z] :=
    ⟨_, _, (List.dropLast_append_getLast hne).symm⟩
  have hoff : ∀ x : (S i).L × Op (S i).Q, ∀ h' : CQ S M W → Option (CL S M W × Bool),
      (((S i).sel x.1).map (liftSel i k)).foldl (moveOf 𝒞 c)
        (fun q => (((liftLoc (W := W) i k x).2.port q).map (Prod.mk (inL i k x.1))).or (h' q))
          (Sum.inr q) = h' (Sum.inr q) := fun x h' => by
    rw [foldl_moveOf_off 𝒞 c _ _ fun g hg hq => ?_, Op.port_eq_none.mpr fun hq => ?_]
    · rfl
    · rw [liftLoc, CSSTower.Op.supp_map] at hq
      obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
      exact Sum.inl_ne_inr hq'
    · obtain ⟨g', -, rfl⟩ := List.mem_map.mp hg
      obtain ⟨q', -, hq'⟩ := List.mem_map.mp hq
      exact Sum.inl_ne_inr hq'
  have hpre : ∀ (P : List ((S i).L × Op (S i).Q)) (h : CQ S M W → Option (CL S M W × Bool)),
      (∀ x ∈ P, (S i).prog.getLast?.map Prod.fst ≠ some x.1) →
        wires 𝒞 c (P.map (liftLoc i k)) h (Sum.inr q) = h (Sum.inr q) := by
    intro P
    induction P with
    | nil => exact fun _ _ => rfl
    | cons x P ih =>
      intro h hP
      refine (ih _ fun y hy => hP y (List.mem_cons_of_mem _ hy)).trans ?_
      rw [wireStep_liftLoc, ite_eq_right fun hx => hP x List.mem_cons_self hx.2]
      exact hoff x h
  have hP : ∀ x ∈ pre, (S i).prog.getLast?.map Prod.fst ≠ some x.1 := by
    intro x hx he
    have hnd := (S i).nodup
    rw [hz] at he hnd
    rw [List.map_append, List.nodup_append] at hnd
    exact hnd.2.2 _ (List.mem_map_of_mem hx) z.1 (by simp) (by simpa using he.symm)
  rw [hz, List.map_append, wires_append]
  set h₁ := wires 𝒞 c (pre.map (liftLoc i k)) h with hh₁
  have h1 : h₁ (Sum.inr q) = h (Sum.inr q) := hpre pre h hP
  change wireStep 𝒞 c h₁ (liftLoc i k z) (Sum.inr q) = _ ∨ ∃ k' x, _ ∧
    wireStep 𝒞 c h₁ (liftLoc i k z) (Sum.inr q) =
      wireStep 𝒞 c h₁ (liftLoc i k z) (inQ i k' (out i x))
  rw [wireStep_liftLoc]
  set h₂ := (((S i).sel z.1).map (liftSel i k)).foldl (moveOf 𝒞 c)
    (fun q => (((liftLoc (W := W) i k z).2.port q).map (Prod.mk (inL i k z.1))).or (h₁ q)) with hh₂
  have h2 : h₂ (Sum.inr q) = h (Sum.inr q) := (hoff z h₁).trans h1
  split_ifs with hk
  swap
  · exact Or.inl h2
  rw [List.foldl_cons, List.foldl_nil]
  rcases Select.moveV_cases ((pick (M := M) (W := W) out ok slot i).slot.zip
    ((pick (M := M) (W := W) out ok slot i).blk (c (pick out ok slot i)))) h₂ h₂ (Sum.inr q)
      with h3 | ⟨b, hb, h3⟩
  · exact Or.inl (h3.trans h2)
  · refine Or.inr ?_
    change (Sum.inr q, b) ∈ (((univ : Finset (κ i)).toList.map fun x => Sum.inr (slot ⟨i, x⟩)).zip
      ((univ : Finset (κ i)).toList.map fun x => (inQ i _ (out i x) : CQ S M W))) at hb
    rw [List.zip_map'] at hb
    obtain ⟨x, -, hx⟩ := List.mem_map.mp hb
    obtain ⟨hx1, rfl⟩ := Prod.ext_iff.mp hx
    refine ⟨c (pick out ok slot i), x, (Sum.inr.inj hx1).symm, h3.trans ?_⟩
    exact (foldl_pick_inQ (out := out) (ok := ok) (slot := slot) c i i _ True h₂ (out i x)).symm

/-- **The uses of the wires along the attempts.** -/
theorem uses_attempts (hne : ∀ i, (S i).prog ≠ [])
    (hS : ∀ i, ∀ c : Choice (S i).Q (S i).L, (S i).UsesTo c (consS i) (S i).prog (fun _ => none) ∧
      ∀ x w, (S i).wires c (S i).prog (fun _ => none) (out i x) = some w →
        consS i w = Sum.inr x) (c : Choice (CQ S M W) (CL S M W))
    (ps : List (Σ _ : ι, Fin (M + 1))) (hps : ps.Nodup) :
    ∀ h : CQ S M W → Option (CL S M W × Bool), SlotInv out slot out' consS h →
      (∀ p ∈ ps, ∀ q, h (inQ p.1 p.2 q) = none) →
        UsesTo 𝒞 c (useOf S M consS slot out')
            (ps.flatMap fun p => (S p.1).prog.map (liftLoc p.1 p.2)) h ∧
          SlotInv out slot out' consS
            (wires 𝒞 c (ps.flatMap fun p => (S p.1).prog.map (liftLoc p.1 p.2)) h) := by
  induction ps with
  | nil => exact fun h hh _ => ⟨trivial, hh⟩
  | cons p ps ih =>
    obtain ⟨i, k⟩ := p
    rw [List.nodup_cons] at hps
    intro h hh h0
    obtain ⟨h1, h2⟩ := wires_lift (out := out) (ok := ok) (slot := slot) (consS := consS)
      (out' := out') c i k (S i).prog h (fun _ => none) fun q => h0 _ List.mem_cons_self q
    obtain ⟨h3, h4⟩ := hS i (partChoice c i k)
    have hO : ∀ i' k' x w, wires 𝒞 c ((S i).prog.map (liftLoc i k)) h (inQ i' k' (out i' x)) =
        some w → UsedAt slot out' consS W.prog (slot ⟨i', x⟩) w := by
      intro i' k' x w hw
      by_cases he : i' = i ∧ k' = k
      · obtain ⟨rfl, rfl⟩ := he
        rw [h1] at hw
        obtain ⟨w', hw', rfl⟩ := Option.map_eq_some_iff.mp hw
        intro y hy
        change (match consS i' w' with
          | Sum.inl y => Sum.inl (inL i' k' y.1, y.2)
          | Sum.inr x => (topTarget out' W.prog (slot ⟨i', x⟩)).getD
            (Sum.inl (inL i' k' w'.1, w'.2))) = _
        rw [h4 x w' hw']
        change (topTarget out' W.prog (slot ⟨i', x⟩)).getD _ = _
        rw [hy]
        rfl
      · rw [wires_lift_of_ne c he] at hw
        exact hh.2 i' k' x w hw
    have hW : ∀ q w, wires 𝒞 c ((S i).prog.map (liftLoc i k)) h (Sum.inr q) = some w →
        UsedAt slot out' consS W.prog q w := by
      intro q w hw
      rcases wires_top_cases (out := out) (ok := ok) (slot := slot) c i k h (hne i) q with
        h7 | ⟨k', x, rfl, h7⟩
      · exact hh.1 q w (h7.symm.trans hw)
      · exact hO i k' x w (h7.symm.trans hw)
    have hN : ∀ p ∈ ps, ∀ q, wires 𝒞 c ((S i).prog.map (liftLoc i k)) h (inQ p.1 p.2 q) = none := by
      intro p hp q
      rw [wires_lift_of_ne c (fun he => hps.1 (by
        obtain ⟨p1, p2⟩ := p
        obtain ⟨rfl, rfl⟩ := he
        exact hp))]
      exact h0 p (List.mem_cons_of_mem _ hp) q
    obtain ⟨h5, h6⟩ := ih hps.2 _ ⟨hW, hO⟩ hN
    rw [List.flatMap_cons, usesTo_append, wires_append]
    exact ⟨⟨h2 h3, h5⟩, h6⟩

/-- **Every wire of a composed circuit has one place of use**, when this holds for its parts. -/
theorem onceUsed_compose (hne : ∀ i, (S i).prog ≠ []) (hS : ∀ i, (S i).OnceUsed (out i))
    (hout' : Function.Injective out') :
    (compose S out ok W slot M).OnceUsed fun x => (Sum.inr (out' x) : CQ S M W) := by
  choose consS hconsS using hS
  refine ⟨useOf S M consS slot out', fun c => ?_⟩
  rw [prog_eq_allAtt]
  obtain ⟨h1, h2⟩ := uses_attempts (ok := ok) (slot := slot) (out' := out') hne hconsS c
    (allAtt M) nodup_allAtt (fun _ => none)
    ⟨fun _ _ h => (Option.some_ne_none _ h.symm).elim,
      fun _ _ _ _ h => (Option.some_ne_none _ h.symm).elim⟩ fun _ _ _ => rfl
  obtain ⟨h3, h4⟩ := uses_top (ok := ok) (consS := consS) hout' c W.prog [] rfl _ h2.1
  refine ⟨(usesTo_append _).mpr ⟨h1, h3⟩, fun x w hw => h4 x w ?_⟩
  rw [wires_append] at hw
  exact hw

end Compose

end SelectCircuit

end CSSTower
