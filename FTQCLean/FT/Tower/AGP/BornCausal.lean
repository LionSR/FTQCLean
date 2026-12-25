/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Born
import FTQCLean.FT.Tower.AGP.Step

/-!
# The classical control of the simulation is causal

The simulation `AGP.ft` reads the record in three places: the choice of the attempt (`AGP.pick`)
reads the verifications of the attempts before it, the correction of an error correction reads
its own measurements, and the control of the simulated circuit reads the decoded records of the
simulated locations before it. So the control of `AGP.ft P` is causal if that of `P` is
(`AGP.causal_ft`), and the Born rule of the simulation is a probability distribution
(`AGP.sum_arecDist_ft`).
-/

namespace AGP

open CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- The control of a step agrees on the records `ρ` and `ρ'`. -/
def Ctl (ρ ρ' : L → Bool) : AStep Q L → Prop
  | .loc _ _ => True
  | .sel _ c => c ρ = c ρ'
  | .fix _ f g => f ρ = f ρ' ∧ g ρ = g ρ'

/-- **The control of a program reads only the labels in `S` and those of earlier locations.** -/
def CausalFrom : (L → Prop) → List (AStep Q L) → Prop
  | _, [] => True
  | S, x :: P => (∀ ρ ρ' : L → Bool, (∀ l, S l → ρ l = ρ' l) → Ctl ρ ρ' x) ∧
      CausalFrom (fun l => S l ∨ x.lab? = some l) P

omit [DecidableEq Q] [DecidableEq L] in
theorem CausalFrom.mono : ∀ {P : List (AStep Q L)} {S S' : L → Prop}, (∀ l, S l → S' l) →
    CausalFrom S P → CausalFrom S' P
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, h, ⟨h1, h2⟩ =>
    ⟨fun ρ ρ' hρ => h1 ρ ρ' fun l hl => hρ l (h l hl),
      CausalFrom.mono (fun l hl => hl.imp (h l) id) h2⟩

omit [DecidableEq Q] [DecidableEq L] in
theorem causalFrom_append : ∀ {A B : List (AStep Q L)} {S : L → Prop}, CausalFrom S A →
    CausalFrom (fun l => S l ∨ l ∈ labels A) B → CausalFrom S (A ++ B)
  | [], _, _, _, hB => hB.mono fun l hl => hl.elim id (by simp)
  | x :: A, _, _, ⟨h1, h2⟩, hB => ⟨h1, causalFrom_append h2 (hB.mono fun l hl => by
      rcases hl with hl | hl
      · exact Or.inl (Or.inl hl)
      · cases x with
        | loc l' op =>
          simp only [labels_loc, List.mem_cons] at hl
          rcases hl with rfl | hl
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr hl
        | sel => exact Or.inr (by simpa using hl)
        | fix => exact Or.inr (by simpa using hl))⟩

omit [DecidableEq Q] [DecidableEq L] in
/-- A program of locations reads nothing. -/
theorem causalFrom_locs {S : L → Prop} :
    ∀ {P : List (AStep Q L)}, (∀ x ∈ P, ∃ l op, x = .loc l op) → CausalFrom S P
  | [], _ => trivial
  | x :: P, h => by
    obtain ⟨l, op, rfl⟩ := h x (by simp)
    exact ⟨fun _ _ _ => trivial, causalFrom_locs fun y hy => h y (by simp [hy])⟩

omit [DecidableEq Q] [DecidableEq L] in
theorem CausalFrom.split : ∀ {P₁ : List (AStep Q L)} {S : L → Prop} {x : AStep Q L}
    {P₂ : List (AStep Q L)}, CausalFrom S (P₁ ++ x :: P₂) → ∀ ρ ρ' : L → Bool,
      (∀ l, S l ∨ l ∈ labels P₁ → ρ l = ρ' l) → Ctl ρ ρ' x
  | [], _, _, _, ⟨h, _⟩, ρ, ρ', hρ => h ρ ρ' fun l hl => hρ l (Or.inl hl)
  | y :: P₁, _, _, _, ⟨_, h⟩, ρ, ρ', hρ => CausalFrom.split h ρ ρ' fun l hl => hρ l (by
      rcases hl with (hl | hl) | hl
      · exact Or.inl hl
      · cases y <;> simp_all [AStep.lab?]
      · cases y <;> simp_all)

omit [DecidableEq Q] [DecidableEq L] in
theorem CausalFrom.causal {P : List (AStep Q L)} (h : CausalFrom (fun _ => False) P) :
    Causal P := by
  intro P₁ x P₂ e ρ ρ' hρ
  subst e
  have := h.split ρ ρ' fun l hl => hρ l (hl.resolve_left id)
  cases x <;> exact this

omit [DecidableEq Q] [DecidableEq L] in
/-- Steps of the control without labels, each reading only the labels in `S`. -/
theorem causalFrom_ctl {S : L → Prop} : ∀ {P : List (AStep Q L)},
    (∀ x ∈ P, x.lab? = none ∧ ∀ ρ ρ' : L → Bool, (∀ l, S l → ρ l = ρ' l) → Ctl ρ ρ' x) →
    CausalFrom S P
  | [], _ => trivial
  | x :: P, h => by
    refine ⟨(h x (by simp)).2, (causalFrom_ctl fun y hy => h y (by simp [hy])).mono ?_⟩
    exact fun l hl => Or.inl hl

/-! ### The gadgets -/

section Gadgets

omit [DecidableEq L] in
theorem att_mem_ancL (σ : Slot L) (t : Fin 3) (x : AL) : att σ t x ∈ ancL σ := by
  have hx := mem_attL x
  fin_cases t <;> simp [ancL, hx]

omit [DecidableEq Q] [DecidableEq L] in
theorem causalFrom_ancS (S : FL L → Prop) (σ : Slot L) : CausalFrom S (ancS Q σ) :=
  causalFrom_locs fun x hx => by
    simp only [ancS, attS, List.mem_append, List.mem_map] at hx
    rcases hx with (⟨y, -, rfl⟩ | ⟨y, -, rfl⟩) | ⟨y, -, rfl⟩ <;> exact ⟨_, _, rfl⟩

omit [DecidableEq Q] [DecidableEq L] in
/-- The selections of the ancilla `σ` read only its verifications. -/
theorem causalFrom_sels (S : FL L → Prop) (σ : Slot L) (hS : ∀ x, x ∈ ancL σ → S x)
    (g : Fin 7 → FQ Q L) (k : Fin 3 → Fin 7 → FQ Q L) :
    CausalFrom S ((List.finRange 7).map fun i => AStep.sel (g i) fun r => k (pick r σ) i) :=
  causalFrom_ctl fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    refine ⟨rfl, fun ρ ρ' hρ => ?_⟩
    simp only [Ctl]
    rw [pick_congr fun t x => hρ _ (hS _ (att_mem_ancL σ t x))]

omit [DecidableEq Q] [DecidableEq L] in
theorem causalFrom_tloc (S : FL L → Prop) {B : Type} (lab : Fin 7 → FL L)
    (f : Fin 7 → Op (B × Fin 7)) : CausalFrom S (tloc lab f) :=
  causalFrom_locs fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, _, rfl⟩

omit [DecidableEq Q] [DecidableEq L] in
theorem causalFrom_halfS (S : FL L → Prop) (e : L × Bool) (q : Q) (h : Bool) :
    CausalFrom S (halfS e q h) := by
  unfold halfS
  refine causalFrom_append (causalFrom_append (causalFrom_append (causalFrom_append
    (causalFrom_ancS S _) (causalFrom_sels _ _ (fun x hx => Or.inr (by rw [labels_ancS]; exact hx))
      (fun i => (.inr (.inr (e, h), 0, false), i)) fun t i => (.inr (.inr (e, h), t, false), i)))
    (causalFrom_tloc _ _ _)) (causalFrom_tloc _ _ _)) ?_
  refine causalFrom_ctl fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
  refine ⟨rfl, fun ρ ρ' hρ => ?_⟩
  have hm : mrec ρ e h = mrec ρ' e h := funext fun j => hρ _ (Or.inr (by
    simp only [labels_append, labels_map_loc, List.mem_append, List.mem_map, List.mem_finRange,
      true_and]
    exact Or.inr ⟨j, rfl⟩))
  simp only [Ctl, hm]
  exact ⟨trivial, trivial⟩

omit [DecidableEq Q] [DecidableEq L] in
theorem causalFrom_ecS (S : FL L → Prop) (e : L × Bool) (q : Q) : CausalFrom S (ecS e q) :=
  causalFrom_append (causalFrom_halfS _ _ _ _) (causalFrom_halfS _ _ _ _)

omit [DecidableEq Q] [DecidableEq L] in
theorem gad_mem_ftStep (l : L) (op : Op Q) (i : Fin 7) :
    gad l i ∈ labels (ftStep (.loc l op)) := by
  cases op <;> simp [ftStep, labels_append, labels_map_loc]

omit [DecidableEq Q] [DecidableEq L] in
theorem causalFrom_ftStep (S : FL L → Prop) (S' : L → Prop) (hS : ∀ l i, S' l → S (gad l i))
    (t : AStep Q L) (ht : ∀ ρ ρ' : L → Bool, (∀ l, S' l → ρ l = ρ' l) → Ctl ρ ρ' t) :
    CausalFrom S (ftStep t) := by
  have hd : ∀ ρ ρ' : FL L → Bool, (∀ x, S x → ρ x = ρ' x) → ∀ l, S' l → drec ρ l = drec ρ' l :=
    fun ρ ρ' hρ l hl => by
      have : (fun i => ρ (gad l i)) = fun i => ρ' (gad l i) := funext fun i => hρ _ (hS l i hl)
      simp only [drec, this]
  cases t with
  | loc l op =>
    cases op with
    | prep q =>
      refine causalFrom_append (causalFrom_append (causalFrom_append (causalFrom_ancS S _)
        (causalFrom_sels _ _ (fun x hx => Or.inr (by rw [labels_ancS]; exact hx))
          (fun i => (.inl q, i)) fun t i => (.inr (.inl l, t, false), i)))
        (causalFrom_tloc _ _ _)) (causalFrom_ecS _ _ _)
    | cnot a c h =>
      exact causalFrom_append (causalFrom_append (causalFrom_tloc _ _ _) (causalFrom_ecS _ _ _))
        (causalFrom_ecS _ _ _)
    | meas q => exact causalFrom_tloc _ _ _
    | wait q => exact causalFrom_append (causalFrom_tloc _ _ _) (causalFrom_ecS _ _ _)
  | sel q c =>
    refine causalFrom_ctl fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    refine ⟨rfl, fun ρ ρ' hρ => ?_⟩
    have := ht (drec ρ) (drec ρ') (hd ρ ρ' hρ)
    simp only [Ctl] at this ⊢
    rw [this]
  | fix q f g =>
    refine causalFrom_ctl fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    refine ⟨rfl, fun ρ ρ' hρ => ?_⟩
    have := ht (drec ρ) (drec ρ') (hd ρ ρ' hρ)
    simp only [Ctl] at this ⊢
    exact this

omit [DecidableEq Q] [DecidableEq L] in
/-- **The control of the simulation is causal** if that of the simulated circuit is. -/
theorem causalFrom_ft : ∀ (P : List (AStep Q L)) (S : FL L → Prop) (S' : L → Prop),
    (∀ l i, S' l → S (gad l i)) → CausalFrom S' P → CausalFrom S (ft P)
  | [], _, _, _, _ => trivial
  | t :: P, S, S', hS, ⟨h1, h2⟩ => by
    rw [ft, List.flatMap_cons]
    refine causalFrom_append (causalFrom_ftStep S S' hS t h1)
      (causalFrom_ft P _ _ (fun l i hl => ?_) h2)
    rcases hl with hl | hl
    · exact Or.inl (hS l i hl)
    · cases t with
      | loc l' op =>
        cases hl
        exact Or.inr (gad_mem_ftStep l op i)
      | sel => cases hl
      | fix => cases hl

end Gadgets

/-- **The Born rule of the simulation is a probability distribution**: if the classical control
of the circuit `P` is causal and its locations have distinct labels, the Born probabilities of
the records of its simulation `AGP.ft P` sum to one, for every Pauli fault pattern. -/
theorem sum_arecDist_ft [Fintype Q] [Fintype L] (P : List (AStep Q L)) (hn : (labels P).Nodup)
    (hc : CausalFrom (fun _ => False) P) (β : L → Bool) (F : FL L → Fault) :
    ∑ ρ, arecDist (ftB β) F ctlM (ft P) ρ = 1 :=
  sum_arecDist_ctl (ft P) (nodup_labels_ft hn)
    (causalFrom_ft P _ _ (fun _ _ h => h.elim) hc).causal

end AGP
