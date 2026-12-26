/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.BornRun

/-!
# Every qubit of the simulation is prepared before it is used

The Born rule of `FTQCLean.FT.Tower.AGP.BornRun` needs that every location other than a
preparation acts on prepared qubits (`AGP.PrepFirstA`). This file proves it for the simulation
`AGP.ft P` of a circuit `P` that has it.

## General lemmas

`AGP.Then S P K` says that `P`, run after the qubits of `S` are prepared, uses only prepared
qubits, and that the prepared qubits at its end satisfy `K`, whatever the record. It composes
along programs (`AGP.Then.append`) and is monotone (`AGP.Then.mono`). Lists of locations are
decided by computation (`AGP.reqAll_iff`, `AGP.finS_eq`) and moved to other wires
(`AGP.reqAll_map`); exchanges are handled coordinate by coordinate (`AGP.then_coords`).

## The gadgets

* An attempt prepares its ancilla and keeps the other qubits, from any prepared qubits
  (`AGP.then_attS`, by `decide +kernel` on the 57 locations; the file compiles in about 20 s);
  so do the three attempts (`AGP.then_ancS`).
* An error correction keeps the prepared data blocks, if its data block is prepared
  (`AGP.then_ecS`).
* **The simulation** (`AGP.prepFirstA_ft`): if every qubit of `P` is prepared before it is used,
  so is every qubit of `AGP.ft P`. The proof follows every coordinate `i` of the blocks along its
  own run of `P` (`AGP.Sim`): an exchange of the simulation acts on one coordinate, and each
  exchange reads the record anew.
-/

namespace AGP

open CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **`P` uses only prepared qubits, and the prepared qubits at its end satisfy `K`**, whatever
the record. -/
def Then : Set Q → List (AStep Q L) → (Set Q → Prop) → Prop
  | S, [], K => K S
  | S, .loc _ op :: P, K => Req S op ∧ Then (nextS S op) P K
  | S, .sel q c :: P, K => ∀ r, Then (Equiv.swap q (c r) ⁻¹' S) P K
  | S, .fix _ _ _ :: P, K => Then S P K

omit [DecidableEq L] in
theorem then_true_iff : ∀ (S : Set Q) (P : List (AStep Q L)),
    Then S P (fun _ => True) ↔ PrepFirstA S P
  | _, [] => Iff.rfl
  | _, .loc _ _ :: P => and_congr Iff.rfl (then_true_iff _ P)
  | _, .sel _ _ :: P => forall_congr' fun _ => then_true_iff _ P
  | S, .fix _ _ _ :: P => then_true_iff S P

omit [DecidableEq L] in
theorem then_append : ∀ (S : Set Q) (A B : List (AStep Q L)) (K : Set Q → Prop),
    Then S (A ++ B) K ↔ Then S A (fun T => Then T B K)
  | _, [], _, _ => Iff.rfl
  | _, .loc _ _ :: A, B, K => and_congr Iff.rfl (then_append _ A B K)
  | _, .sel _ _ :: A, B, K => forall_congr' fun _ => then_append _ A B K
  | S, .fix _ _ _ :: A, B, K => then_append S A B K

omit [DecidableEq Q] [DecidableEq L] in
theorem req_mono {S S' : Set Q} (h : S ⊆ S') : ∀ {op : Op Q}, Req S op → Req S' op
  | .prep _, _ => trivial
  | .cnot _ _ _, ⟨ha, hc⟩ => ⟨h ha, h hc⟩
  | .meas _, hq => h hq
  | .wait _, hq => h hq

omit [DecidableEq Q] [DecidableEq L] in
theorem nextS_mono {S S' : Set Q} (h : S ⊆ S') : ∀ op : Op Q, nextS S op ⊆ nextS S' op
  | .prep _ => Set.insert_subset_insert h
  | .cnot _ _ _ => h
  | .meas _ => Set.sdiff_subset_sdiff_left h
  | .wait _ => h

omit [DecidableEq L] in
/-- **Monotonicity**: more prepared qubits, and a weaker condition at the end. -/
theorem Then.mono : ∀ {P : List (AStep Q L)} {S S' : Set Q} {K K' : Set Q → Prop},
    Then S P K → S ⊆ S' → (∀ T T', T ⊆ T' → K T → K' T') → Then S' P K'
  | [], _, _, _, _, h, hS, hK => hK _ _ hS h
  | .loc _ op :: P, _, _, _, _, ⟨h1, h2⟩, hS, hK =>
    ⟨req_mono hS h1, Then.mono (P := P) h2 (nextS_mono hS op) hK⟩
  | .sel _ _ :: P, _, _, _, _, h, hS, hK => fun r =>
    Then.mono (P := P) (h r) (fun _ hu => hS hu) hK
  | .fix _ _ _ :: P, _, _, _, _, h, hS, hK => Then.mono (P := P) h hS hK

omit [DecidableEq L] in
theorem prepFirstA_mono {P : List (AStep Q L)} {S S' : Set Q} (h : PrepFirstA S P)
    (hS : S ⊆ S') : PrepFirstA S' P :=
  (then_true_iff S' P).mp (((then_true_iff S P).mpr h).mono hS fun _ _ _ _ => trivial)

/-! ### Programs of locations -/

/-- The prepared qubits after a list of locations. -/
def finS (S : Set Q) (P : List (L × Op Q)) : Set Q :=
  P.foldl (fun S x => nextS S x.2) S

/-- Every location of a list acts on prepared qubits. -/
def ReqAll : Set Q → List (L × Op Q) → Prop
  | _, [] => True
  | S, x :: P => Req S x.2 ∧ ReqAll (nextS S x.2) P

omit [DecidableEq L] in
theorem then_locs : ∀ (S : Set Q) (P : List (L × Op Q)) (K : Set Q → Prop),
    Then S (locs P) K ↔ ReqAll S P ∧ K (finS S P)
  | S, [], K => by simp [Then, ReqAll, finS]
  | S, x :: P, K => by
    rw [locs, List.map_cons, Then, ← locs, then_locs, ReqAll, and_assoc]
    rfl

omit [DecidableEq L] in
theorem Then.imp : ∀ {P : List (AStep Q L)} {S : Set Q} {K K' : Set Q → Prop},
    (∀ T, K T → K' T) → Then S P K → Then S P K'
  | [], _, _, _, hK, h => hK _ h
  | .loc _ _ :: P, _, _, _, hK, ⟨h1, h2⟩ => ⟨h1, Then.imp (P := P) hK h2⟩
  | .sel _ _ :: P, _, _, _, hK, h => fun r => Then.imp (P := P) hK (h r)
  | .fix _ _ _ :: P, _, _, _, hK, h => Then.imp (P := P) hK h

omit [DecidableEq L] in
/-- **Composition**: if `A` ends with prepared qubits satisfying `K₁`, and `B` run after any
such qubits ends with `K₂`, so does `A ++ B`. -/
theorem Then.append {A B : List (AStep Q L)} {S : Set Q} {K₁ K₂ : Set Q → Prop}
    (hA : Then S A K₁) (hB : ∀ T, K₁ T → Then T B K₂) : Then S (A ++ B) K₂ :=
  (then_append S A B K₂).mpr (hA.imp hB)

omit [DecidableEq Q] [DecidableEq L] in
theorem reqAll_mono : ∀ {P : List (L × Op Q)} {S S' : Set Q}, ReqAll S P → S ⊆ S' →
    ReqAll S' P
  | [], _, _, _, _ => trivial
  | x :: P, _, _, ⟨h1, h2⟩, hS => ⟨req_mono hS h1, reqAll_mono (P := P) h2 (nextS_mono hS x.2)⟩

omit [DecidableEq Q] [DecidableEq L] in
theorem finS_mono : ∀ {P : List (L × Op Q)} {S S' : Set Q}, S ⊆ S' → finS S P ⊆ finS S' P
  | [], _, _, h => h
  | x :: P, _, _, h => finS_mono (P := P) (nextS_mono h x.2)

/-! ### Computing with prepared qubits -/

/-- The prepared qubits after a location, as a function to `Bool`. -/
def nextB (S : Q → Bool) : Op Q → Q → Bool
  | .prep q => Function.update S q true
  | .meas q => Function.update S q false
  | _ => S

/-- What a location needs, as a `Bool`. -/
def reqB (S : Q → Bool) : Op Q → Bool
  | .prep _ => true
  | .cnot a c _ => S a && S c
  | .meas q => S q
  | .wait q => S q

/-- Every location of a list acts on prepared qubits, as a `Bool`. -/
def reqAllB : (Q → Bool) → List (L × Op Q) → Bool
  | _, [] => true
  | S, x :: P => reqB S x.2 && reqAllB (nextB S x.2) P

/-- The prepared qubits after a list of locations, as a function to `Bool`. -/
def finB (S : Q → Bool) (P : List (L × Op Q)) : Q → Bool :=
  P.foldl (fun S x => nextB S x.2) S

omit [DecidableEq L] in
theorem nextS_eq (S : Q → Bool) (op : Op Q) :
    nextS {u | S u = true} op = {u | nextB S op u = true} := by
  cases op with
  | prep q =>
    ext u; by_cases h : u = q <;> simp [nextS, nextB, h, Function.update_apply]
  | meas q =>
    ext u; by_cases h : u = q <;> simp [nextS, nextB, h, Function.update_apply]
  | cnot => rfl
  | wait => rfl

omit [DecidableEq Q] [DecidableEq L] in
theorem req_iff (S : Q → Bool) (op : Op Q) : Req {u | S u = true} op ↔ reqB S op = true := by
  cases op <;> simp [Req, reqB]

omit [DecidableEq L] in
theorem reqAll_iff : ∀ (S : Q → Bool) (P : List (L × Op Q)),
    ReqAll {u | S u = true} P ↔ reqAllB S P = true
  | _, [] => by simp [ReqAll, reqAllB]
  | S, x :: P => by
    rw [ReqAll, reqAllB, nextS_eq, reqAll_iff _ P, req_iff, Bool.and_eq_true]

omit [DecidableEq L] in
theorem finS_eq : ∀ (S : Q → Bool) (P : List (L × Op Q)),
    finS {u | S u = true} P = {u | finB S P u = true}
  | _, [] => rfl
  | S, x :: P => by
    rw [finS, List.foldl_cons, ← finS, nextS_eq, finS_eq _ P]
    rfl

/-! ### An attempt -/

theorem reqAllB_attP : reqAllB (fun _ => false) attP = true := by decide +kernel

theorem finB_attP (i : Fin 7) : finB (fun _ => false) attP (false, i) = true := by
  revert i; decide +kernel

/-- **An attempt uses only prepared qubits, and prepares its ancilla**, from any prepared
qubits. -/
theorem attP_prep (S : Set (Bool × Fin 7)) :
    ReqAll S attP ∧ ∀ i, ((false, i) : Bool × Fin 7) ∈ finS S attP := by
  have h0 : ({u | (fun _ => false) u = true} : Set (Bool × Fin 7)) ⊆ S := fun _ h => by
    simp at h
  refine ⟨reqAll_mono ((reqAll_iff _ _).mpr reqAllB_attP) h0, fun i => finS_mono h0 ?_⟩
  rw [finS_eq]
  exact finB_attP i

/-! ### Programs on other wires -/

section Map

variable {Q₀ L₀ : Type} [DecidableEq Q₀] (ι : Q₀ → Q) (hι : Function.Injective ι)

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Q₀] in
theorem req_map (S : Set Q) (op : Op Q₀) : Req S (op.map ι hι) ↔ Req (ι ⁻¹' S) op := by
  cases op <;> rfl

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Q₀] in
theorem nextS_map_preimage (S : Set Q) (op : Op Q₀) :
    ι ⁻¹' nextS S (op.map ι hι) = nextS (ι ⁻¹' S) op := by
  cases op <;> ext u <;> simp [nextS, Op.map, hι.eq_iff]

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Q₀] in
theorem nextS_map_out (S : Set Q) (op : Op Q₀) {u : Q} (hu : u ∉ Set.range ι) :
    u ∈ nextS S (op.map ι hι) ↔ u ∈ S := by
  have h : ∀ q, u ≠ ι q := fun q e => hu ⟨q, e.symm⟩
  cases op <;> simp [nextS, Op.map, h]

/-- A program of locations moved to the wires `ι` and the labels `lab`. -/
def mapP (lab : L₀ → L) (P : List (L₀ × Op Q₀)) : List (L × Op Q) :=
  P.map fun x => (lab x.1, x.2.map ι hι)

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Q₀] in
theorem reqAll_map (lab : L₀ → L) : ∀ (S : Set Q) (P : List (L₀ × Op Q₀)),
    ReqAll S (mapP ι hι lab P) ↔ ReqAll (ι ⁻¹' S) P
  | _, [] => Iff.rfl
  | S, x :: P => by
    rw [mapP, List.map_cons, ReqAll, ← mapP, reqAll_map lab _ P, nextS_map_preimage, req_map,
      ReqAll]

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Q₀] in
theorem finS_map_preimage (lab : L₀ → L) : ∀ (S : Set Q) (P : List (L₀ × Op Q₀)),
    ι ⁻¹' finS S (mapP ι hι lab P) = finS (ι ⁻¹' S) P
  | _, [] => rfl
  | S, x :: P => by
    rw [mapP, List.map_cons, finS, List.foldl_cons, ← finS, ← mapP, finS_map_preimage lab _ P,
      nextS_map_preimage]
    rfl

omit [DecidableEq Q] [DecidableEq L] [DecidableEq Q₀] in
theorem finS_map_out (lab : L₀ → L) {u : Q} (hu : u ∉ Set.range ι) :
    ∀ (S : Set Q) (P : List (L₀ × Op Q₀)), u ∈ finS S (mapP ι hι lab P) ↔ u ∈ S
  | _, [] => Iff.rfl
  | S, x :: P => by
    rw [mapP, List.map_cons, finS, List.foldl_cons, ← finS, ← mapP, finS_map_out lab hu _ P,
      nextS_map_out ι hι _ _ hu]

end Map

/-! ### Steps of the control, and transversal locations -/

/-- The prepared qubits outside `W` are kept. -/
def Keeps (W : Set Q) (T T' : Set Q) : Prop :=
  ∀ u, u ∉ W → u ∈ T → u ∈ T'


section Steps

variable {ι : Type}

omit [DecidableEq L] in
theorem swap_preimage_superset {T : Set Q} {a b : Q} (ha : a ∈ T) (hb : b ∈ T) :
    T ⊆ Equiv.swap a b ⁻¹' T := by
  intro u hu
  change Equiv.swap a b u ∈ T
  rcases eq_or_ne u a with rfl | h1
  · rwa [Equiv.swap_apply_left]
  rcases eq_or_ne u b with rfl | h2
  · rwa [Equiv.swap_apply_right]
  rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]

omit [DecidableEq L] in
/-- Exchanges of prepared wires keep the prepared qubits. -/
theorem then_sels (T₀ : Set Q) : ∀ (P : List (AStep Q L)),
    (∀ x ∈ P, ∃ a c, x = .sel a c ∧ a ∈ T₀ ∧ ∀ r, c r ∈ T₀) →
    ∀ T, T₀ ⊆ T → Then T P fun T' => T ⊆ T'
  | [], _, _, _ => fun _ h => h
  | x :: P, h, T, hT => by
    obtain ⟨a, c, rfl, ha, hc⟩ := h x (by simp)
    intro r
    have hs := swap_preimage_superset (hT ha) (hT (hc r))
    exact (then_sels T₀ P (fun y hy => h y (by simp [hy])) _ (hT.trans hs)).imp
      fun T' h' => hs.trans h'

omit [DecidableEq L] in
/-- Pauli corrections do not change the prepared qubits. -/
theorem then_fixes : ∀ (P : List (AStep Q L)), (∀ x ∈ P, ∃ q f g, x = .fix q f g) →
    ∀ {T : Set Q} {K : Set Q → Prop}, K T → Then T P K
  | [], _, _, _, h => h
  | x :: P, h, _, _, hK => by
    obtain ⟨q, f, g, rfl⟩ := h x (by simp)
    exact then_fixes P (fun y hy => h y (by simp [hy])) hK

omit [DecidableEq L] in
/-- Locations that do not change the prepared qubits (`CNOT`s and waits) on prepared qubits. -/
theorem then_keep (lab : ι → L) (f : ι → Op Q) (hf : ∀ i S, nextS S (f i) = S) :
    ∀ (is : List ι) (T : Set Q), (∀ i ∈ is, Req T (f i)) →
      Then T (is.map fun i => AStep.loc (lab i) (f i)) fun T' => T ⊆ T'
  | [], _, _ => le_rfl
  | i :: is, T, h => by
    refine ⟨h i (by simp), ?_⟩
    rw [hf]
    exact then_keep lab f hf is T fun j hj => h j (by simp [hj])

omit [DecidableEq L] in
/-- Measurements of distinct prepared qubits keep the other prepared qubits. -/
theorem then_meas (lab : ι → L) (w : ι → Q) :
    ∀ (is : List ι) (T : Set Q), (is.map w).Nodup → (∀ i ∈ is, w i ∈ T) →
      Then T (is.map fun i => AStep.loc (lab i) (.meas (w i))) (Keeps (Set.range w) T)
  | [], _, _, _ => fun _ _ h => h
  | i :: is, T, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    refine ⟨h i (by simp), ?_⟩
    have hT : ∀ j ∈ is, w j ∈ nextS T (.meas (w i)) := fun j hj =>
      ⟨h j (by simp [hj]), fun e => hn.1 (by
        rw [Set.mem_singleton_iff] at e
        exact e ▸ List.mem_map_of_mem hj)⟩
    exact (then_meas lab w is _ hn.2 hT).imp
      fun T' hk u hu hT => hk u hu ⟨hT, fun e => hu ⟨i, e.symm⟩⟩

end Steps

/-! ### The gadgets -/

section Gadgets

omit [DecidableEq Q] in
theorem Keeps.trans {W : Set Q} {T₁ T₂ T₃ : Set Q} (h₁ : Keeps W T₁ T₂) (h₂ : Keeps W T₂ T₃) :
    Keeps W T₁ T₃ := fun u hu h => h₂ u hu (h₁ u hu h)

omit [DecidableEq Q] in
theorem Keeps.mono {W W' : Set Q} {T T' : Set Q} (h : Keeps W T T') (hW : W ⊆ W') :
    Keeps W' T T' := fun u hu => h u fun h' => hu (hW h')

/-- The wires of the slot `σ`. -/
def slotW (Q : Type) (σ : Slot L) : Set (FQ Q L) :=
  {u | ∃ t b i, u = (.inr (σ, t, b), i)}

omit [DecidableEq Q] [DecidableEq L] in
theorem attS_eq (σ : Slot L) (t : Fin 3) :
    attS Q σ t = locs (mapP (attι σ t) (attι_injective σ t) (att σ t) attP) := by
  simp [attS, locs, mapP]

/-- **An attempt uses only prepared qubits, keeps the other qubits, and prepares its
ancilla.** -/
theorem then_attS (σ : Slot L) (t : Fin 3) (T : Set (FQ Q L)) :
    Then T (attS Q σ t) fun T' => Keeps (Set.range (attι σ t)) T T' ∧
      ∀ i, ((.inr (σ, t, false), i) : FQ Q L) ∈ T' := by
  rw [attS_eq, then_locs]
  obtain ⟨h1, h2⟩ := attP_prep (attι σ t ⁻¹' T)
  refine ⟨(reqAll_map _ _ _ _ _).mpr h1, fun u hu hT => ?_, fun i => ?_⟩
  · exact (finS_map_out _ _ _ hu _ _).mpr hT
  · have := h2 i
    rw [← finS_map_preimage (attι σ t) (attι_injective σ t) (att σ t)] at this
    exact this

omit [DecidableEq Q] [DecidableEq L] in
theorem attι_mem_slotW (σ : Slot L) (t : Fin 3) : Set.range (attι σ t) ⊆ slotW Q σ := by
  rintro _ ⟨x, rfl⟩
  exact ⟨t, x.1, x.2, rfl⟩

/-- **The three attempts use only prepared qubits, keep the other qubits, and prepare their
ancillas.** -/
theorem then_ancS (σ : Slot L) (T : Set (FQ Q L)) :
    Then T (ancS Q σ) fun T' => Keeps (slotW Q σ) T T' ∧
      ∀ t i, ((.inr (σ, t, false), i) : FQ Q L) ∈ T' := by
  have hne : ∀ t t' : Fin 3, t ≠ t' → ∀ i,
      ((.inr (σ, t, false), i) : FQ Q L) ∉ Set.range (attι σ t') := by
    rintro t t' h i ⟨x, hx⟩
    simp only [attι, Prod.mk.injEq, Sum.inr.injEq] at hx
    exact h hx.1.2.1.symm
  unfold ancS
  refine (then_attS σ 0 T).append fun T₁ ⟨k₁, a₁⟩ => ?_
  refine (then_attS σ 1 T₁).append fun T₂ ⟨k₂, a₂⟩ => ?_
  refine (then_attS σ 2 T₂).imp fun T₃ ⟨k₃, a₃⟩ => ⟨?_, fun t i => ?_⟩
  · exact ((k₁.mono (attι_mem_slotW σ 0)).trans (k₂.mono (attι_mem_slotW σ 1))).trans
      (k₃.mono (attι_mem_slotW σ 2))
  · fin_cases t
    · exact k₃ _ (hne 0 2 (by decide) i) (k₂ _ (hne 0 1 (by decide) i) (a₁ i))
    · exact k₃ _ (hne 1 2 (by decide) i) (a₂ i)
    · exact a₃ i

/-- The wires of the blocks of the simulated qubits. -/
def dataW (Q : Type) : Set (FQ Q L) :=
  {u | ∃ q i, u = (.inl q, i)}

omit [DecidableEq Q] [DecidableEq L] in
theorem slotW_subset (σ : Slot L) : slotW Q σ ⊆ (dataW Q)ᶜ := by
  rintro _ ⟨t, b, i, rfl⟩ ⟨q, j, h⟩
  cases h

/-- **Half of an error correction uses only prepared qubits and keeps the prepared data**, if
its data block is prepared. -/
theorem then_halfS (e : L × Bool) (q : Q) (h : Bool) (T : Set (FQ Q L))
    (hq : ∀ i, ((.inl q, i) : FQ Q L) ∈ T) :
    Then T (halfS e q h) (Keeps (slotW Q (.inr (e, h))) T) := by
  rw [halfS, List.append_assoc, List.append_assoc, List.append_assoc]
  refine (then_ancS _ T).append fun T₁ ⟨k₁, a₁⟩ => ?_
  have hd : ∀ i, ((.inl q, i) : FQ Q L) ∈ T₁ := fun i =>
    k₁ _ (fun hw => slotW_subset _ hw ⟨q, i, rfl⟩) (hq i)
  refine (then_sels {u | u ∈ T₁} _ ?_ T₁ le_rfl).append fun T₂ h₂ => ?_
  · intro x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, _, rfl, a₁ 0 i, fun r => a₁ _ i⟩
  refine (then_keep (ecl e h false) (fun i => Op.cnot ((.inl q, i) : FQ Q L)
    (.inr (.inr (e, h), 0, false), i) (by simp)) (fun _ _ => rfl) _ T₂
    fun i _ => ⟨h₂ (hd i), h₂ (a₁ 0 i)⟩).append
    fun T₃ h₃ => ?_
  refine (then_meas _ (fun i : Fin 7 => ((.inr (.inr (e, h), 0, false), i) : FQ Q L)) _ T₃ ?_
    fun i _ => h₃ (h₂ (a₁ 0 i))).append fun T₄ k₄ => ?_
  · exact (List.nodup_finRange 7).map fun i j hij => by simpa using hij
  refine then_fixes _ (fun x hx => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact ⟨_, _, _, rfl⟩
  · refine k₁.trans fun u hu hT => k₄ u (fun ⟨i, hi⟩ => hu ⟨0, false, i, hi.symm⟩) (h₃ (h₂ hT))

/-- **An error correction uses only prepared qubits and keeps the prepared data**, if its data
block is prepared. -/
theorem then_ecS (e : L × Bool) (q : Q) (T : Set (FQ Q L))
    (hq : ∀ i, ((.inl q, i) : FQ Q L) ∈ T) :
    Then T (ecStep e q) (Keeps (dataW Q)ᶜ T) := by
  unfold ecStep
  refine (then_halfS e q false T hq).append fun T₁ k₁ => ?_
  have k₁' := k₁.mono (slotW_subset _)
  refine (then_halfS e q true T₁ fun i => k₁' _ (by simp [dataW]) (hq i)).imp fun T₂ k₂ => ?_
  exact k₁'.trans (k₂.mono (slotW_subset _))

end Gadgets

/-! ### Exchanges coordinate by coordinate -/

section Coords

variable {W Lb : Type} [DecidableEq W]

/-- The wires of the coordinate `i`. -/
def slice (T : Set (W × Fin 7)) (i : Fin 7) : Set W :=
  {w | (w, i) ∈ T}

theorem slice_swap (T : Set (W × Fin 7)) (x y : W) (i j : Fin 7) :
    slice (Equiv.swap (x, i) (y, i) ⁻¹' T) j =
      if j = i then Equiv.swap x y ⁻¹' slice T i else slice T j := by
  ext w
  by_cases h : j = i
  · subst h
    simp only [slice, ite_true, Set.mem_ofPred_eq, Set.mem_preimage, Equiv.swap_apply_def,
      Prod.mk.injEq, and_true]
    split_ifs <;> rfl
  · simp only [slice, h, ite_false, Set.mem_ofPred_eq, Set.mem_preimage, Equiv.swap_apply_def,
      Prod.mk.injEq, and_false]

/-- **Exchanges coordinate by coordinate**: if every exchange of the coordinate `i` takes the
wires of the coordinate from `G i` to `G' i`, the exchanges of the coordinates of `is` do,
whatever the record of each. -/
theorem then_coords (a : Fin 7 → W) (b : (Lb → Bool) → Fin 7 → W)
    (G G' : Fin 7 → Set W → Prop)
    (hstep : ∀ i r U, G i U → G' i (Equiv.swap (a i) (b r i) ⁻¹' U)) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ T : Set (W × Fin 7),
      (∀ i, (i ∈ is → G i (slice T i)) ∧ (i ∉ is → G' i (slice T i))) →
      Then T (is.map fun i => AStep.sel (a i, i) fun r => (b r i, i))
        (fun T' => ∀ i, G' i (slice T' i))
  | [], _, _, h => fun i => (h i).2 (List.not_mem_nil)
  | i :: is, hn, T, h => by
    rw [List.nodup_cons] at hn
    intro r
    refine then_coords a b G G' hstep is hn.2 _ fun j => ⟨fun hj => ?_, fun hj => ?_⟩
    · have hji : j ≠ i := fun e => hn.1 (e ▸ hj)
      rw [slice_swap]
      simp only [hji, ite_false]
      exact (h j).1 (List.mem_cons_of_mem _ hj)
    · rw [slice_swap]
      split_ifs with hji
      · subst hji
        exact hstep j r _ ((h j).1 List.mem_cons_self)
      · exact (h j).2 fun hm => (List.mem_cons.mp hm).elim hji hj

end Coords

/-! ### The simulation -/

section Sim

/-- The coordinate `U` of the simulation follows a run of `P` from prepared qubits whose blocks
are prepared in `U`. -/
def Cov (P : List (AStep Q L)) (U : Set (FB Q L)) : Prop :=
  ∃ S, PrepFirstA S P ∧ ∀ u ∈ S, (Sum.inl u : FB Q L) ∈ U

/-- Every coordinate of the simulation follows a run of `P`. -/
def Sim (P : List (AStep Q L)) (T : Set (FQ Q L)) : Prop :=
  ∀ i, Cov P (slice T i)

omit [DecidableEq L] in
theorem Sim.keeps {P : List (AStep Q L)} {T T' : Set (FQ Q L)} {W : Set (FQ Q L)}
    (h : Sim P T) (hk : Keeps W T T') (hW : W ⊆ (dataW Q)ᶜ) : Sim P T' := fun i => by
  obtain ⟨S, hS, hu⟩ := h i
  exact ⟨S, hS, fun u hm => hk _ (fun hw => hW hw ⟨u, i, rfl⟩) (hu u hm)⟩

theorem swap_inl_inl {A B : Type} [DecidableEq A] [DecidableEq B] (a b u : A) :
    Equiv.swap (Sum.inl a : A ⊕ B) (Sum.inl b) (Sum.inl u) = Sum.inl (Equiv.swap a b u) := by
  simp only [Equiv.swap_apply_def, Sum.inl.injEq]
  split_ifs <;> rfl

theorem swap_inl_inr {A B : Type} [DecidableEq A] [DecidableEq B] (a u : A) (b : B)
    (h : u ≠ a) : Equiv.swap (Sum.inl a : A ⊕ B) (Sum.inr b) (Sum.inl u) = Sum.inl u := by
  rw [Equiv.swap_apply_of_ne_of_ne (by simpa using h) (by simp)]

/-- **A step of the simulation keeps every coordinate on a run.** -/
theorem then_ftStep (x : AStep Q L) (P : List (AStep Q L)) (T : Set (FQ Q L))
    (h : Sim (x :: P) T) : Then T (ftStep x) (Sim P) := by
  match x with
  | .loc l (.prep q) =>
    rw [ftStep, List.append_assoc, List.append_assoc]
    refine (then_ancS (.inl l) T).append fun T₁ ⟨k₁, a₁⟩ => ?_
    refine (then_coords (Lb := FL L) (fun _ => (Sum.inl q : FB Q L))
      (fun r _ => .inr (.inl l, pick r (.inl l), false))
      (fun _ U => (∀ t, (.inr (.inl l, t, false) : FB Q L) ∈ U) ∧
        ∃ S, PrepFirstA (insert q S) P ∧ ∀ u ∈ S, (Sum.inl u : FB Q L) ∈ U)
      (fun _ U => (Sum.inl q : FB Q L) ∈ U ∧ Cov P U) ?_ _ (List.nodup_finRange 7) T₁
      fun i => ⟨fun _ => ⟨fun t => a₁ t i, ?_⟩, fun hi => absurd (List.mem_finRange i) hi⟩).append
      fun T₂ h₂ => ?_
    · rintro i r U ⟨ha, S, hS, hu⟩
      refine ⟨?_, insert q S, hS, fun u hm => ?_⟩
      · change Equiv.swap _ _ _ ∈ U
        rw [Equiv.swap_apply_left]
        exact ha _
      · change Equiv.swap _ _ _ ∈ U
        rcases eq_or_ne u q with rfl | hne
        · rw [Equiv.swap_apply_left]
          exact ha _
        · rw [swap_inl_inr _ _ _ hne]
          exact hu u ((Set.mem_insert_iff.mp hm).resolve_left hne)
    · obtain ⟨S, ⟨-, hS⟩, hu⟩ := h i
      exact ⟨S, hS, fun u hm => k₁ _ (fun hw => slotW_subset _ hw ⟨u, i, rfl⟩) (hu u hm)⟩
    refine (then_keep (gad l) (fun i => Op.wait ((Sum.inl q, i) : FQ Q L)) (fun _ _ => rfl)
      _ T₂ fun i _ => (h₂ i).1).append fun T₃ h₃ => ?_
    refine (then_ecS (l, false) q T₃ fun i => h₃ (h₂ i).1).imp fun T₄ k₄ => ?_
    exact Sim.keeps (fun i => (h₂ i).2) (Keeps.trans (fun u _ hu => h₃ hu) k₄) le_rfl
  | .loc l (.cnot a c hac) =>
    rw [ftStep, List.append_assoc]
    have hr : ∀ i, ((Sum.inl a, i) : FQ Q L) ∈ T ∧ ((Sum.inl c, i) : FQ Q L) ∈ T := fun i => by
      obtain ⟨S, ⟨⟨ha, hc⟩, -⟩, hu⟩ := h i
      exact ⟨hu a ha, hu c hc⟩
    refine (then_keep (gad l) (fun i => Op.cnot ((Sum.inl a, i) : FQ Q L) (Sum.inl c, i)
      (by simpa using hac)) (fun _ _ => rfl) _ T fun i _ => hr i).append fun T₁ h₁ => ?_
    refine (then_ecS (l, false) a T₁ fun i => h₁ (hr i).1).append fun T₂ k₂ => ?_
    refine (then_ecS (l, true) c T₂ fun i => k₂ _ (by simp [dataW]) (h₁ (hr i).2)).imp
      fun T₃ k₃ => ?_
    have hP : Sim P T := fun i => by
      obtain ⟨S, ⟨-, hS⟩, hu⟩ := h i
      exact ⟨S, hS, hu⟩
    exact Sim.keeps hP ((Keeps.trans (fun u _ hu => h₁ hu) k₂).trans k₃) le_rfl
  | .loc l (.meas q) =>
    refine (then_meas (gad l) (fun i => ((Sum.inl q, i) : FQ Q L)) _ T
      ((List.nodup_finRange 7).map fun i j hij => by simpa using hij) fun i _ => ?_).imp
      fun T₁ k₁ i => ?_
    · obtain ⟨S, ⟨hq, -⟩, hu⟩ := h i
      exact hu q hq
    · obtain ⟨S, ⟨-, hS⟩, hu⟩ := h i
      refine ⟨_, hS, fun u ⟨hm, hne⟩ => k₁ _ ?_ (hu u hm)⟩
      rintro ⟨j, hj⟩
      simp only [Prod.mk.injEq, Sum.inl.injEq] at hj
      exact hne hj.1.symm
  | .loc l (.wait q) =>
    have hq : ∀ i, ((Sum.inl q, i) : FQ Q L) ∈ T := fun i => by
      obtain ⟨S, ⟨hq, -⟩, hu⟩ := h i
      exact hu q hq
    refine (then_keep (gad l) (fun i => Op.wait ((Sum.inl q, i) : FQ Q L)) (fun _ _ => rfl)
      _ T fun i _ => hq i).append fun T₁ h₁ => ?_
    refine (then_ecS (l, false) q T₁ fun i => h₁ (hq i)).imp fun T₂ k₂ => ?_
    have hP : Sim P T := fun i => by
      obtain ⟨S, ⟨-, hS⟩, hu⟩ := h i
      exact ⟨S, hS, hu⟩
    exact Sim.keeps hP (Keeps.trans (fun u _ hu => h₁ hu) k₂) le_rfl
  | .sel q c =>
    refine then_coords (Lb := FL L) (fun _ => (Sum.inl q : FB Q L))
      (fun r _ => Sum.inl (c (drec r))) (fun _ U => Cov (.sel q c :: P) U) (fun _ U => Cov P U)
      ?_ _ (List.nodup_finRange 7) T
      fun i => ⟨fun _ => h i, fun hi => absurd (List.mem_finRange i) hi⟩
    rintro i r U ⟨S, hS, hu⟩
    refine ⟨_, hS (drec r), fun u hm => ?_⟩
    change Equiv.swap _ _ _ ∈ U
    rw [swap_inl_inl]
    exact hu _ hm
  | .fix q f g =>
    refine then_fixes _ (fun y hy => ?_) h
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, _, _, rfl⟩

theorem then_ft : ∀ (P : List (AStep Q L)) (T : Set (FQ Q L)), Sim P T →
    Then T (ft P) fun _ => True
  | [], _, _ => trivial
  | x :: P, T, h => by
    rw [ft, List.flatMap_cons, ← ft]
    exact (then_ftStep x P T h).append fun T' h' => then_ft P T' h'

/-- **Every qubit of the simulation is prepared before it is used**, if every qubit of the
circuit is. -/
theorem prepFirstA_ft {P : List (AStep Q L)} (h : PrepFirstA ∅ P) :
    PrepFirstA (∅ : Set (FQ Q L)) (ft P) :=
  (then_true_iff _ _).mp (then_ft P ∅ fun _ => ⟨∅, h, fun _ hu => hu.elim⟩)

end Sim

end AGP
