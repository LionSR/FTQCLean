/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryGadget

/-!
# Circuits that make magic states in front of the slots of a circuit

A circuit with magic slots (`BS5Fac.FCirc`) is put behind a family of circuits, one for every slot,
that make the magic states of the slots (`BS5Fac.FCirc.Makes`). The frame bit of every slot is read
from the record of its circuit, and the slots of the new circuit are the slots of the family. The
construction contains the rounds of `BS5Fac.FCirc.distill` as the case where every circuit is one
round that always accepts; it is used for circuits with repeated attempts.

## Main definitions

* `BS5Fac.FCirc.front F G o`: the circuit `G s` in front of every slot `s` of `F`.
* `BS5Fac.FCirc.fbad`: the slots of the consumer that may be bad.

## Main statements

* `BS5Fac.FCirc.WF.front`: the new circuit is well formed.
* `BS5Fac.FCirc.Tol.front`: the new circuit tolerates the bad new slots for which the slots that may
  be bad are tolerated by `F`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 13.4.
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec)

set_option synthInstance.maxSize 1024

namespace BS5Fac

namespace FCirc

variable {Out : Type}

section Front

variable (F : FCirc Out) (G : F.S → FCirc (Bool × Bool)) (o : ∀ s, (G s).Q)

/-- The qubits with a circuit in front of every slot. -/
abbrev FQ : Type := F.Q ⊕ (s : F.S) × (G s).Q

/-- The labels of the circuits in front of the slots. -/
abbrev FR : Type := (s : F.S) × (G s).L

/-- The slots `|Y⟩` of the circuits in front of the slots. -/
abbrev FY : Type := (s : F.S) × (G s).Y

/-- The slots `|A⟩` of the circuits in front of the slots. -/
abbrev FA : Type := (s : F.S) × (G s).A

variable {F G} in
/-- The qubits of the circuit in front of the slot `s`: its output is the qubit of the slot. -/
def femb (s : F.S) (q : (G s).Q) : F.FQ G := if q = o s then .inl (F.sq s) else .inr ⟨s, q⟩

theorem femb_out (s : F.S) : femb o s (o s) = .inl (F.sq s) := by simp [femb]

theorem femb_ne (s : F.S) {q : (G s).Q} (h : q ≠ o s) : femb o s q = .inr ⟨s, q⟩ := by
  simp [femb, h]

theorem femb_inj {s s' : F.S} {q : (G s).Q} {q' : (G s').Q} (h : femb o s q = femb o s' q') :
    (⟨s, q⟩ : (s : F.S) × (G s).Q) = ⟨s', q'⟩ := by
  by_cases h1 : q = o s <;> by_cases h2 : q' = o s'
  · subst h1 h2
    rw [femb_out, femb_out] at h
    obtain rfl := F.sq_inj (Sum.inl_injective h)
    rfl
  · subst h1
    rw [femb_out, femb_ne _ _ _ _ h2] at h
    exact absurd h Sum.inl_ne_inr
  · subst h2
    rw [femb_out, femb_ne _ _ _ _ h1] at h
    exact absurd h Sum.inr_ne_inl
  · rw [femb_ne _ _ _ _ h1, femb_ne _ _ _ _ h2] at h
    exact Sum.inr_injective h

theorem femb_injective (s : F.S) : Function.Injective (femb (G := G) o s) := fun q q' h => by
  simpa using femb_inj F G o h

/-- The slots of the circuit in front of the slot `s`. -/
def fslot (s : F.S) : (G s).S → F.FY G ⊕ F.FA G := Sum.map (fun y => ⟨s, y⟩) fun a => ⟨s, a⟩

/-- The slot of the consumer behind a new slot. -/
def fpar : F.FY G ⊕ F.FA G → F.S := Sum.elim Sigma.fst Sigma.fst

/-- The qubits of the new slots. -/
def fsq : F.FY G ⊕ F.FA G → F.FQ G
  | .inl ⟨s, y⟩ => femb o s ((G s).sq (.inl y))
  | .inr ⟨s, a⟩ => femb o s ((G s).sq (.inr a))

theorem fsq_fslot (s : F.S) (t : (G s).S) : F.fsq G o (F.fslot G s t) = femb o s ((G s).sq t) := by
  rcases t with t | t <;> rfl

theorem exists_fslot (x : F.FY G ⊕ F.FA G) : ∃ s t, F.fslot G s t = x := by
  rcases x with ⟨s, y⟩ | ⟨s, a⟩
  · exact ⟨s, .inl y, rfl⟩
  · exact ⟨s, .inr a, rfl⟩

theorem fsq_injective : Function.Injective (F.fsq G o) := by
  intro x x' h
  obtain ⟨s, t, rfl⟩ := F.exists_fslot G x
  obtain ⟨s', t', rfl⟩ := F.exists_fslot G x'
  rw [fsq_fslot, fsq_fslot] at h
  obtain ⟨rfl, h2⟩ := Sigma.mk.inj (femb_inj F G o h)
  rw [(G s).sq_inj (eq_of_heq h2)]

/-- The circuit in front of the slot `s`. -/
def fblock (s : F.S) : List (F.FR G × Op (F.FQ G)) :=
  (G s).prog.map fun x => (⟨s, x.1⟩, x.2.map (femb o s) (femb_injective F G o s))

/-- The circuits in front of all slots. -/
noncomputable def rfprog : List (F.FR G × Op (F.FQ G)) := F.blocks.flatMap (F.fblock G o)

/-- The program with the circuits in front of the slots. -/
noncomputable def fprog : List ((F.L ⊕ F.FR G) × Op (F.FQ G)) :=
  (F.rfprog G o).map (fun x => (.inr x.1, x.2)) ++
    F.prog.map fun x => (.inl x.1, x.2.map .inl Sum.inl_injective)

theorem fst_of_mem_fblock {s : F.S} {x : F.FR G × Op (F.FQ G)} (hx : x ∈ F.fblock G o s) :
    x.1.1 = s := by
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  rfl

theorem nodup_rfprog : ((F.rfprog G o).map Prod.fst).Nodup := by
  rw [rfprog, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun s _ => ?_, F.nodup_blocks.imp fun {a b} hab => List.disjoint_left.mpr
    fun {l} ha hb => hab ?_⟩
  · have h : (F.fblock G o s).map Prod.fst = ((G s).prog.map Prod.fst).map fun l => ⟨s, l⟩ := by
      simp [fblock, List.map_map, Function.comp_def]
    rw [h]
    exact (G s).nodup.map fun l l' h => by simpa using h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨x', hx', h⟩ := List.mem_map.mp hb
    rw [← F.fst_of_mem_fblock G o hx, ← F.fst_of_mem_fblock G o hx', h]

theorem complete_rfprog (l : F.FR G) : l ∈ (F.rfprog G o).map Prod.fst := by
  obtain ⟨s, l⟩ := l
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ((G s).complete l)
  exact List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨s, F.mem_blocks s,
    List.mem_map.mpr ⟨x, hx, rfl⟩⟩, rfl⟩

theorem nodup_fprog : ((F.fprog G o).map Prod.fst).Nodup := by
  have h1 : ((F.rfprog G o).map fun x => ((.inr x.1, x.2) : (F.L ⊕ F.FR G) × Op (F.FQ G))).map
      Prod.fst = ((F.rfprog G o).map Prod.fst).map .inr := by
    simp [List.map_map, Function.comp_def]
  have h2 : (F.prog.map fun x => ((.inl x.1, x.2.map .inl Sum.inl_injective) :
      (F.L ⊕ F.FR G) × Op (F.FQ G))).map Prod.fst = (F.prog.map Prod.fst).map .inl := by
    simp [List.map_map, Function.comp_def]
  rw [fprog, List.map_append, h1, h2, List.nodup_append]
  refine ⟨(F.nodup_rfprog G o).map Sum.inr_injective, F.nodup.map Sum.inl_injective, ?_⟩
  simp only [List.mem_map]
  rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
  exact Sum.inr_ne_inl

theorem complete_fprog (l : F.L ⊕ F.FR G) : l ∈ (F.fprog G o).map Prod.fst := by
  rw [fprog, List.map_append, List.mem_append]
  rcases l with l | l
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (F.complete l)
    exact .inr (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (F.complete_rfprog G o l)
    exact .inl (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩)

/-- **The frame bits of the slots of the consumer**, read from the records of the circuits in front
of them. -/
def ffr (f : F.FY G ⊕ F.FA G → Bool) (r : F.FR G → Bool) (s : F.S) : Bool :=
  ((G s).ro (f ∘ F.fslot G s) fun l => r ⟨s, l⟩).1

/-- The bases of the circuits in front of the slots. -/
def rfbas (f : F.FY G ⊕ F.FA G → Bool) (r : F.FR G → Bool) : F.FR G → Bool
  | ⟨s, l⟩ => (G s).bas (f ∘ F.fslot G s) (fun l => r ⟨s, l⟩) l

/-- The bases with the circuits in front of the slots. -/
def fbas (f : F.FY G ⊕ F.FA G → Bool) (r : F.L ⊕ F.FR G → Bool) : F.L ⊕ F.FR G → Bool
  | .inl l => F.bas (F.ffr G f fun l => r (.inr l)) (fun l => r (.inl l)) l
  | .inr l => F.rfbas G f (fun l => r (.inr l)) l

/-- A bound on the ranks of the circuits in front of the slots. -/
def fD : ℕ := (univ.sup fun l : F.FR G => (G l.1).rk l.2) + 1

/-- The time order of the circuits in front of the slots, one after the other. -/
noncomputable def rfrk (l : F.FR G) : ℕ := Fintype.index l.1 * F.fD G + (G l.1).rk l.2

/-- The time order: the circuits in front of the slots, then the consumer. -/
noncomputable def frk : F.L ⊕ F.FR G → ℕ
  | .inl l => F.rk l + Fintype.card F.S * F.fD G
  | .inr l => F.rfrk G l

/-- **Circuits that make magic states in front of the slots** of `F`: the circuit `G s` makes the
state of the slot `s` on the qubit `o s`. The slots of the new circuit are those of the family. -/
noncomputable def front : FCirc Out where
  Q := F.FQ G
  L := F.L ⊕ F.FR G
  Y := F.FY G
  A := F.FA G
  prog := F.fprog G o
  nodup := F.nodup_fprog G o
  complete := F.complete_fprog G o
  sq := F.fsq G o
  sq_inj := F.fsq_injective G o
  bas := F.fbas G
  rk := F.frk G
  ro f r := F.ro (F.ffr G f fun l => r (.inr l)) fun l => r (.inl l)

variable {F G o}

/-! ### Well-formedness -/

theorem rfrk_lt (l : F.FR G) : Fintype.index l.1 * F.fD G ≤ F.rfrk G l ∧
    F.rfrk G l < (Fintype.index l.1 + 1) * F.fD G := by
  have h : (G l.1).rk l.2 < F.fD G :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun l : F.FR G => (G l.1).rk l.2) (mem_univ l))
  rw [rfrk, add_mul, one_mul]
  omega

theorem sorted_rfprog (hG : ∀ s, (G s).WF) :
    (F.rfprog G o).Pairwise fun x y => F.rfrk G x.1 ≤ F.rfrk G y.1 := by
  refine DistillTower.pairwise_flatMap_blocks F.blocks (F.fblock G o) (fun x => F.rfrk G x.1)
    Fintype.index (F.fD G) ?_ (fun s _ => ?_) fun s _ x hx => ?_
  · rw [blocks, List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {i j} h => ?_
    simpa [Fintype.index] using h
  · rw [fblock, List.pairwise_map]
    exact (hG s).sorted.imp fun h => Nat.add_le_add_left h _
  · have h := rfrk_lt x.1
    rwa [F.fst_of_mem_fblock G o hx] at h

theorem rfbas_causal (hG : ∀ s, (G s).WF) (f : F.FY G ⊕ F.FA G → Bool) (r r' : F.FR G → Bool)
    (l : F.FR G) (h : ∀ j, F.rfrk G j < F.rfrk G l → r j = r' j) :
    F.rfbas G f r l = F.rfbas G f r' l := by
  obtain ⟨s, l⟩ := l
  exact (hG s).causal _ _ _ l fun j hj => h ⟨s, j⟩ (Nat.add_lt_add_left hj _)

/-- **Well-formed circuits in front of the slots of a well-formed circuit.** -/
theorem WF.front (hF : F.WF) (hG : ∀ s, (G s).WF) (ho : ∀ s, (G s).Ready (o s)) :
    (F.front G o).WF where
  sorted := by
    change (F.fprog G o).Pairwise fun x y => F.frk G x.1 ≤ F.frk G y.1
    rw [fprog, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨sorted_rfprog hG, hF.sorted.imp fun h => Nat.add_le_add_right h _,
      fun x hx y hy => ?_⟩
    obtain ⟨x₀, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨y₀, -, rfl⟩ := List.mem_map.mp hy
    have h1 := (rfrk_lt x₀.1).2
    have h2 : (Fintype.index x₀.1.1 + 1) * F.fD G ≤ Fintype.card F.S * F.fD G :=
      Nat.mul_le_mul_right _ (Fintype.index_lt_card _)
    simp only [frk]
    omega
  causal f r r' l h := by
    change F.fbas G f r l = F.fbas G f r' l
    replace h : ∀ j : F.L ⊕ F.FR G, F.frk G j < F.frk G l → r j = r' j := h
    rcases l with l | l
    · have h1 : (fun x => r (.inr x)) = fun x => r' (.inr x) := funext fun x => h _ (by
        have h1 := (rfrk_lt x).2
        have h2 : (Fintype.index x.1 + 1) * F.fD G ≤ Fintype.card F.S * F.fD G :=
          Nat.mul_le_mul_right _ (Fintype.index_lt_card _)
        simp only [frk]
        omega)
      simp only [fbas, h1]
      exact hF.causal _ _ _ l fun j hj => h (.inl j) (Nat.add_lt_add_right hj _)
    · exact rfbas_causal hG f _ _ l fun j hj => h (.inr j) hj
  fresh p hp := by
    change BS5Inj.FirstPrep (F.fprog G o) p
    replace hp : p ∉ Set.range (F.fsq G o) := hp
    have hb : ∀ s, BS5Inj.FirstPrep (F.fblock G o s) p := fun s => by
      by_cases h : ∃ q, femb o s q = p
      · obtain ⟨q, rfl⟩ := h
        refine BS5Inj.firstPrep_map (fun l => (⟨s, l⟩ : F.FR G)) _ _ _ _ ((hG s).fresh q ?_)
        rintro ⟨t, rfl⟩
        exact hp ⟨F.fslot G s t, F.fsq_fslot G o s t⟩
      · exact BS5Inj.firstPrep_map_notMem (fun l => (⟨s, l⟩ : F.FR G)) _ _ _ fun q hq => h ⟨q, hq⟩
    have hR : BS5Inj.FirstPrep ((F.rfprog G o).map fun x =>
        ((.inr x.1, x.2) : (F.L ⊕ F.FR G) × Op (F.FQ G))) p :=
      (BS5Inj.firstPrep_relab _ _ _).mpr (BS5Inj.firstPrep_flatMap _ _ fun s _ => hb s)
    refine BS5Inj.firstPrep_append hR ?_
    rcases p with q | q
    · by_cases hq : q ∈ Set.range F.sq
      · obtain ⟨s, rfl⟩ := hq
        have h1 : o s ∉ Set.range (G s).sq := fun ⟨t, ht⟩ => hp ⟨F.fslot G s t, by
          rw [fsq_fslot, ht, femb_out]⟩
        obtain ⟨x, hx, hm⟩ := (ho s).resolve_left h1
        refine .inr ⟨_, List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨s, F.mem_blocks s,
          List.mem_map.mpr ⟨x, hx, rfl⟩⟩, rfl⟩, ?_⟩
        rw [CSSTower.Op.supp_map, ← femb_out F G o s]
        exact List.mem_map_of_mem hm
      · exact .inl (BS5Inj.firstPrep_map (fun l => (.inl l : F.L ⊕ F.FR G)) _ _ _ _
          (hF.fresh q hq))
    · exact .inl (BS5Inj.firstPrep_map_notMem (fun l => (.inl l : F.L ⊕ F.FR G)) _ _ _
        fun _ h => Sum.inl_ne_inr h)

/-! ### The state after the circuits in front of the slots -/

/-- The records on fault-free branches that agree at a location. -/
theorem recd_congr (H : FCirc Out) {m m' : H.L → Bool} {l : H.L} (h : m l = m' l) :
    H.recd m l = H.recd m' l := by
  rw [recd, recd, DistillTower.qrec_zero _ _ H.nodup, DistillTower.qrec_zero _ _ H.nodup, h]

section State

variable (f : F.FY G ⊕ F.FA G → Bool) (w : F.FY G ⊕ F.FA G → F2 → ℂ) (μ : F.FR G → Bool)

variable (G) in
/-- The record of a fault-free branch of the circuits in front of the slots. -/
def frecd (μ : F.FR G → Bool) : F.FR G → Bool := fun l => (G l.1).recd (fun l' => μ ⟨l.1, l'⟩) l.2

/-- **The state of the circuit in front of a slot** once the circuits of `T` have acted. -/
noncomputable def fcur (T : Finset F.S) (s : F.S) : ((G s).Q → F2) → ℂ :=
  if s ∈ T then (G s).branch (f ∘ F.fslot G s) (w ∘ F.fslot G s) fun l => μ ⟨s, l⟩
    else (G s).inVec (w ∘ F.fslot G s)

open Classical in
/-- The qubits that are neither outputs nor qubits of the circuits in front of the slots hold
`|0⟩`. -/
noncomputable def fzInd (o : ∀ s, (G s).Q) (σ : F.FQ G → F2) : ℂ :=
  if (∀ q, q ∉ Set.range F.sq → σ (.inl q) = 0) ∧ ∀ s, σ (.inr ⟨s, o s⟩) = 0 then 1 else 0

variable (o) in
/-- **The state once the circuits of `T` have acted.** -/
noncomputable def fSt (T : Finset F.S) (σ : F.FQ G → F2) : ℂ :=
  (∏ s, fcur f w μ T s (σ ∘ femb o s)) * fzInd o σ

/-- **One circuit in front of a slot acts on its own qubits.** -/
theorem kprod_fblock_mulVec (T : Finset F.S) (s : F.S) (hs : s ∉ T) :
    kprod (F.rfbas G f (frecd G μ)) 0 (F.fblock G o s) μ *ᵥ fSt o f w μ T =
      fSt o f w μ (insert s T) := by
  rw [show kprod (F.rfbas G f (frecd G μ)) 0 (F.fblock G o s) μ =
      DistillTower.liftM (femb o s) (kprod ((G s).bas (f ∘ F.fslot G s)
        ((G s).recd fun l => μ ⟨s, l⟩)) 0 (G s).prog fun l => μ ⟨s, l⟩)
    from kprod_map (fun l => (⟨s, l⟩ : F.FR G)) (femb o s) (femb_injective F G o s) _ _ _]
  refine liftM_mulVec_prod_fam (femb_injective F G o s) _ ((G s).inVec (w ∘ F.fslot G s))
    (fun t σ => fcur f w μ T t (σ ∘ femb o t)) (fun t σ => fcur f w μ (insert s T) t (σ ∘ femb o t))
    (fzInd o) s (fun σ => by simp only [fcur, hs, ↓reduceIte])
    (fun σ => by simp only [fcur, mem_insert_self, ↓reduceIte]; rfl)
    (fun t ht => funext fun σ => by simp only [fcur, mem_insert, ht, false_or])
    (fun t ht u σ => ?_) fun u σ => ?_
  · rw [comp_extend_of_ne fun q q' h => ht (Sigma.mk.inj (femb_inj F G o h)).1]
  · have h1 : ∀ q, q ∉ Set.range F.sq →
        Function.extend (femb o s) u σ (.inl q) = σ (.inl q) := fun q hq =>
      Function.extend_apply' _ _ _ fun ⟨q', h⟩ => hq (by
        by_cases h' : q' = o s
        · rw [h', femb_out] at h
          exact ⟨s, Sum.inl_injective h⟩
        · rw [femb_ne _ _ _ _ h'] at h
          exact absurd h Sum.inr_ne_inl)
    have h2 : ∀ t, Function.extend (femb o s) u σ (.inr ⟨t, o t⟩) = σ (.inr ⟨t, o t⟩) := fun t =>
      Function.extend_apply' _ _ _ fun ⟨q', h⟩ => by
        by_cases h' : q' = o s
        · rw [h', femb_out] at h
          exact Sum.inl_ne_inr h
        · rw [femb_ne _ _ _ _ h'] at h
          obtain ⟨rfl, h3⟩ := Sigma.mk.inj (Sum.inr_injective h)
          exact h' (eq_of_heq h3)
    have e : ((∀ q, q ∉ Set.range F.sq → Function.extend (femb o s) u σ (.inl q) = 0) ∧
        ∀ t, Function.extend (femb o s) u σ (.inr ⟨t, o t⟩) = 0) ↔
        (∀ q, q ∉ Set.range F.sq → σ (.inl q) = 0) ∧ ∀ t, σ (.inr ⟨t, o t⟩) = 0 :=
      and_congr (forall_congr' fun q => imp_congr_right fun hq => by rw [h1 q hq])
        (forall_congr' fun t => by rw [h2 t])
    simp only [fzInd, e]

/-- The circuits in front of a list of slots act one after the other. -/
theorem kprod_flatMap_fblock_mulVec : ∀ (bs : List F.S) (T : Finset F.S), bs.Nodup →
    (∀ s ∈ bs, s ∉ T) →
    kprod (F.rfbas G f (frecd G μ)) 0 (bs.flatMap (F.fblock G o)) μ *ᵥ fSt o f w μ T =
      fSt o f w μ (T ∪ bs.toFinset)
  | [], T, _, _ => by simp [kprod]
  | s :: bs, T, hn, hT => by
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, ARound.kprod_append, ← Matrix.mulVec_mulVec,
      kprod_fblock_mulVec f w μ T s (hT s List.mem_cons_self),
      kprod_flatMap_fblock_mulVec bs (insert s T) hn.2 fun t ht => by
        rw [mem_insert, not_or]
        exact ⟨fun h => hn.1 (h ▸ ht), hT t (List.mem_cons_of_mem _ ht)⟩,
      List.toFinset_cons, Finset.union_insert, Finset.insert_union]

/-- **All the circuits in front of the slots** act on their own qubits. -/
theorem kprod_rfprog_mulVec :
    kprod (F.rfbas G f (frecd G μ)) 0 (F.rfprog G o) μ *ᵥ fSt o f w μ ∅ = fSt o f w μ univ := by
  rw [rfprog, kprod_flatMap_fblock_mulVec f w μ _ _ F.nodup_blocks fun _ _ =>
    Finset.notMem_empty _, Finset.empty_union]
  congr 1
  exact Finset.eq_univ_iff_forall.mpr fun s => List.mem_toFinset.mpr (F.mem_blocks s)

/-- A product over the new slots, one slot of the consumer after the other. -/
theorem prod_fslot (g : F.FY G ⊕ F.FA G → ℂ) : ∏ x, g x = ∏ s, ∏ t, g (F.fslot G s t) := by
  have h1 := Fintype.prod_sum_type g
  rw [Fintype.prod_sigma fun y : F.FY G => g (.inl y),
    Fintype.prod_sigma fun a : F.FA G => g (.inr a), ← Finset.prod_mul_distrib] at h1
  exact h1.trans (Finset.prod_congr rfl fun s _ =>
    (Fintype.prod_sum_type fun t : (G s).Y ⊕ (G s).A => g (F.fslot G s t)).symm)

/-- The new slots that are qubits of the circuit in front of `s`. -/
theorem femb_mem_range (s : F.S) (q : (G s).Q) :
    femb o s q ∈ Set.range (F.fsq G o) ↔ q ∈ Set.range (G s).sq := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨s', t, rfl⟩ := F.exists_fslot G x
    rw [fsq_fslot] at hx
    obtain ⟨rfl, h⟩ := Sigma.mk.inj (femb_inj F G o hx)
    exact ⟨t, eq_of_heq h⟩
  · rintro ⟨t, rfl⟩
    exact ⟨F.fslot G s t, F.fsq_fslot G o s t⟩

/-- The configurations with the qubits that are not new slots in `|0⟩`. -/
theorem forall_notMem_fsq (σ : F.FQ G → F2) : (∀ p, p ∉ Set.range (F.fsq G o) → σ p = 0) ↔
    (∀ s q, q ∉ Set.range (G s).sq → σ (femb o s q) = 0) ∧
      (∀ q, q ∉ Set.range F.sq → σ (.inl q) = 0) ∧ ∀ s, σ (.inr ⟨s, o s⟩) = 0 := by
  refine ⟨fun h => ⟨fun s q hq => h _ fun h' => hq ((femb_mem_range s q).mp h'), fun q hq => h _ ?_,
    fun s => h _ ?_⟩, fun h p hp => ?_⟩
  · rintro ⟨x, hx⟩
    obtain ⟨s, t, rfl⟩ := F.exists_fslot G x
    rw [fsq_fslot] at hx
    by_cases h' : (G s).sq t = o s
    · rw [h', femb_out] at hx
      exact hq ⟨s, Sum.inl_injective hx⟩
    · rw [femb_ne _ _ _ _ h'] at hx
      exact Sum.inr_ne_inl hx
  · rintro ⟨x, hx⟩
    obtain ⟨s', t, rfl⟩ := F.exists_fslot G x
    rw [fsq_fslot] at hx
    by_cases h' : (G s').sq t = o s'
    · rw [h', femb_out] at hx
      exact Sum.inl_ne_inr hx
    · rw [femb_ne _ _ _ _ h'] at hx
      obtain ⟨rfl, h3⟩ := Sigma.mk.inj (Sum.inr_injective hx)
      exact h' (eq_of_heq h3)
  · rcases p with q | ⟨s, q⟩
    · by_cases hq : q ∈ Set.range F.sq
      · obtain ⟨s, rfl⟩ := hq
        rw [← femb_out F G o s] at hp ⊢
        exact h.1 s _ fun h' => hp ((femb_mem_range s _).mpr h')
      · exact h.2.1 q hq
    · by_cases hq : q = o s
      · subst hq
        exact h.2.2 s
      · rw [← femb_ne F G o s hq] at hp ⊢
        exact h.1 s _ fun h' => hp ((femb_mem_range s _).mpr h')

/-- **The input with circuits in front of the slots** is the state before they act. -/
theorem inVec_front : (F.front G o).inVec w = fSt o f w μ ∅ := by
  refine funext fun (σ : F.FQ G → F2) => ?_
  change (∏ x : F.FY G ⊕ F.FA G, w x (σ (F.fsq G o x))) *
    (if ∀ p, p ∉ Set.range (F.fsq G o) → σ p = 0 then 1 else 0) = _
  have hp : (∏ x : F.FY G ⊕ F.FA G, w x (σ (F.fsq G o x))) =
      ∏ s, ∏ t, w (F.fslot G s t) (σ (femb o s ((G s).sq t))) := by
    rw [prod_fslot]
    simp only [fsq_fslot]
  rw [hp]
  simp only [fSt, fcur, Finset.notMem_empty, ↓reduceIte, inVec, Function.comp_apply,
    Finset.prod_mul_distrib, Finset.prod_ite_zero, Finset.prod_const_one, fzInd, mem_univ,
    forall_const, forall_notMem_fsq, ite_and]
  split_ifs <;> simp

end State

/-! ### The outcome distribution -/

/-- The bad slots of the circuit in front of `s`. -/
def frest (s : F.S) (B : Finset (F.FY G ⊕ F.FA G)) : Finset (G s).S :=
  univ.filter fun t => F.fslot G s t ∈ B

open Classical in
/-- **The bad slots of the consumer**: those whose circuit may accept a bad output, or may reject,
on the bad new slots `B`. -/
noncomputable def fbad (bad rej : ∀ s : F.S, Finset (G s).S → Prop)
    (B : Finset (F.FY G ⊕ F.FA G)) : Finset F.S :=
  univ.filter fun s => bad s (frest s B) ∨ rej s (frest s B)

variable {z : F.S → Prop} {bad rej : ∀ s : F.S, Finset (G s).S → Prop}

/-- **The state after the circuits in front of the slots** is a product: a vector on every slot of
the consumer, `|0⟩` on its other qubits, and a vector on the qubits of the circuits. The vectors on
the slots outside `fbad bad rej B` are multiples of their magic states. -/
theorem exists_fSt_univ (hG : ∀ s, (G s).Makes (o s) (F.kind s) (z s) (bad s) (rej s))
    (f : F.FY G ⊕ F.FA G → Bool) (w : F.FY G ⊕ F.FA G → F2 → ℂ) (μ : F.FR G → Bool) :
    ∃ (ν : F.S → F2 → ℂ) (jk : ((s : F.S) × (G s).Q → F2) → ℂ),
      fSt o f w μ univ = (fun σ => F.inVec ν (σ ∘ Sum.inl) * jk (σ ∘ Sum.inr)) ∧
      ∀ B, (∀ x, x ∉ B → w x = magZ ((F.front G o).kind x) (f x)) → ∀ s, s ∉ fbad bad rej B →
        ∃ c : ℂ, ν s = c • magZ (F.kind s) (F.ffr G f (frecd G μ) s) := by
  classical
  choose ν J hJ hν _ hc using fun s => hG s (f ∘ F.fslot G s) (w ∘ F.fslot G s) fun l => μ ⟨s, l⟩
  refine ⟨ν, fun τ => (∏ s, J s fun q => if q = o s then 0 else τ ⟨s, q⟩) *
    if ∀ s, τ ⟨s, o s⟩ = 0 then 1 else 0, funext fun σ => ?_, fun B hB s hs => ?_⟩
  · have h1 : ∀ s, J s (σ ∘ femb o s) =
        J s fun q => if q = o s then 0 else (σ ∘ Sum.inr) ⟨s, q⟩ := fun s => by
      rw [← hJ s _ 0]
      congr 1
      funext q
      by_cases hq : q = o s
      · subst hq
        simp
      · simp [hq, femb_ne F G o s hq]
    have h2 : ∀ s, (σ ∘ femb o s) (o s) = σ (.inl (F.sq s)) := fun s => by
      rw [Function.comp_apply, femb_out]
    simp only [fSt, fcur, mem_univ, ↓reduceIte, hν, h1, h2, Finset.prod_mul_distrib, inVec, fzInd,
      Function.comp_apply, ite_and]
    split_ifs <;> simp
  · simp only [fbad, mem_filter, mem_univ, true_and, not_or] at hs
    have h := hc s (frest s B) fun t ht => by
      have h1 := hB (F.fslot G s t) fun h => ht (mem_filter.mpr ⟨mem_univ _, h⟩)
      rw [Function.comp_apply, h1]
      rcases t with t | t <;> rfl
    cases ha : ((G s).ro (f ∘ F.fslot G s) ((G s).recd fun l => μ ⟨s, l⟩)).2
    · exact ⟨0, by rw [h.2 ha hs.2, zero_smul]⟩
    · exact h.1 ha hs.1

/-- The record of a fault-free branch at the locations of the consumer. -/
theorem recd_front_inl (m : F.L ⊕ F.FR G → Bool) :
    (fun l => (F.front G o).recd m (.inl l)) = F.recd fun l => m (.inl l) :=
  funext fun l => qrec_sub F.nodup F.complete (F.nodup_fprog G o)
    (fun l => (.inl l : F.L ⊕ F.FR G)) (fun op => op.map .inl Sum.inl_injective)
    (HTower.isMeas_map _ _) (fun x hx => List.mem_append_right _
      (List.mem_map.mpr ⟨x, hx, rfl⟩)) m l

/-- The record of a fault-free branch at the locations in front of the slots. -/
theorem recd_front_inr (m : F.L ⊕ F.FR G → Bool) :
    (fun l => (F.front G o).recd m (.inr l)) = frecd G fun l => m (.inr l) :=
  funext fun ⟨s, l⟩ => qrec_sub (G s).nodup (G s).complete (F.nodup_fprog G o)
    (fun l => (.inr ⟨s, l⟩ : F.L ⊕ F.FR G)) (fun op => op.map (femb o s) (femb_injective F G o s))
    (HTower.isMeas_map _ _) (fun x hx => List.mem_append_left _
      (List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨s, F.mem_blocks s,
        List.mem_map.mpr ⟨x, hx, rfl⟩⟩, rfl⟩)) m l

/-- **A branch with circuits in front of the slots**: the branch of the consumer on the vectors
that the circuits leave on its slots. -/
theorem branch_front (f : F.FY G ⊕ F.FA G → Bool) (w : F.FY G ⊕ F.FA G → F2 → ℂ)
    (m : F.L ⊕ F.FR G → Bool) {ν : F.S → F2 → ℂ} {jk : ((s : F.S) × (G s).Q → F2) → ℂ}
    (h : fSt o f w (fun l => m (.inr l)) univ =
      fun σ => F.inVec ν (σ ∘ Sum.inl) * jk (σ ∘ Sum.inr)) :
    (F.front G o).branch f w m = fun σ : F.FQ G → F2 =>
      F.branch (F.ffr G f (frecd G fun l => m (.inr l))) ν (fun l => m (.inl l)) (σ ∘ Sum.inl) *
        jk (σ ∘ Sum.inr) := by
  have e : kprod (F.fbas G f ((F.front G o).recd m)) 0 (F.fprog G o) m =
      DistillTower.liftM Sum.inl (kprod (F.bas (F.ffr G f (frecd G fun l => m (.inr l)))
        (F.recd fun l => m (.inl l))) 0 F.prog fun l => m (.inl l)) *
      kprod (F.rfbas G f (frecd G fun l => m (.inr l))) 0 (F.rfprog G o) fun l => m (.inr l) := by
    rw [fprog, ARound.kprod_append, kprod_mapL,
      kprod_map (fun l => (.inl l : F.L ⊕ F.FR G)) Sum.inl Sum.inl_injective]
    have h1 : F.fbas G f ((F.front G o).recd m) ∘ Sum.inl =
        F.bas (F.ffr G f (frecd G fun l => m (.inr l))) (F.recd fun l => m (.inl l)) := by
      funext l
      simp only [Function.comp_apply, fbas, recd_front_inl, recd_front_inr]
    have h2 : F.fbas G f ((F.front G o).recd m) ∘ Sum.inr =
        F.rfbas G f (frecd G fun l => m (.inr l)) := by
      funext l
      simp only [Function.comp_apply, fbas, recd_front_inr]
    rw [h1, h2]
    rfl
  refine (congrArg₂ (· *ᵥ ·) e (inVec_front f w fun l => m (.inr l))).trans ?_
  rw [← Matrix.mulVec_mulVec, kprod_rfprog_mulVec, h, liftM_inl_mulVec]
  rfl

/-- **Magic states made by circuits in front of the slots.** If the circuit tolerates the sets of
bad slots of `𝔅`, then with circuits that make its magic states in front of its slots it tolerates
every set `B` of bad new slots for which the circuits that may fail on `B` form a set of `𝔅`. -/
theorem Tol.front [DecidableEq Out] {𝔅 : Finset F.S → Prop} {P : Out → ℝ} (h : F.Tol 𝔅 P)
    (hW : ∀ s, (G s).WF) (hG : ∀ s, (G s).Makes (o s) (F.kind s) (z s) (bad s) (rej s)) :
    (F.front G o).Tol (fun B => 𝔅 (fbad bad rej B)) P := by
  intro B hB f w hw x
  change F.FY G ⊕ F.FA G → Bool at f
  change F.FY G ⊕ F.FA G → F2 → ℂ at w
  choose ν jk hst hgood using exists_fSt_univ hG f w
  have hN : ∀ (H : (F.Q → F2) → ℂ) (μ : F.FR G → Bool), ∑ σ : F.FQ G → F2,
      ‖H (σ ∘ Sum.inl) * jk μ (σ ∘ Sum.inr)‖ ^ 2 = (∑ σ, ‖H σ‖ ^ 2) * ∑ τ, ‖jk μ τ‖ ^ 2 :=
    fun H μ => sum_norm_sq_sum_type H (jk μ)
  have h1 : (F.front G o).lawOn f w x = ∑ μ : F.FR G → Bool,
      F.lawOn (F.ffr G f (frecd G μ)) (ν μ) x * ∑ τ, ‖jk μ τ‖ ^ 2 := by
    refine (lawOn_eq (F.front G o) f w x).trans ?_
    change ∑ m : F.L ⊕ F.FR G → Bool, (if F.ro (F.ffr G f fun l => (F.front G o).recd m (.inr l))
      (fun l => (F.front G o).recd m (.inl l)) = x then ∑ σ : F.FQ G → F2,
        ‖(F.front G o).branch f w m σ‖ ^ 2 else 0) = _
    simp only [recd_front_inl, recd_front_inr, branch_front f w _ (hst _), hN]
    rw [sum_sumArrow]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [lawOn_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    simp only [Sum.elim_inl, Sum.elim_inr, ite_mul, zero_mul]
    rfl
  have h2 : ∑ μ : F.FR G → Bool, (∑ σ, ‖F.inVec (ν μ) σ‖ ^ 2) * ∑ τ, ‖jk μ τ‖ ^ 2 =
      ∑ σ : F.FQ G → F2, ‖(F.front G o).inVec w σ‖ ^ 2 := by
    have h3 := sum_norm_kprod_mulVec_of_complete (F.rfrk G) (fun μ => F.rfbas G f (frecd G μ))
      (fun μ μ' l hμ => rfbas_causal hW f _ _ l fun j hj => recd_congr _ (hμ j hj))
      ((F.front G o).inVec w) (F.rfprog G o) (F.nodup_rfprog G o) (F.complete_rfprog G o)
      (sorted_rfprog hW)
    refine (Finset.sum_congr rfl fun μ _ => ?_).trans h3
    have h5 := (congrArg (kprod (F.rfbas G f (frecd G μ)) 0 (F.rfprog G o) μ *ᵥ ·)
      (inVec_front (o := o) f w μ)).trans ((kprod_rfprog_mulVec f w μ).trans (hst μ))
    exact (hN _ μ).symm.trans (Finset.sum_congr rfl fun σ _ =>
      congrArg (fun a : ℂ => ‖a‖ ^ 2) (congrFun h5 σ).symm)
  have h4 : ∀ μ, F.lawOn (F.ffr G f (frecd G μ)) (ν μ) x =
      P x * ∑ σ, ‖F.inVec (ν μ) σ‖ ^ 2 := fun μ =>
    h.lawOn_of_smul hB _ _ (hgood μ B hw) x
  rw [h1]
  simp only [h4, mul_assoc, ← Finset.mul_sum]
  rw [h2]
  rfl

end Front

end FCirc

end BS5Fac
