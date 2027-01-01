/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryGadget

/-!
# Two attempts to make a magic state

Two circuits that make a magic state of the same kind (`BS5Fac.FCirc.Makes`) act one after the
other, each on its own slots. The output of the first is used unless the first rejects and the
second accepts. Both outputs pass through one fixed pair of locations: a `CNOT` between the two
outputs, whose direction depends on the record, and an `X` measurement of the second output. If the
output of the first is used, the `CNOT` goes from it to the other qubit, and the measurement leaves
a known `Z` on it. If the output of the second is used, the first output is in `|0⟩` and the `CNOT`
moves the state there. Hence the two attempts again form a circuit that makes the magic state on a
fixed qubit, and attempts can be added one by one.

## Main definitions

* `BS5Fac.FCirc.orElse G T o q`: the circuit `G`, and the circuit `T` in case `G` rejects.

## Main statements

* `BS5Fac.FCirc.discard_mulVec`, `BS5Fac.FCirc.move_mulVec`: the two uses of the last two locations.
* `BS5Fac.FCirc.Makes.orElse`: two attempts accept a bad output only if the first does, or if the
  first rejects because of a bad input and the second accepts a bad output.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.4 and 15.5; P. Aliferis and J. Preskill, *Fibonacci scheme for
fault-tolerant quantum computation*, arXiv:0809.5063, Section III.
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec)
open BS5Compile (pmY hatW dlt is2)

set_option synthInstance.maxSize 1024

namespace BS5Fac

namespace FCirc

/-! ### Two attempts -/

section Move

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **Discarding a qubit**: a `CNOT` from `a` to `b` and an `X` measurement of `b` leave a `Z`
frame on `a`. -/
theorem discard_mulVec {a b : Q} (hab : a ≠ b) (ν ν' : F2 → ℂ) (K : (Q → F2) → ℂ)
    (hb : ∀ σ x, K (Function.update σ b x) = K σ) (y : F2) :
    Pauli.measProj (Pauli.X b) y *ᵥ (Clifford.cnot a b *ᵥ fun σ => ν (σ a) * ν' (σ b) * K σ) =
      fun σ => (is2 * hatW ν' y * (F2.sign ℂ (y * σ a) * ν (σ a))) * (pmY y (σ b) * K σ) := by
  funext σ
  rw [BS5Compile.measX_mulVec]
  simp only [Clifford.cnot_mulVec_apply hab, hb, Function.update_self,
    Function.update_of_ne hab]
  have h := BS5Compile.hatW_spec ν' y (σ b) (σ a)
  rw [pmY]
  linear_combination (ν (σ a) * K σ) * h

/-- **Moving a qubit** into a qubit in `|0⟩`: a `CNOT` from `b` to `a` and an `X` measurement of
`b` leave the vector of `b` on `a`, with a `Z` frame. -/
theorem move_mulVec {a b : Q} (hab : a ≠ b) (c : ℂ) (ν' : F2 → ℂ) (K : (Q → F2) → ℂ)
    (ha : ∀ σ x, K (Function.update σ a x) = K σ)
    (hb : ∀ σ x, K (Function.update σ b x) = K σ) (y : F2) :
    Pauli.measProj (Pauli.X b) y *ᵥ
        (Clifford.cnot b a *ᵥ fun σ => (c • dlt 0) (σ a) * ν' (σ b) * K σ) =
      fun σ => (is2 * c * (F2.sign ℂ (y * σ a) * ν' (σ a))) * (pmY y (σ b) * K σ) := by
  funext σ
  rw [BS5Compile.measX_mulVec]
  simp only [Clifford.cnot_mulVec_apply hab.symm, ha, hb, Function.update_self,
    Function.update_of_ne hab, Function.update_of_ne hab.symm, Pi.smul_apply, smul_eq_mul, pmY]
  have h2 : is2 * is2 = 1 / 2 := BS5Compile.is2_sq
  rcases F2.eq_zero_or_eq_one (σ a) with h0 | h0 <;>
    rcases F2.eq_zero_or_eq_one (σ b) with h1 | h1 <;>
    simp only [h0, h1, dlt, show (1 : F2) + 1 = 0 from rfl, zero_add, add_zero, ↓reduceIte,
      one_ne_zero, mul_zero, mul_one, zero_mul, F2.sign_zero]
  · linear_combination (-(c * ν' 0 * K σ)) * h2
  · linear_combination (-(c * ν' 0 * K σ * F2.sign ℂ y)) * h2
  · linear_combination (-(c * ν' 1 * K σ * F2.sign ℂ y)) * h2
  · linear_combination (-(c * ν' 1 * K σ * (F2.sign ℂ y * F2.sign ℂ y))) * h2 -
      (1 / 2 * c * ν' 1 * K σ) * (F2.sign_mul_self (R := ℂ) y)

end Move

section OrElse

variable (G T : FCirc (Bool × Bool)) (o : G.Q) (q : T.Q)

/-- The labels of two attempts: those of `G`, those of `T`, a `CNOT` and a measurement. -/
abbrev OL : Type := (G.L ⊕ T.L) ⊕ Bool

/-- The slots of `G` among those of two attempts. -/
def slotG : G.S → (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) := Sum.map .inl .inl

/-- The slots of `T` among those of two attempts. -/
def slotT : T.S → (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) := Sum.map .inr .inr

/-- The qubit of a slot of two attempts. -/
def osq : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → G.Q ⊕ T.Q
  | .inl (.inl y) => .inl (G.sq (.inl y))
  | .inl (.inr y) => .inr (T.sq (.inl y))
  | .inr (.inl a) => .inl (G.sq (.inr a))
  | .inr (.inr a) => .inr (T.sq (.inr a))

theorem osq_injective : Function.Injective (osq G T) := by
  rintro ((_ | _) | (_ | _)) ((_ | _) | (_ | _)) h <;>
    simp_all [osq, G.sq_inj.eq_iff, T.sq_inj.eq_iff]

/-- The program of `G`, in two attempts. -/
def oprogG : List (OL G T × Op (G.Q ⊕ T.Q)) :=
  G.prog.map fun x => (.inl (.inl x.1), x.2.map .inl Sum.inl_injective)

/-- The program of `T`, in two attempts. -/
def oprogT : List (OL G T × Op (G.Q ⊕ T.Q)) :=
  T.prog.map fun x => (.inl (.inr x.1), x.2.map .inr Sum.inr_injective)

/-- The last two locations: a `CNOT` between the two outputs and the measurement of the second. -/
def oprogE : List (OL G T × Op (G.Q ⊕ T.Q)) :=
  [(.inr false, .cnot (.inl o) (.inr q) (by simp)), (.inr true, .meas (.inr q))]

/-- The program of two attempts. -/
def oprog : List (OL G T × Op (G.Q ⊕ T.Q)) := oprogG G T ++ oprogT G T ++ oprogE G T o q

variable {G T} in
/-- **The output of `T` is used**: `G` rejects and `T` accepts. -/
def omove (f : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool) (r : OL G T → Bool) : Bool :=
  !(G.ro (f ∘ slotG G T) fun l => r (.inl (.inl l))).2 &&
    (T.ro (f ∘ slotT G T) fun l => r (.inl (.inr l))).2

/-- The bases of two attempts: the `CNOT` is from `G` to `T`, or back when the output of `T` is
used. -/
def obas (f : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool) (r : OL G T → Bool) : OL G T → Bool
  | .inl (.inl l) => G.bas (f ∘ slotG G T) (fun l => r (.inl (.inl l))) l
  | .inl (.inr l) => T.bas (f ∘ slotT G T) (fun l => r (.inl (.inr l))) l
  | .inr false => omove f r
  | .inr true => true

/-- The readout of two attempts: the frame bit of the output that is used, corrected by the last
measurement, and the acceptance of one of the two. -/
def oro (f : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool) (r : OL G T → Bool) : Bool × Bool :=
  (xor (r (.inr true)) (if omove f r then (T.ro (f ∘ slotT G T) fun l => r (.inl (.inr l))).1
    else (G.ro (f ∘ slotG G T) fun l => r (.inl (.inl l))).1),
    (G.ro (f ∘ slotG G T) fun l => r (.inl (.inl l))).2 ||
      (T.ro (f ∘ slotT G T) fun l => r (.inl (.inr l))).2)

/-- The time order of two attempts. -/
def ork : OL G T → ℕ
  | .inl (.inl l) => G.rk l
  | .inl (.inr l) => T.rk l + (univ.sup G.rk + 1)
  | .inr _ => univ.sup T.rk + (univ.sup G.rk + 1) + 1

theorem nodup_oprog : ((oprog G T o q).map Prod.fst).Nodup := by
  have hG : ((oprogG G T).map Prod.fst) = (G.prog.map Prod.fst).map fun l => .inl (.inl l) := by
    simp [oprogG, List.map_map, Function.comp_def]
  have hT : ((oprogT G T).map Prod.fst) = (T.prog.map Prod.fst).map fun l => .inl (.inr l) := by
    simp [oprogT, List.map_map, Function.comp_def]
  rw [oprog, List.map_append, List.map_append, hG, hT, List.nodup_append, List.nodup_append]
  refine ⟨⟨G.nodup.map fun a b h => by simpa using h, T.nodup.map fun a b h => by simpa using h,
    ?_⟩, by simp [oprogE], ?_⟩
  · simp only [List.mem_map]
    rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩
    simp
  · simp only [List.mem_append, List.mem_map, oprogE, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rintro _ (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩) _ (rfl | rfl) <;> simp

theorem complete_oprog (l : OL G T) : l ∈ (oprog G T o q).map Prod.fst := by
  rw [oprog, List.map_append, List.map_append, List.mem_append, List.mem_append]
  rcases l with (l | l) | b
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (G.complete l)
    exact .inl (.inl (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩))
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (T.complete l)
    exact .inl (.inr (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩))
  · exact .inr (by cases b <;> simp [oprogE])

/-- **Two attempts**: `G` and then `T`, with the output of `G` unless `G` rejects and `T`
accepts. -/
def orElse : FCirc (Bool × Bool) where
  Q := G.Q ⊕ T.Q
  L := OL G T
  Y := G.Y ⊕ T.Y
  A := G.A ⊕ T.A
  prog := oprog G T o q
  nodup := nodup_oprog G T o q
  complete := complete_oprog G T o q
  sq := osq G T
  sq_inj := osq_injective G T
  bas := obas G T
  rk := ork G T
  ro := oro G T

theorem ready_orElse : (orElse G T o q).Ready (.inl o) :=
  .inr ⟨(.inr false, .cnot (.inl o) (.inr q) Sum.inl_ne_inr),
    List.mem_append_right _ List.mem_cons_self, List.mem_cons_self⟩


variable {G T o q}

theorem WF.orElse (hG : G.WF) (hT : T.WF) (ho : G.Ready o) (hq : T.Ready q) :
    (orElse G T o q).WF where
  sorted := by
    change (oprog G T o q).Pairwise fun x y => ork G T x.1 ≤ ork G T y.1
    rw [oprog, List.pairwise_append, List.pairwise_append, oprogG, oprogT, List.pairwise_map,
      List.pairwise_map]
    refine ⟨⟨hG.sorted, hT.sorted.imp fun h => Nat.add_le_add_right h _, ?_⟩,
      by simp [oprogE, ork], ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩
      have := Finset.le_sup (f := G.rk) (mem_univ x.1)
      simp only [ork]
      omega
    · simp only [List.mem_append, List.mem_map, oprogE, List.mem_cons, List.not_mem_nil, or_false]
      rintro _ (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) _ (rfl | rfl) <;>
        [have := Finset.le_sup (f := G.rk) (mem_univ x.1);
         have := Finset.le_sup (f := G.rk) (mem_univ x.1);
         have := Finset.le_sup (f := T.rk) (mem_univ x.1);
         have := Finset.le_sup (f := T.rk) (mem_univ x.1)] <;>
        simp only [ork] <;> omega
  causal f r r' l h := by
    change obas G T f r l = obas G T f r' l
    replace h : ∀ j : OL G T, ork G T j < ork G T l → r j = r' j := h
    rcases l with (l | l) | b
    · exact hG.causal _ _ _ l fun j hj => h (.inl (.inl j)) hj
    · exact hT.causal _ _ _ l fun j hj => h (.inl (.inr j)) (Nat.add_lt_add_right hj _)
    · cases b
      · have h1 : ∀ l, r (.inl (.inl l)) = r' (.inl (.inl l)) := fun l => h _ (by
          have := Finset.le_sup (f := G.rk) (mem_univ l)
          simp only [ork]
          omega)
        have h2 : ∀ l, r (.inl (.inr l)) = r' (.inl (.inr l)) := fun l => h _ (by
          have := Finset.le_sup (f := T.rk) (mem_univ l)
          simp only [ork]
          omega)
        simp only [obas, omove, h1, h2]
      · rfl
  fresh p hp := by
    change BS5Inj.FirstPrep (oprogG G T ++ oprogT G T ++ oprogE G T o q) p
    replace hp : p ∉ Set.range (osq G T) := hp
    rcases p with p | p
    · have hp' : p ∉ Set.range G.sq := fun ⟨s, hs⟩ => hp (by
        rcases s with y | a
        · exact ⟨.inl (.inl y), by rw [osq, hs]⟩
        · exact ⟨.inr (.inl a), by rw [osq, hs]⟩)
      have h1 : BS5Inj.FirstPrep (oprogG G T) (.inl p) :=
        BS5Inj.firstPrep_map (fun l => (.inl (.inl l) : OL G T)) _ _ _ _ (hG.fresh p hp')
      have h2 : BS5Inj.FirstPrep (oprogT G T) (.inl p) :=
        BS5Inj.firstPrep_map_notMem (fun l => (.inl (.inr l) : OL G T)) _ _ _
          fun _ h => Sum.inr_ne_inl h
      refine BS5Inj.firstPrep_append (BS5Inj.firstPrep_append h1 (.inl h2)) ?_
      by_cases h : p = o
      · subst h
        obtain ⟨x, hx, hm⟩ := ho.resolve_left hp'
        refine .inr ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
        rw [CSSTower.Op.supp_map]
        exact List.mem_map_of_mem hm
      · refine .inl (BS5Inj.firstPrep_of_notMem ?_)
        simp [oprogE, Op.supp, h]
    · have hp' : p ∉ Set.range T.sq := fun ⟨s, hs⟩ => hp (by
        rcases s with y | a
        · exact ⟨.inl (.inr y), by rw [osq, hs]⟩
        · exact ⟨.inr (.inr a), by rw [osq, hs]⟩)
      have h1 : BS5Inj.FirstPrep (oprogG G T) (.inr p) :=
        BS5Inj.firstPrep_map_notMem (fun l => (.inl (.inl l) : OL G T)) _ _ _
          fun _ h => Sum.inl_ne_inr h
      have h2 : BS5Inj.FirstPrep (oprogT G T) (.inr p) :=
        BS5Inj.firstPrep_map (fun l => (.inl (.inr l) : OL G T)) _ _ _ _ (hT.fresh p hp')
      refine BS5Inj.firstPrep_append (BS5Inj.firstPrep_append h1 (.inl h2)) ?_
      by_cases h : p = q
      · subst h
        obtain ⟨x, hx, hm⟩ := hq.resolve_left hp'
        refine .inr ⟨_, List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
        rw [CSSTower.Op.supp_map]
        exact List.mem_map_of_mem hm
      · refine .inl (BS5Inj.firstPrep_of_notMem ?_)
        simp [oprogE, Op.supp, h]

/-- The record of two attempts on the locations of `G`. -/
theorem recd_orElse_G (m : OL G T → Bool) :
    (fun l => (orElse G T o q).recd m (.inl (.inl l))) = G.recd fun l => m (.inl (.inl l)) :=
  funext fun l => qrec_sub G.nodup G.complete (nodup_oprog G T o q)
    (fun l => (.inl (.inl l) : OL G T)) (fun op => op.map .inl Sum.inl_injective)
    (HTower.isMeas_map _ _) (fun x hx => List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨x, hx, rfl⟩))) m l

/-- The record of two attempts on the locations of `T`. -/
theorem recd_orElse_T (m : OL G T → Bool) :
    (fun l => (orElse G T o q).recd m (.inl (.inr l))) = T.recd fun l => m (.inl (.inr l)) :=
  funext fun l => qrec_sub T.nodup T.complete (nodup_oprog G T o q)
    (fun l => (.inl (.inr l) : OL G T)) (fun op => op.map .inr Sum.inr_injective)
    (HTower.isMeas_map _ _) (fun x hx => List.mem_append_left _ (List.mem_append_right _
      (List.mem_map.mpr ⟨x, hx, rfl⟩))) m l

/-- The record of two attempts on the last measurement. -/
theorem recd_orElse_E (m : OL G T → Bool) :
    (orElse G T o q).recd m (.inr true) = m (.inr true) :=
  ARound.qrec_zero_of_mem (P := oprog G T o q) _ (q := .inr q)
    (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) m

/-- The input of two attempts is the product of their inputs. -/
theorem inVec_orElse (w : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → F2 → ℂ) :
    (orElse G T o q).inVec w = fun σ : G.Q ⊕ T.Q → F2 =>
      G.inVec (w ∘ slotG G T) (σ ∘ Sum.inl) * T.inVec (w ∘ slotT G T) (σ ∘ Sum.inr) := by
  refine funext fun (σ : G.Q ⊕ T.Q → F2) => ?_
  have h : (∀ p, p ∉ Set.range (osq G T) → σ p = 0) ↔
      (∀ p, p ∉ Set.range G.sq → σ (.inl p) = 0) ∧ ∀ p, p ∉ Set.range T.sq → σ (.inr p) = 0 := by
    have hl : ∀ p, (.inl p : G.Q ⊕ T.Q) ∈ Set.range (osq G T) ↔ p ∈ Set.range G.sq := fun p => by
      constructor
      · rintro ⟨(_ | _) | (_ | _), h⟩ <;> simp only [osq, Sum.inl.injEq, reduceCtorEq] at h <;>
          exact ⟨_, h⟩
      · rintro ⟨y | a, rfl⟩
        · exact ⟨.inl (.inl y), rfl⟩
        · exact ⟨.inr (.inl a), rfl⟩
    have hr : ∀ p, (.inr p : G.Q ⊕ T.Q) ∈ Set.range (osq G T) ↔ p ∈ Set.range T.sq := fun p => by
      constructor
      · rintro ⟨(_ | _) | (_ | _), h⟩ <;> simp only [osq, Sum.inr.injEq, reduceCtorEq] at h <;>
          exact ⟨_, h⟩
      · rintro ⟨y | a, rfl⟩
        · exact ⟨.inl (.inr y), rfl⟩
        · exact ⟨.inr (.inr a), rfl⟩
    rw [Sum.forall]
    simp only [hl, hr]
  change (∏ s : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A), w s (σ (osq G T s))) *
    (if ∀ p, p ∉ Set.range (osq G T) → σ p = 0 then 1 else 0) = _
  simp only [inVec, h, Fintype.prod_sum_type, osq, slotG, slotT, Function.comp_apply, Sum.map_inl,
    Sum.map_inr, ite_and]
  split_ifs <;> simp
  ring

/-- **The bases of two attempts on their programs.** -/
theorem kprod_oprog (β : OL G T → Bool) (m : OL G T → Bool) :
    kprod β 0 (oprog G T o q) m = kprod β 0 (oprogE G T o q) m *
      (DistillTower.liftM Sum.inr
          (kprod (fun l => β (.inl (.inr l))) 0 T.prog fun l => m (.inl (.inr l))) *
        DistillTower.liftM Sum.inl
          (kprod (fun l => β (.inl (.inl l))) 0 G.prog fun l => m (.inl (.inl l)))) := by
  rw [oprog, ARound.kprod_append, ARound.kprod_append, oprogG, oprogT,
    kprod_map (fun l => (.inl (.inl l) : OL G T)) Sum.inl Sum.inl_injective,
    kprod_map (fun l => (.inl (.inr l) : OL G T)) Sum.inr Sum.inr_injective]
  rfl

/-- **The state of two attempts before the last two locations.** -/
theorem branch_orElse (f : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool)
    (w : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → F2 → ℂ) (m : OL G T → Bool) :
    (orElse G T o q).branch f w m =
      kprod (obas G T f ((orElse G T o q).recd m)) 0 (oprogE G T o q) m *ᵥ
        fun σ : G.Q ⊕ T.Q → F2 =>
          G.branch (f ∘ slotG G T) (w ∘ slotG G T) (fun l => m (.inl (.inl l))) (σ ∘ Sum.inl) *
            T.branch (f ∘ slotT G T) (w ∘ slotT G T) (fun l => m (.inl (.inr l)))
              (σ ∘ Sum.inr) := by
  have hG : (fun l => obas G T f ((orElse G T o q).recd m) (.inl (.inl l))) =
      G.bas (f ∘ slotG G T) (G.recd fun l => m (.inl (.inl l))) := by
    simp only [obas, recd_orElse_G]
  have hT : (fun l => obas G T f ((orElse G T o q).recd m) (.inl (.inr l))) =
      T.bas (f ∘ slotT G T) (T.recd fun l => m (.inl (.inr l))) := by
    simp only [obas, recd_orElse_T]
  refine (congrArg₂ (· *ᵥ ·) (kprod_oprog (obas G T f ((orElse G T o q).recd m)) m)
    (inVec_orElse w)).trans ?_
  rw [hG, hT, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, liftM_inl_mulVec, liftM_inr_mulVec]
  rfl

/-- The Kraus operators of the last two locations. -/
theorem kprod_oprogE (β : OL G T → Bool) (hβ : β (.inr true) = true) (m : OL G T → Bool)
    (v : (G.Q ⊕ T.Q → F2) → ℂ) :
    kprod β 0 (oprogE G T o q) m *ᵥ v = if m (.inr false) then 0 else
      Pauli.measProj (Pauli.X (.inr q)) (F2.ofBool (m (.inr true))) *ᵥ
        ((if β (.inr false) then Clifford.cnot (.inr q) (.inl o)
          else Clifford.cnot (.inl o) (.inr q)) *ᵥ v) := by
  rw [oprogE, YRound.kprod_cons, YRound.kprod_cons]
  simp only [kprod, List.foldl_nil, Matrix.one_mul, Pi.zero_apply, YRound.kraus_zero, hβ,
    CSSTower.baseKraus, ↓reduceIte, ← Matrix.mulVec_mulVec]
  cases m (.inr false) <;> simp

/-- A `Z` frame on a magic state. -/
theorem magZ_frame (k y g : Bool) :
    (fun s => F2.sign ℂ (F2.ofBool y * s) * magZ k g s) = magZ k (xor y g) := by
  funext s
  simp only [magZ, F2.ofBool_xor, add_mul, F2.sign_add]
  ring

/-- **The output of two attempts**, from the outputs `ν` of `G` and `ν'` of `T`, the outcome `c`
of the `CNOT`, the bit `b` that the output of `T` is used, and the outcome `y` of the last
measurement. -/
noncomputable def onu (c b : Bool) (y : F2) (ν ν' : F2 → ℂ) : F2 → ℂ :=
  if c then 0 else if b then fun s => is2 * ν 0 * (F2.sign ℂ (y * s) * ν' s)
    else fun s => is2 * hatW ν' y * (F2.sign ℂ (y * s) * ν s)

/-- **The last two locations of two attempts** on the outputs `ν` at `a` and `ν'` at `b`. -/
theorem onu_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] {a b : Q} (hab : a ≠ b) (c d : Bool)
    (y : F2) {ν ν' : F2 → ℂ} {K : (Q → F2) → ℂ}
    (ha : ∀ σ x, K (Function.update σ a x) = K σ)
    (hb : ∀ σ x, K (Function.update σ b x) = K σ) (hz : d = true → ∃ c : ℂ, ν = c • dlt 0) :
    (if c then 0 else Pauli.measProj (Pauli.X b) y *ᵥ
      ((if d then Clifford.cnot b a else Clifford.cnot a b) *ᵥ
        fun σ => ν (σ a) * ν' (σ b) * K σ)) =
      fun σ => onu c d y ν ν' (σ a) * (pmY y (σ b) * K σ) := by
  cases c
  swap
  · funext σ
    simp [onu]
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte, onu]
    exact discard_mulVec hab ν ν' K hb y
  · obtain ⟨c, rfl⟩ := hz rfl
    have hc : (c • dlt 0 : F2 → ℂ) 0 = c := by simp [dlt]
    simp only [Bool.false_eq_true, ↓reduceIte, onu, hc]
    exact move_mulVec hab c ν' K ha hb y

/-- A multiple of a magic state, with a `Z` frame. -/
theorem frame_smul {k g : Bool} (y : Bool) (C c : ℂ) {ν : F2 → ℂ} (hν : ν = c • magZ k g) :
    (fun s => C * (F2.sign ℂ (F2.ofBool y * s) * ν s)) = (C * c) • magZ k (xor y g) := by
  rw [← magZ_frame, hν]
  funext s
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The output of two rejected attempts is a multiple of `|0⟩`. -/
theorem onu_ket {c aG aT : Bool} {y : F2} {ν ν' : F2 → ℂ} (h : (aG || aT) = false)
    (hz : aG = false → ∃ c : ℂ, ν = c • dlt 0) : ∃ C : ℂ, onu c (!aG && aT) y ν ν' = C • dlt 0 := by
  obtain ⟨rfl, rfl⟩ : aG = false ∧ aT = false := by cases aG <;> cases aT <;> simp_all
  obtain ⟨C, rfl⟩ := hz rfl
  cases c
  · refine ⟨is2 * hatW ν' y * C, funext fun s => ?_⟩
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> simp [onu, dlt]
  · exact ⟨0, by simp [onu]⟩

/-- **When the output of two attempts is good.** -/
theorem onu_good {k c gG aG gT aT y : Bool} {ν ν' : F2 → ℂ} {bG rG bT rT : Prop}
    (h1 : aG = true → ¬ bG → ∃ c : ℂ, ν = c • magZ k gG) (h2 : aG = false → ¬ rG → ν = 0)
    (h3 : aT = true → ¬ bT → ∃ c : ℂ, ν' = c • magZ k gT) (h4 : aT = false → ¬ rT → ν' = 0) :
    ((aG || aT) = true → ¬ (bG ∨ rG ∧ bT) → ∃ C : ℂ, onu c (!aG && aT) (F2.ofBool y) ν ν' =
      C • magZ k (xor y (if (!aG && aT) = true then gT else gG))) ∧
    ((aG || aT) = false → ¬ (rG ∧ rT) → onu c (!aG && aT) (F2.ofBool y) ν ν' = 0) := by
  cases c
  swap
  · exact ⟨fun _ _ => ⟨0, by simp [onu]⟩, fun _ _ => by simp [onu]⟩
  cases aG
  · cases aT
    · refine ⟨fun h => by simp at h, fun _ h => ?_⟩
      rw [not_and_or] at h
      rcases h with h | h
      · rw [h2 rfl h]
        funext s
        simp [onu]
      · rw [h4 rfl h]
        funext s
        simp [onu, hatW]
    · refine ⟨fun _ h => ?_, fun h => by simp at h⟩
      rw [not_or, not_and] at h
      by_cases hr : rG
      · obtain ⟨c', hc'⟩ := h3 rfl (h.2 hr)
        exact ⟨_, frame_smul y (is2 * ν 0) c' hc'⟩
      · rw [h2 rfl hr]
        exact ⟨0, by funext s; simp [onu]⟩
  · refine ⟨fun _ h => ?_, fun h => by simp at h⟩
    rw [not_or] at h
    obtain ⟨c', hc'⟩ := h1 rfl h.1
    exact ⟨_, frame_smul y (is2 * hatW ν' (F2.ofBool y)) c' hc'⟩

/-- The bad slots of `G` among those of two attempts. -/
def restG (B : Finset ((G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A))) : Finset G.S :=
  univ.filter fun s => slotG G T s ∈ B

/-- The bad slots of `T` among those of two attempts. -/
def restT (B : Finset ((G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A))) : Finset T.S :=
  univ.filter fun s => slotT G T s ∈ B

/-- The slots of `G` hold their magic states when those of two attempts do. -/
theorem good_restG {f : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool}
    {w : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → F2 → ℂ} {B : Finset ((G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A))}
    (h : ∀ s, s ∉ B → w s = magZ ((orElse G T o q).kind s) (f s)) (s : G.S) (hs : s ∉ restG B) :
    (w ∘ slotG G T) s = magZ (G.kind s) ((f ∘ slotG G T) s) := by
  have h1 := h (slotG G T s) fun h => hs (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [Function.comp_apply, h1]
  rcases s with s | s <;> rfl

/-- The slots of `T` hold their magic states when those of two attempts do. -/
theorem good_restT {f : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool}
    {w : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → F2 → ℂ} {B : Finset ((G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A))}
    (h : ∀ s, s ∉ B → w s = magZ ((orElse G T o q).kind s) (f s)) (s : T.S) (hs : s ∉ restT B) :
    (w ∘ slotT G T) s = magZ (T.kind s) ((f ∘ slotT G T) s) := by
  have h1 := h (slotT G T s) fun h => hs (mem_filter.mpr ⟨mem_univ _, h⟩)
  rw [Function.comp_apply, h1]
  rcases s with s | s <;> rfl

/-- **The state of two attempts** on a branch, from the states of `G` and `T`. -/
theorem branch_orElse_eq (f : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool)
    (w : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → F2 → ℂ) (m : OL G T → Bool) {ν ν' : F2 → ℂ}
    {JG : (G.Q → F2) → ℂ} {JT : (T.Q → F2) → ℂ}
    (hJG : ∀ σ a, JG (Function.update σ o a) = JG σ)
    (hJT : ∀ σ a, JT (Function.update σ q a) = JT σ)
    (eG : G.branch (f ∘ slotG G T) (w ∘ slotG G T) (fun l => m (.inl (.inl l))) =
      fun σ => ν (σ o) * JG σ)
    (eT : T.branch (f ∘ slotT G T) (w ∘ slotT G T) (fun l => m (.inl (.inr l))) =
      fun σ => ν' (σ q) * JT σ)
    (hz : omove f ((orElse G T o q).recd m) = true → ∃ c : ℂ, ν = c • dlt 0) :
    (orElse G T o q).branch f w m = fun σ : G.Q ⊕ T.Q → F2 =>
      onu (m (.inr false)) (omove f ((orElse G T o q).recd m)) (F2.ofBool (m (.inr true))) ν ν'
        (σ (.inl o)) * (pmY (F2.ofBool (m (.inr true))) (σ (.inr q)) *
          (JG (σ ∘ Sum.inl) * JT (σ ∘ Sum.inr))) := by
  have hab : (.inl o : G.Q ⊕ T.Q) ≠ .inr q := Sum.inl_ne_inr
  have hKa : ∀ (σ : G.Q ⊕ T.Q → F2) x,
      JG (Function.update σ (.inl o) x ∘ Sum.inl) * JT (Function.update σ (.inl o) x ∘ Sum.inr) =
        JG (σ ∘ Sum.inl) * JT (σ ∘ Sum.inr) := fun σ x => by
    rw [Function.update_comp_eq_of_injective _ Sum.inl_injective, hJG,
      Function.update_comp_eq_of_forall_ne _ _ fun _ => Sum.inr_ne_inl]
  have hKb : ∀ (σ : G.Q ⊕ T.Q → F2) x,
      JG (Function.update σ (.inr q) x ∘ Sum.inl) * JT (Function.update σ (.inr q) x ∘ Sum.inr) =
        JG (σ ∘ Sum.inl) * JT (σ ∘ Sum.inr) := fun σ x => by
    rw [Function.update_comp_eq_of_injective _ Sum.inr_injective, hJT,
      Function.update_comp_eq_of_forall_ne _ _ fun _ => Sum.inl_ne_inr]
  have hst : (fun σ : G.Q ⊕ T.Q → F2 => ν ((σ ∘ Sum.inl) o) * JG (σ ∘ Sum.inl) *
      (ν' ((σ ∘ Sum.inr) q) * JT (σ ∘ Sum.inr))) =
      fun σ => ν (σ (.inl o)) * ν' (σ (.inr q)) * (JG (σ ∘ Sum.inl) * JT (σ ∘ Sum.inr)) :=
    funext fun σ => by simp only [Function.comp_apply]; ring
  rw [branch_orElse, eG, eT, kprod_oprogE _ rfl, hst]
  exact onu_mulVec hab _ _ _ hKa hKb hz

/-- The readout of two attempts on a branch. -/
theorem ro_orElse (f : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool) (m : OL G T → Bool) :
    (orElse G T o q).ro f ((orElse G T o q).recd m) =
      (xor (m (.inr true)) (if omove f ((orElse G T o q).recd m) then
          (T.ro (f ∘ slotT G T) (T.recd fun l => m (.inl (.inr l)))).1
        else (G.ro (f ∘ slotG G T) (G.recd fun l => m (.inl (.inl l)))).1),
        (G.ro (f ∘ slotG G T) (G.recd fun l => m (.inl (.inl l)))).2 ||
          (T.ro (f ∘ slotT G T) (T.recd fun l => m (.inl (.inr l)))).2) := by
  change oro G T f ((orElse G T o q).recd m) = _
  simp only [oro, recd_orElse_G, recd_orElse_T, recd_orElse_E]

/-- The output of `T` is used on a branch. -/
theorem omove_recd (f : (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool) (m : OL G T → Bool) :
    omove f ((orElse G T o q).recd m) =
      (!(G.ro (f ∘ slotG G T) (G.recd fun l => m (.inl (.inl l)))).2 &&
        (T.ro (f ∘ slotT G T) (T.recd fun l => m (.inl (.inr l)))).2) := by
  simp only [omove, recd_orElse_G, recd_orElse_T]

/-- **Two attempts make the magic state**, unless the first accepts a bad output, or the first
rejects because of a bad input and the second accepts a bad output. They reject only if both
have a bad input. -/
theorem Makes.orElse {k : Bool} {z : Prop} {badG rejG : Finset G.S → Prop}
    {badT rejT : Finset T.S → Prop} (hG : G.Makes o k True badG rejG)
    (hT : T.Makes q k z badT rejT) :
    (G.orElse T o q).Makes (.inl o) k True
      (fun B => badG (restG B) ∨ rejG (restG B) ∧ badT (restT B))
      fun B => rejG (restG B) ∧ rejT (restT B) := by
  intro f w m
  change (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → Bool at f
  change (G.Y ⊕ T.Y) ⊕ (G.A ⊕ T.A) → F2 → ℂ at w
  change OL G T → Bool at m
  obtain ⟨ν, JG, hJG, eG, zG, cG⟩ := hG (f ∘ slotG G T) (w ∘ slotG G T) fun l => m (.inl (.inl l))
  obtain ⟨ν', JT, hJT, eT, -, cT⟩ := hT (f ∘ slotT G T) (w ∘ slotT G T) fun l => m (.inl (.inr l))
  have hbr := branch_orElse_eq (o := o) (q := q) f w m hJG hJT eG eT fun h => zG trivial (by
    rw [omove_recd] at h
    simpa using (Bool.and_eq_true_iff.mp h).1)
  refine ⟨_, fun σ : G.Q ⊕ T.Q → F2 => pmY (F2.ofBool (m (.inr true))) (σ (.inr q)) *
    (JG (σ ∘ Sum.inl) * JT (σ ∘ Sum.inr)), fun σ x => ?_, hbr, ?_⟩
  · change G.Q ⊕ T.Q → F2 at σ
    change pmY _ (Function.update σ (.inl o) x (.inr q)) *
      (JG (Function.update σ (.inl o) x ∘ Sum.inl) *
        JT (Function.update σ (.inl o) x ∘ Sum.inr)) = _
    rw [Function.update_comp_eq_of_injective _ Sum.inl_injective, hJG,
      Function.update_comp_eq_of_forall_ne _ _ fun _ => Sum.inr_ne_inl,
      Function.update_of_ne Sum.inr_ne_inl]
  rw [ro_orElse, omove_recd]
  refine ⟨fun _ h => onu_ket h (zG trivial), fun B hB => onu_good ?_ ?_ ?_ ?_⟩
  · exact (cG _ (good_restG (o := o) (q := q) hB)).1
  · exact (cG _ (good_restG (o := o) (q := q) hB)).2
  · exact (cT _ (good_restT (o := o) (q := q) hB)).1
  · exact (cT _ (good_restT (o := o) (q := q) hB)).2

end OrElse

end FCirc

end BS5Fac
