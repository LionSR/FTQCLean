/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Substitution

/-!
# Occurrences and comparison of substituted circuits

Time, space and occurrences after iterated substitution, and the comparison map at a cut.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

/-!
## Physical comparison at a cut and the actual measurement rule

A single block decoder has a support condition on its matrix entries.
It lets us remove every analytical comparison from the observable
distribution by measuring the physical letters and applying a classical
function. There is no assumption that the measured state is diagonal.
-/

section

variable {S : Ports}

/-- Local input and output maps, independent of the gate, the circuit,
the physical record, and the simulation level. -/
structure Coding (Q S : Ports) where
  letter : Q
  cut : Boundary Q (words S Q)
  encode : Mat (words S Q) Q
  gram : encodeᴴ * encode = 1
  writes : cut.write encode
  decode : KrausFamily (words S Q) Q
  tp : decode.IsTP
  reads : ∀ i, cut.read (decode.op i)
  report : words S Q → Q
  support : ∀ i x y, decode.op i y x ≠ 0 → report x = y

namespace Coding

variable (c : Coding Q S)

/-- First compare the actual output alphabet wire by wire. -/
def read (A : Ports) : KrausFamily (Wire (grid A S) Q) (Wire A Q) :=
  (KrausFamily.pi (fun _ : A => c.decode)).reindex (collect A S Q) (Equiv.refl _)

def write (A : Ports) : KrausFamily (Wire A Q) (Wire (grid A S) Q) :=
  (KrausFamily.pi (fun _ : A => KrausFamily.single c.encode)).reindex
    (Equiv.refl _) (collect A S Q)

def classicalRead (A : Ports) (x : Wire (grid A S) Q) : Wire A Q :=
  fun i => c.report (collect A S Q x i)

theorem read_tp (A : Ports) : (c.read A).IsTP :=
  (KrausFamily.isTP_pi fun _ : A => c.tp).reindex _ _

theorem write_tp (A : Ports) : (c.write A).IsTP := by
  have h : (KrausFamily.single c.encode).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
    exact c.gram
  exact (KrausFamily.isTP_pi fun _ : A => h).reindex _ _

theorem read_support (A : Ports) (a : (c.read A).Index) (x : Wire (grid A S) Q) (y : Wire A Q)
    (h : (c.read A).op a y x ≠ 0) : c.classicalRead A x = y := by
  funext i
  change (∏ j, c.decode.op (a j) (y j) (collect A S Q x j)) ≠ 0 at h
  exact c.support _ _ _ ((Finset.prod_ne_zero_iff.mp h) i (mem_univ _))

theorem at_cut (M : Act Q (grid B S) (grid A S)) (i : (c.read B).Index)
    (j : (c.write A).Index) :
    (c.read B).op i * M * (c.write A).op j =
      bank (fun a : B => c.decode.op (i a)) * blocks M * bank (fun _ : A => c.encode) := by
  let L := bank (fun a : B => c.decode.op (i a))
  let R := bank (fun _ : A => c.encode)
  let p := collect B S Q
  let q := collect A S Q
  have he : M = (blocks M).submatrix p q := by
    ext
    simp [blocks, p, q]
  change L.submatrix (Equiv.refl _) p * M * R.submatrix q (Equiv.refl _) =
    L * blocks M * R
  conv_lhs => rw [he, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  rfl

end Coding

end

/-!
## Iterated circuit substitution on the original tree of locations

The recursive grouping order matches the physical expansion order.
The same label controls every use of its location, including all
hidden Kraus indices. No new sample is taken when a level is removed.
-/

section

variable {S : Ports} {G : Alphabet Q} {m k r : ℕ} {J : Type}

/-- The input and output wires of the executed simulation. -/
def region (S : Ports) : ℕ → Ports → Ports
  | 0, A => A
  | r + 1, A => region S r (grid A S)

/-- A region of nonempty sites over a nonempty port set is nonempty. -/
theorem region_nonempty {S A : Ports} [Nonempty S] [Nonempty A] (r : ℕ) :
    Nonempty (region S r A) := by
  induction r generalizing A with
  | zero => assumption
  | succ r ih =>
    have : Nonempty (grid A S) := inferInstanceAs (Nonempty (A × S))
    exact ih

/-- The nested pairing is the order in which symbols are replaced. -/
def sites (m : ℕ) : ℕ → Type → Type
  | 0, J => J
  | r + 1, J => sites m r (J × Fin m)

def descendants (h : J → Labels m (r + 1)) (x : J × Fin m) : Labels m r :=
  h x.1 x.2

def flatten (m : ℕ) : (r : ℕ) → {J : Type} → (J → Labels m r) → sites m r J → Bool
  | 0, _, h => h
  | r + 1, _, h => flatten m r (descendants h)

theorem promote_descendants (k : ℕ) (h : J → Labels m (r + 1)) :
    Book.promote k (fun x => Labels.bad k (descendants h x)) =
      fun j => Labels.bad k (h j) := rfl

def Book.compile (P : Book G S m) :
    (r : ℕ) → {A B : Ports} → {J : Type} → Net G J A B →
      Net G (sites m r J) (region S r A) (region S r B)
  | 0, _, _, _, u => u
  | r + 1, _, _, _, u => compile P r (P.grow u)

namespace Coding

variable (c : Coding Q S)

def load : (r : ℕ) → (A : Ports) → KrausFamily (Wire A Q) (Wire (region S r A) Q)
  | 0, A => KrausFamily.single (1 : Act Q A A)
  | r + 1, A => (load r (grid A S)).comp (c.write A)

def unpack : (r : ℕ) → (A : Ports) → KrausFamily (Wire (region S r A) Q) (Wire A Q)
  | 0, A => KrausFamily.single (1 : Act Q A A)
  | r + 1, A => (c.read A).comp (unpack r (grid A S))

def outcome : (r : ℕ) → (A : Ports) → Wire (region S r A) Q → Wire A Q
  | 0, _ => id
  | r + 1, A => c.classicalRead A ∘ outcome r (grid A S)

theorem identity_tp (Q A : Ports) : (KrausFamily.single (1 : Act Q A A)).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single]
  simp

theorem load_tp (r : ℕ) (A : Ports) : (c.load r A).IsTP := by
  induction r generalizing A with
  | zero => exact identity_tp Q A
  | succ r ih => exact (ih _).comp (c.write_tp A)

theorem unpack_tp (r : ℕ) (A : Ports) : (c.unpack r A).IsTP := by
  induction r generalizing A with
  | zero => exact identity_tp Q A
  | succ r ih => exact (c.read_tp A).comp (ih _)

theorem unpack_support (r : ℕ) (A : Ports) :
    ∀ i x y, (c.unpack r A).op i y x ≠ 0 → c.outcome r A x = y := by
  induction r generalizing A with
  | zero =>
    rw [unpack, outcome]
    intro i x y h
    change (1 : Act Q A A) y x ≠ 0 at h
    by_contra he
    exact h (Matrix.one_apply_ne (Ne.symm he))
  | succ r ih =>
    let R : SupportedChannel (fun x y => c.outcome r (grid A S) x = y) :=
      ⟨c.unpack r (grid A S), c.unpack_tp _ _, ih _⟩
    let D : SupportedChannel (fun x y => c.classicalRead A x = y) :=
      ⟨c.read A, c.read_tp _, c.read_support _⟩
    intro i x y h
    obtain ⟨z, hz, he⟩ := (R.thenDo D).support i x y h
    exact (congrArg (c.classicalRead A) hz).trans he

def measurement (r : ℕ) (A : Ports) : SupportedChannel (fun x y => c.outcome r A x = y) :=
  ⟨c.unpack r A, c.unpack_tp r A, c.unpack_support r A⟩

theorem born_unpack (r : ℕ) (A : Ports) {O : Type} [DecidableEq O] (f : Wire A Q → O)
    (ρ : Act Q (region S r A) (region S r A)) :
    SupportedChannel.born f ((c.unpack r A).map ρ) =
      SupportedChannel.born (f ∘ c.outcome r A) ρ :=
  (c.measurement r A).born_map _ _ (fun _ _ h => congrArg f h.symm) ρ

end Coding

end

/-!
## Occurrences, parallel time and workspace of the compiled net

The list includes source preparation and idle vertices. Simultaneous
branches have equal running times. The workspace bound includes the
private wires used inside each recipe, even if discarded later.
-/

section

variable {G : Alphabet Q} {S : Ports} {m w p : ℕ} {J K : Type}

namespace Net

def events : {A B : Ports} → Net G J A B → List J
  | _, _, .gate j _ => [j]
  | _, _, .thenDo u v => u.events ++ v.events
  | _, _, .both u v => u.events ++ v.events
  | _, _, .wires u _ _ => u.events

def ticks : {A B : Ports} → Net G J A B → ℕ
  | _, _, .gate _ _ => 1
  | _, _, .thenDo u v => u.ticks + v.ticks
  | _, _, .both u v => max u.ticks v.ticks
  | _, _, .wires u _ _ => u.ticks

/-- A waiting wire is represented by explicit locations. -/
def Timed : {A B : Ports} → Net G J A B → Prop
  | _, _, .gate _ _ => True
  | _, _, .thenDo u v => u.Timed ∧ v.Timed
  | _, _, .both u v => u.Timed ∧ v.Timed ∧ u.ticks = v.ticks
  | _, _, .wires u _ _ => u.Timed

def space : {A B : Ports} → Net G J A B → ℕ
  | _, _, .gate _ g => max (Fintype.card (G.input g)) (Fintype.card (G.output g))
  | _, _, .thenDo u v => max u.space v.space
  | _, _, .both u v => u.space + v.space
  | _, _, .wires u _ _ => u.space

theorem events_index (f : J → K) (u : Net G J A B) :
    (u.index f).events = u.events.map f := by
  induction u <;> simp_all only [events, index, List.map_cons, List.map_nil, List.map_append]

theorem ticks_index (f : J → K) (u : Net G J A B) : (u.index f).ticks = u.ticks := by
  induction u <;> simp_all only [ticks, index]

theorem space_index (f : J → K) (u : Net G J A B) : (u.index f).space = u.space := by
  induction u <;> simp_all only [space, index]

theorem timed_index (f : J → K) (u : Net G J A B) : (u.index f).Timed ↔ u.Timed := by
  induction u <;> simp_all only [Timed, index, ticks_index]

end Net

namespace Book

structure Schedule (P : Book G S m) (w p : ℕ) : Prop where
  once : ∀ g, (P.recipe g).events.Nodup
  timed : ∀ g, (P.recipe g).Timed
  ticks : ∀ g, (P.recipe g).ticks = w
  space : ∀ g, (P.recipe g).space ≤
    max (Fintype.card (G.input g)) (Fintype.card (G.output g)) * p

variable {P : Book G S m}

theorem Schedule.ticks_grow (h : P.Schedule w p) (u : Net G J A B) :
    (P.grow u).ticks = u.ticks * w := by
  induction u with
  | gate j g => rw [grow, Net.ticks_index, h.ticks, Net.ticks, one_mul]
  | thenDo u v hu hv => rw [grow, Net.ticks, hu, hv, Net.ticks, add_mul]
  | both u v hu hv =>
    change max (P.grow u).ticks (P.grow v).ticks = max u.ticks v.ticks * w
    rw [hu, hv]
    rcases le_total u.ticks v.ticks with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right _ h)]
    rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right _ h)]
  | wires u i o hu => exact hu

theorem Schedule.timed_grow (h : P.Schedule w p) (u : Net G J A B)
    (ht : u.Timed) : (P.grow u).Timed := by
  induction u with
  | gate j g => rw [grow, Net.timed_index]; exact h.timed g
  | thenDo u v hu hv => exact ⟨hu ht.1, hv ht.2⟩
  | both u v hu hv =>
    refine ⟨hu ht.1, hv ht.2.1, ?_⟩
    rw [h.ticks_grow, h.ticks_grow, ht.2.2]
  | wires u i o hu => exact hu ht

theorem Schedule.space_grow (h : P.Schedule w p) (u : Net G J A B) :
    (P.grow u).space ≤ u.space * p := by
  induction u with
  | gate j g => rw [grow, Net.space_index]; exact h.space g
  | thenDo u v hu hv =>
    exact max_le (hu.trans (Nat.mul_le_mul_right _ (le_max_left _ _)))
      (hv.trans (Nat.mul_le_mul_right _ (le_max_right _ _)))
  | both u v hu hv =>
    rw [Net.space, add_mul]
    exact Nat.add_le_add hu hv
  | wires u i o hu => exact hu

theorem Schedule.ticks_compile (h : P.Schedule w p) (r : ℕ) (u : Net G J A B) :
    (P.compile r u).ticks = u.ticks * w ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; rfl
  | succ r ih =>
    exact (ih (P.grow u)).trans (by rw [h.ticks_grow, mul_assoc, pow_succ'])

theorem Schedule.timed_compile (h : P.Schedule w p) (r : ℕ) (u : Net G J A B) (ht : u.Timed) :
    (P.compile r u).Timed := by
  induction r generalizing J A B with
  | zero => exact ht
  | succ r ih => exact ih _ (h.timed_grow u ht)

theorem Schedule.space_compile (h : P.Schedule w p) (r : ℕ) (u : Net G J A B) :
    (P.compile r u).space ≤ u.space * p ^ r := by
  induction r generalizing J A B with
  | zero => rw [pow_zero, mul_one]; exact le_rfl
  | succ r ih =>
    rw [compile, pow_succ', ← mul_assoc]
    exact (ih _).trans (Nat.mul_le_mul_right _ (h.space_grow _))

end Book

end

/-!
## Unique physical occurrences and the volume bound

Every actual vertex has its own address when both the source
labelling and the local schedules are injective. Padding is permitted
in recipes but is never counted as executed physical work.
-/

section

variable {G : Alphabet Q} {S : Ports} {m w p : ℕ} {J : Type}

structure Net.Numbered [Fintype J] (u : Net G J A B) : Prop where
  once : u.events.Nodup
  covered : ∀ j, j ∈ u.events

theorem Net.Numbered.count [Fintype J] {u : Net G J A B} (h : u.Numbered) :
    u.events.length = Fintype.card J := by
  classical
  have he : u.events.toFinset = univ := Finset.eq_univ_of_forall fun j =>
    List.mem_toFinset.mpr (h.covered j)
  rw [← List.toFinset_card_of_nodup h.once, he, card_univ]

namespace Book

variable {P : Book G S m}

theorem parent_mem (P : Book G S m) (u : Net G J A B) (x : J × Fin m)
    (h : x ∈ (P.grow u).events) : x.1 ∈ u.events := by
  induction u with
  | gate j g =>
    rw [grow, Net.events_index] at h
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact List.mem_singleton_self _
  | thenDo u v hu hv =>
    exact List.mem_append.mpr ((List.mem_append.mp h).imp hu hv)
  | both u v hu hv =>
    exact List.mem_append.mpr ((List.mem_append.mp h).imp hu hv)
  | wires u i o hu => exact hu h

private theorem append_once (P : Book G S m) (u : Net G J A B) (v : Net G J C D)
    (h : (u.events ++ v.events).Nodup)
    (hu : u.events.Nodup → (P.grow u).events.Nodup)
    (hv : v.events.Nodup → (P.grow v).events.Nodup) :
    ((P.grow u).events ++ (P.grow v).events).Nodup := by
  obtain ⟨au, av, sep⟩ := List.nodup_append.mp h
  refine List.nodup_append.mpr ⟨hu au, hv av, ?_⟩
  intro x hx y hy he
  exact sep _ (P.parent_mem _ _ hx) _ (P.parent_mem _ _ hy) (congrArg Prod.fst he)

theorem Schedule.once_grow (h : P.Schedule w p) (u : Net G J A B) (hu : u.events.Nodup) :
    (P.grow u).events.Nodup := by
  induction u with
  | gate j g =>
    rw [grow, Net.events_index]
    exact (h.once g).map (fun _ _ he => (Prod.mk.inj he).2)
  | thenDo u v a b => exact append_once P u v hu a b
  | both u v a b => exact append_once P u v hu a b
  | wires u i o a => exact a hu

theorem Schedule.once_compile (h : P.Schedule w p) (r : ℕ) (u : Net G J A B)
    (hu : u.events.Nodup) : (P.compile r u).events.Nodup := by
  induction r generalizing J A B with
  | zero => exact hu
  | succ r ih => exact ih _ (h.once_grow u hu)

theorem Schedule.volume_compile (h : P.Schedule w p) (r : ℕ) [Fintype J] (u : Net G J A B)
    (hu : u.events.Nodup) : (P.compile r u).events.length ≤ Fintype.card J * m ^ r := by
  induction r generalizing J A B with
  | zero =>
    rw [compile, pow_zero, mul_one]
    exact hu.length_le_card
  | succ r ih =>
    rw [compile, pow_succ', ← mul_assoc]
    have h' := ih _ (h.once_grow u hu)
    rw [Fintype.card_prod, Fintype.card_fin] at h'
    exact h'

end Book

end

/-!
## Two-wire gates and their logical bases

The circuit uses functions on labelled ports. The physical SUM
proof uses a pair of logical values and two packed physical words.
Here are the exact changes of basis, with the control first.
-/

abbrev two : Ports := Ports.of (Option Unit)

abbrev one : Ports := Ports.of Unit

/-- One two-letter port. -/
abbrev bit : Ports := Ports.of Bool

/-- A set of five ports. -/
abbrev five : Ports := Ports.of (Fin 5)

scoped instance one_nonempty : Nonempty one.Carrier := ⟨()⟩

scoped instance five_nonempty : Nonempty five.Carrier := inferInstanceAs (Nonempty (Fin 5))

def doublet {T : Type} (x y : T) : two → T
  | none => x
  | some _ => y

def twoBasis (Q : Ports) : Wire two Q ≃ (Q × Q) where
  toFun x := (x none, x (some ()))
  invFun x := doublet x.1 x.2
  left_inv _ := by funext j; cases j <;> rfl
  right_inv _ := rfl

def oneBasis (Q : Ports) : Wire one Q ≃ Q where
  toFun x := x ()
  invFun x _ := x
  left_inv _ := rfl
  right_inv _ := rfl

theorem allows_pair {T : Type} {P : T → Prop} {x y : T} (hx : P x) (hy : P y) :
    Allows P (Clean two) (doublet x y) := by
  rintro (_ | _)
  · exact fun _ => hx
  exact fun _ => hy

theorem two_bank (L R : Mat Q X) :
    bank (A := two) (doublet L R) =
      (L ⊗ₖ R).submatrix (twoBasis Q) (twoBasis X) := by
  ext x y
  change (∏ i : Option Unit, doublet L R i (x i) (y i)) = _
  rw [Fintype.prod_option, Fintype.prod_unique]
  rfl

theorem one_bank (L : Mat Q X) :
    bank (A := one) (fun _ => L) = L.submatrix (oneBasis Q) (oneBasis X) := by
  ext x y
  change (∏ i : Unit, L (x i) (y i)) = _
  rw [Fintype.prod_unique]
  rfl

end

end FTQCLean.AharonovBenOr.Network
