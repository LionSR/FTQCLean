/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Ends

/-!
# Joint CNOT occurrences and single-wire waits

There are ten times per scan. At a coupling time a target address is the
CNOT location if occupied and the ancilla wait otherwise. Active data use the
second output of the same CNOT location. Their separate idle addresses are
padding. At both ends all addresses are singles. The read mark is placed
immediately before destructive readout, so its X bit can flip the report.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

abbrev Pulse := Unit ⊕ Color ⊕ Unit
abbrev first : Pulse := .inl ()
abbrev link (t : Color) : Pulse := .inr (.inl t)
abbrev last : Pulse := .inr (.inr ())

theorem pulse_count : Fintype.card Pulse = 10 := by simp [Pulse, Color]

/-- Each output supports an arbitrary pair of X and Z bits. -/
abbrev Stamp := (F2 × F2) × (F2 × F2)

/-- An `X` mark on the first port. -/
def xStamp : Stamp := ((1, 0), 0)

abbrev Draw (P C : Type) := C ⊕ P → Pulse → Stamp

namespace Scan

variable {P C : Type} [Fintype P] [Fintype C]

variable (S : Scan P C)

noncomputable def partner : Pulse → P → Option C
  | .inl _ => fun _ => none
  | .inr (.inr _) => fun _ => none
  | .inr (.inl t) => fun q =>
    if h : ∃ c, S.mask t c q ≠ 0 then some h.choose else none

theorem partner_iff (t : Color) (q : P) (c : C) :
    S.partner (link t) q = some c ↔ S.mask t c q ≠ 0 := by
  simp only [partner]
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun k => S.col_unique h.choose_spec k⟩
  · exact iff_of_false (by simp) (fun k => h ⟨c, k⟩)

theorem partner_edge {a : Pulse} {q : P} {c : C} (h : S.partner a q = some c) :
    S.check c q ≠ 0 := by
  rcases a with _|t|_ <;> try contradiction
  exact (S.mask_edge t ((S.partner_iff t q c).mp h)).choose

/-- Address and output wire within the address, before any marks are drawn. -/
noncomputable def slot (a : Pulse) : C ⊕ P → (C ⊕ P) × Bool
  | .inl c => (.inl c, false)
  | .inr q => match S.partner a q with
    | none => (.inr q, false)
    | some c => (.inl c, true)

theorem paired {t : Color} {b : S.Edge} (h : b ∈ S.gates t) :
    S.slot (link t) (.inl b.val.1) = (.inl b.val.1, false) ∧
      S.slot (link t) (.inr b.val.2) = (.inl b.val.1, true) := by
  have one : S.mask t b.val.1 b.val.2 = 1 := (S.occupied h) ▸ S.mask_one b
  exact ⟨rfl, by rw [slot, (S.partner_iff _ _ _).mpr (one ▸ one_ne_zero)]⟩

theorem slot_injective (a : Pulse) : Function.Injective (S.slot a) := by
  rintro (c|q) (d|r) h
  · simpa [slot] using h
  · cases k : S.partner a r <;> simp [slot, k] at h
  · cases k : S.partner a q <;> simp [slot, k] at h
  · cases k : S.partner a q <;> cases l : S.partner a r <;>
      simp only [slot, k, l, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, and_true,
        false_and] at h
    · exact congrArg Sum.inr h
    · subst_vars
      rcases a with _|t|_ <;> try contradiction
      exact congrArg Sum.inr (S.row_unique ((S.partner_iff t _ _).mp k)
        ((S.partner_iff t _ _).mp l))

theorem endpoints (w : C ⊕ P) :
    S.slot first w = (w, false) ∧ S.slot last w = (w, false) := by
  cases w <;> exact ⟨rfl, rfl⟩

theorem waiting [DecidableEq P] [DecidableEq C] (t : Color) (w : (S.stage t).Free) :
    S.slot (link t) w.val = (w.val, false) := by
  rcases w with ⟨c|q, h⟩
  · rfl
  · change S.slot (link t) (.inr q) = _
    cases k : S.partner (link t) q with
    | none => simp [slot, k]
    | some j =>
      obtain ⟨e, v⟩ := S.mask_edge t ((S.partner_iff t q j).mp k)
      have hb : (⟨(j, q), e⟩ : S.Edge) ∈ S.gates t := mem_filter.mpr ⟨mem_univ _, v⟩
      exact (h (mem_biUnion.mpr ⟨⟨(j, q), e⟩, hb, by simp [grid, footprint]⟩)).elim

noncomputable def mark (f : Draw P C) (a : Pulse) (w : C ⊕ P) : F2 × F2 :=
  let address := S.slot a w
  let p := f address.1 a
  if address.2 then p.2 else p.1

theorem paired_mark (f : Draw P C) {t : Color} {b : S.Edge} (h : b ∈ S.gates t) :
    (S.mark f (link t) (.inl b.val.1), S.mark f (link t) (.inr b.val.2)) =
      f (.inl b.val.1) (link t) := by
  simp [mark, (S.paired h).2, (S.paired h).1]

theorem mark_none (a : Pulse) (w : C ⊕ P) : S.mark 0 a w = 0 := by
  simp [mark]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
