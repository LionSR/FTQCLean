/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.List.Nodup
import Mathlib.Data.Prod.Basic

/-!
# The gadgets on the outgoing links of a location

In the simulation `FT(C)` of a circuit, a location with several output qubits is followed by one
error-correction gadget on every output qubit that is used later, that is on every outgoing link
`(l, q)` of the location `l`. Such a gadget changes the data of its own qubit and writes its own
records only. So the gadgets do not disturb one another: every qubit goes through its own gadget,
from the data it had before, and everything else stays as it was. This file proves this for any
actions `act k` of the links `k`, on any states `σ`; it holds for every code, and the state may
contain the state of the decoder.

## Main statement

* `BitTower.fold_links`: the state after the actions of the links of a location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Definition 10.6 and Section 14.2 (a gate gadget is followed by an error-correction gadget on every
block).
-/

namespace BitTower

variable {L Q σ D R E Lf ρ : Type*} {K : L × Q → Prop} [DecidablePred K]

/-- **The gadgets on the outgoing links of a location do not disturb one another.** Let `Fd qs` be
the composition of the actions `act (l, q)` of the links `(l, q)` with `q` in the list `qs` of
distinct qubits. If `act k` changes only the data `dat · q` of the qubit `q` of `k` and the records
`rcd · (lab k e)`, and keeps `inv`, then after `Fd qs`

* the other qubits keep their data;
* `inv` is kept;
* the records of other links are kept;
* a qubit `q` of the list with a link has gone through the action of its link from a state `y` with
  the same data of `q` and the same records of the link as the initial state. -/
theorem fold_links {act : {p // K p} → σ → σ} {lab : {p // K p} → E → Lf} {dat : σ → Q → D}
    {rcd : σ → Lf → R} {inv : σ → ρ} {Fd : List Q → σ → σ} (l : L) (h0 : ∀ x, Fd [] x = x)
    (h1 : ∀ q qs x, Fd (q :: qs) x = Fd qs (if h : K (l, q) then act ⟨(l, q), h⟩ x else x))
    (hlab : ∀ k k' e e', lab k e = lab k' e' → k = k')
    (hdat : ∀ k x q, q ≠ k.val.2 → dat (act k x) q = dat x q)
    (hrcd : ∀ k x l', (∀ e, l' ≠ lab k e) → rcd (act k x) l' = rcd x l')
    (hinv : ∀ k x, inv (act k x) = inv x) : ∀ (qs : List Q), qs.Nodup → ∀ x,
      (∀ q, (q ∉ qs ∨ ¬K (l, q)) → dat (Fd qs x) q = dat x q) ∧ inv (Fd qs x) = inv x ∧
      (∀ l', (∀ (k : {p // K p}) e, k.val.1 = l → k.val.2 ∈ qs → l' ≠ lab k e) →
        rcd (Fd qs x) l' = rcd x l') ∧
      ∀ q ∈ qs, ∀ hk : K (l, q), ∃ y, dat y q = dat x q ∧
        (∀ e, rcd y (lab ⟨(l, q), hk⟩ e) = rcd x (lab ⟨(l, q), hk⟩ e)) ∧
        dat (Fd qs x) q = dat (act ⟨(l, q), hk⟩ y) q ∧
        ∀ e, rcd (Fd qs x) (lab ⟨(l, q), hk⟩ e) =
          rcd (act ⟨(l, q), hk⟩ y) (lab ⟨(l, q), hk⟩ e)
  | [], _, x => ⟨fun _ _ => by rw [h0], by rw [h0], fun _ _ => by rw [h0], fun _ h => by simp at h⟩
  | q₀ :: qs, hnd, x => by
    rw [List.nodup_cons] at hnd
    set x1 := if h : K (l, q₀) then act ⟨(l, q₀), h⟩ x else x with hx1
    obtain ⟨i1, i2, i3, i4⟩ := fold_links l h0 h1 hlab hdat hrcd hinv qs hnd.2 x1
    have hd : ∀ q, (q ≠ q₀ ∨ ¬K (l, q)) → dat x1 q = dat x q := fun q hq => by
      by_cases h : K (l, q₀)
      · rw [hx1, dite_eq_left h]
        exact hdat ⟨(l, q₀), h⟩ x q fun he => hq.elim (· he) fun hn => hn (he ▸ h)
      · rw [hx1, dite_eq_right h]
    have hr : ∀ l', (∀ (k : {p // K p}) e, k.val.1 = l → k.val.2 = q₀ → l' ≠ lab k e) →
        rcd x1 l' = rcd x l' := fun l' hl => by
      by_cases h : K (l, q₀)
      · rw [hx1, dite_eq_left h]
        exact hrcd ⟨(l, q₀), h⟩ x l' fun e => hl _ e rfl rfl
      · rw [hx1, dite_eq_right h]
    have hi : inv x1 = inv x := by
      by_cases h : K (l, q₀)
      · rw [hx1, dite_eq_left h]
        exact hinv ⟨(l, q₀), h⟩ x
      · rw [hx1, dite_eq_right h]
    have hne' : ∀ {q} (hk : K (l, q)) (k' : {p // K p}) (e e'), q ≠ k'.val.2 →
        lab ⟨(l, q), hk⟩ e ≠ lab k' e' := fun hk k' e e' h he =>
      h (congrArg (·.val.2) (hlab _ _ _ _ he))
    rw [h1, ← hx1]
    refine ⟨fun q hq => ?_, i2.trans hi, fun l' hl => ?_, fun q hq hk => ?_⟩
    · exact (i1 q (hq.imp_left fun h h' => h (List.mem_cons_of_mem _ h'))).trans
        (hd q (hq.imp_left fun h he => h (he ▸ List.mem_cons_self)))
    · exact (i3 l' fun k e hk hq => hl k e hk (List.mem_cons_of_mem _ hq)).trans
        (hr l' fun k e hk hq => hl k e hk (hq ▸ List.mem_cons_self))
    · rcases List.mem_cons.mp hq with rfl | hq
      · have e1 : x1 = act ⟨(l, q), hk⟩ x := by rw [hx1, dite_eq_left hk]
        exact ⟨x, rfl, fun _ => rfl, (i1 q (Or.inl hnd.1)).trans (by rw [e1]), fun e =>
          (i3 _ fun k' e' _ hq' => hne' hk k' e e' fun h => hnd.1 (h ▸ hq')).trans (by rw [e1])⟩
      · have hne : q ≠ q₀ := fun he => hnd.1 (he ▸ hq)
        obtain ⟨y, a, b, c, d⟩ := i4 q hq hk
        exact ⟨y, a.trans (hd q (Or.inl hne)), fun e => (b e).trans
          (hr _ fun k' e' _ hq' => hne' hk k' e e' fun h => hne (h.trans hq')), c, d⟩

end BitTower
