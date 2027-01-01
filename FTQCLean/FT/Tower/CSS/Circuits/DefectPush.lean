/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.Circuits.TwoPictures

/-!
# Moving the faults of a circuit into its bad locations

Let `δ` be faults of a CSS circuit in one picture, and `B` a set of its locations. Suppose that a
location outside `B` has a fault only on the qubits which the circuit next uses at a location of
`B`, and not on its record. Then the faults can be moved: there are faults `G` at the locations of
`B` only which give the same record, for every tape (`CSSTower.exists_run_push`).

This is the last step of Lemma 14.5 of Gottesman for a decoder of blocks whose simulation of `C`
has been written exactly, as a run of `C` with a fault `δ` at every location. There `B` is the set
of bad locations: the output blocks of a good location are right only when they do not enter a bad
one.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Lemma 14.5 and Procedure 14.1.
-/

namespace CSSTower

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- **The faults of the locations outside `B` can be moved to the locations of `B`**, when they are
on qubits that enter `B` next. -/
theorem exists_run_push (hP : (P.map Prod.fst).Nodup) (β : L → Bool) (B : Finset L) {δ : L → PF}
    (hv : ∀ x ∈ P, x.1 ∉ B → ∀ q ∈ x.2.supp, ∀ hk : BitTower.IsLink (skel P) (x.1, q),
      BitTower.Link.cons (⟨(x.1, q), hk⟩ : BitTower.Link (skel P)) ∉ B →
        (step (β x.1) x.1 x.2 (δ x.1) 0 0).v q = 0)
    (hr : ∀ x ∈ P, x.1 ∉ B → ∀ q, x.2 = .meas q → β x.1 = false →
      (step (β x.1) x.1 x.2 (δ x.1) 0 0).r x.1 = 0) :
    ∃ G : L → PF, (∀ l, l ∉ B → G l = 0) ∧
      ∀ (ω : L → Bool) (l : L), β l = false → (run β P δ ω 0).r l = (run β P G ω 0).r l := by
  have hz : ∀ s : PSt Q L, s + 0 = s := fun s => by ext <;> simp
  have hstep : ∀ {pre rest : List (L × Op Q)} {l : L} {op : Op Q} {sC sF tr : PSt Q L},
      pre ++ (l, op) :: rest = P →
      (sF = tr ∧ WireInv β B (fun _ q x => x = tr.v q) tr.r ((l, op) :: rest) sC) →
      (∀ s ∈ [(l, op)].map Prod.fst, True → (run β (P.flatMap fun x => [x]) δ 0 0).r s =
        (run β [(l, op)] δ 0 sF).r s) →
      ∃ (f : PF) (w : Bool), (l ∉ B → f = 0) ∧ (True → w = (0 : L → Bool) l ∧ True) ∧
        (run β [(l, op)] δ 0 sF = step (β l) l op (δ l) 0 tr ∧
          WireInv β B (fun _ q x => x = (step (β l) l op (δ l) 0 tr).v q)
            (step (β l) l op (δ l) 0 tr).r rest (step (β l) l op f w sC)) := by
    rintro pre rest l op sC sF tr hpre ⟨rfl, hinv⟩ -
    have hx : (l, op) ∈ P := hpre ▸ by simp
    have hadd : ∀ s : PSt Q L, step (β l) l op (δ l) 0 s =
        step (β l) l op 0 0 s + step (β l) l op (δ l) 0 0 := fun s => by
      rw [← step_add, zero_add, add_zero, hz]
    have hm : l ∉ B → (∀ q ∈ op.supp, sC.v q = sF.v q) → ∀ q, op = .meas q → β l = false →
        (step (β l) l op (δ l) 0 sF).r l = sC.v q := fun hl h q hq hb => by
      have h0 := hr _ hx hl q hq hb
      simp only at h0
      rw [hadd, PSt.add_r, Pi.add_apply, h0, add_zero]
      subst hq
      rw [hb, h q (by simp [Op.supp])]
      simp [step]
    have ho : l ∉ B → (∀ q ∈ op.supp, sC.v q = sF.v q) → ∀ q ∈ op.supp,
        ∀ hk : BitTower.IsLink (skel P) (l, q),
          BitTower.Link.cons (⟨(l, q), hk⟩ : BitTower.Link (skel P)) ∉ B →
            (step (β l) l op 0 0 sC).v q = (step (β l) l op (δ l) 0 sF).v q :=
      fun hl h q hq hk hc => by
        have h0 := hv _ hx hl q hq hk hc
        simp only at h0
        rw [hadd, PSt.add_v, Pi.add_apply, h0, add_zero]
        exact step_v_congr h hq
    obtain ⟨f, w, hf, hw, h⟩ := hinv.step (R' := fun _ q x =>
        x = (step (β l) l op (δ l) 0 sF).v q) (reg' := (step (β l) l op (δ l) 0 sF).r)
      (X := fun w => w = 0) hP hpre (fun q hq _ x hx => by rw [hx, step_v_of_notMem hq])
      (fun l' hl' => step_r_of_ne hl') (fun h => step_r_self _ _ _ _ _ _ h)
      (fun _ => ⟨⟨0, rfl⟩, fun q => (step (β l) l op (δ l) 0 sF).v q, fun _ _ _ _ => rfl⟩)
      (fun hl h => ⟨0, rfl, hm hl h, ho hl h⟩)
    exact ⟨f, w, hf, fun _ => ⟨hw, trivial⟩, rfl, h⟩
  have hblk : ∀ x y : L × Op Q, x ∈ P → y ∈ P → x.1 ≠ y.1 → ∀ s ∈ [x].map Prod.fst,
      s ∉ [y].map Prod.fst := by
    intro x y _ _ hne s hs hs'
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hs hs'
    exact hne (hs.symm.trans hs')
  obtain ⟨G, τ, hG, hrun, hτ⟩ : ∃ (G : L → PF) (τ : L → Bool), (∀ l, l ∉ B → G l = 0) ∧
      (∀ l, β l = false → (run β P G τ 0).r l = (run β P δ 0 0).r l) ∧
        ∀ x ∈ P, τ x.1 = (0 : L → Bool) x.1 := by
    obtain ⟨G, τ, hG, hrun, hid⟩ := exists_run_gen hP β (fun x => [x]) β δ 0 (fun _ => True)
      (run β (P.flatMap fun x => [x]) δ 0 0).r
      (fun rest sC sF tr => sF = tr ∧ WireInv β B (fun _ q x => x = tr.v q) tr.r rest sC)
      (fun (s : PSt Q L) x => step (β x.1) x.1 x.2 (δ x.1) 0 s) B 0 (fun _ _ => True) True
      (fun sC tr => ∀ l, β l = false → sC.r l = tr.r l) hstep (fun _ _ _ h => h.2.1) hblk P []
      rfl 0 0 0 ⟨rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩ (fun _ _ => rfl)
    exact ⟨G, τ, hG, hrun, (hid trivial).1⟩
  refine ⟨G, hG, fun ω l hl => ?_⟩
  have h1 : run β P G τ 0 = run β P G 0 0 := run_congr (fun x hx =>
    ⟨rfl, rfl, hτ x hx⟩) _
  have h2 := hrun l hl
  rw [h1] at h2
  have h3 : (run β P δ 0 0).r l = (run β P G 0 0).r l := h2.symm
  have h4 : ∀ F : L → PF, run β P F ω 0 = run β P F 0 0 + run β P 0 ω 0 := fun F => by
    have h := run_add β P F 0 0 ω (0 : PSt Q L) 0
    rwa [add_zero, zero_add, hz] at h
  rw [h4 δ, h4 G, PSt.add_r, PSt.add_r, Pi.add_apply, Pi.add_apply, h3]

end CSSTower
