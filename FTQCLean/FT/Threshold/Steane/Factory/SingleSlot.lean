/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Factory.AcceptedOrbit

/-! # Localizing a single charged factory address

An encoder can spread a Pauli on its own bank. The seven verification gates
copy its X word to the verifier or leave the candidate X word zero. Errors in
the verification stage stay on their physical column. These two cases give a
signed sparse candidate for every surviving accepted record.
-/

open Matrix Finset Steane713.Syndrome Steane713.Syndrome.Extraction
open Steane713.Syndrome.PauliHistory

namespace Steane713.Ancilla.FactoryHistory

theorem quiet_frame {h : History} {t : Tick} {b : Bool}
    (off : ∀ j, site b j t ∉ h.charged) : h.frame t b = 1 := by
  have q (j : Wire) : ¬h.live t b j := fun hit =>
    off j ((charge_iff h _).mpr ⟨t,b,j,hit,rfl⟩)
  simp only [History.live, not_or, not_not] at q
  ext j
  · simpa [History.frame, signed, pauli, xz] using (q j).1
  · simpa [History.frame, signed, pauli, xz] using (q j).2.1
  · simp [History.frame, signed, fun j => (q j).2.2]

private theorem only_at {h : History} {l : Location} (one : h.charged ⊆ {l})
    {t : Tick} {b : Bool} {j : Wire} (other : site b j t ≠ l) : site b j t ∉ h.charged :=
  fun m => other (mem_singleton.mp (one m))

private theorem empty_encoder (h : History) (b : Bool)
    (hp : h.frame .prep b = 1) (hh : h.frame .hadamard b = 1)
    (hc : ∀ n, h.frame (.encoder n) b = 1) : encoderFrame h b = 1 := by
  have fold (ns : List (Fin 9)) : afterCX h b ns 1 = 1 := by
    induction ns with
    | nil => rfl
    | cons n ns ih =>
      change afterCX h b ns (h.frame (.encoder n) b * cxFrame n 1) = 1
      simpa only [hc, map_one, one_mul] using ih
  rw [encoderFrame, hh, hp]
  simp only [hFrame, map_one, one_mul]
  exact fold _

private theorem quiet_joined {h : History} {t : Tick} (off : ∀ b, h.frame t b = 1) :
    joined h t = 1 := by
  unfold joined
  rw [off, off]
  exact map_one _

private theorem check_x (i : Wire) (P : JointPauli) (j : Wire) :
    (checkFrame i P).x (false,j) = P.x (false,j) ∧
    (checkFrame i P).x (true,j) = P.x (true,j) + (if j = i then P.x (false,j) else 0) := by
  change (Function.update P.x (true,i) (P.x (true,i) + P.x (false,i))) (false,j) = _ ∧
    (Function.update P.x (true,i) (P.x (true,i) + P.x (false,i))) (true,j) = _
  by_cases eq : j = i <;> simp [eq, Function.update_of_ne]

private theorem clean_x (h : History) (off : ∀ i, joined h (.check i) = 1)
    (ls : List Wire) (uniq : ls.Nodup) (P : JointPauli) (j : Wire) :
    (afterChecks h ls P).x (false,j) = P.x (false,j) ∧
    (afterChecks h ls P).x (true,j) = P.x (true,j) + (if j ∈ ls then P.x (false,j) else 0) := by
  induction ls generalizing P with
  | nil => simp [afterChecks]
  | cons i ls ih =>
    change (afterChecks h ls (_ * checkFrame i P)).x _ = _ ∧
      (afterChecks h ls (_ * checkFrame i P)).x _ = _
    rw [off, one_mul]
    obtain ⟨a,b⟩ := ih (List.nodup_cons.mp uniq).2 (checkFrame i P)
    rw [a,b,(check_x i P j).1,(check_x i P j).2]
    by_cases eq : j = i
    · subst j; simp [(List.nodup_cons.mp uniq).1]
    · simp [eq]

private theorem encoder_x {h : History} {l : EncoderLoc} {b : Bool}
    (one : h.charged ⊆ {.encode b l}) :
    (candidate h).x = 0 ∨ (candidate h).x = (verifierFrame h).x := by
  have other : encoderFrame h (!b) = 1 := by
    apply empty_encoder <;> intros <;> apply quiet_frame <;> intro j <;> apply only_at one <;>
      cases b <;> simp [site]
  have chk (i : Wire) : joined h (.check i) = 1 := by
    apply quiet_joined
    intro c
    apply quiet_frame
    intro j
    exact only_at one (by by_cases eq : j = i <;> simp [site, eq])
  have rd : joined h .read = 1 :=
    quiet_joined (fun _ => quiet_frame (fun _ => only_at one (by simp [site])))
  let P := Gadget.twoBlockPauli (encoderFrame h false, encoderFrame h true)
  have words (j : Wire) := clean_x h chk ordered (List.nodup_finRange _) P j
  have mem (j : Wire) : j ∈ ordered := List.mem_finRange _
  simp only [mem, ite_true] at words
  cases b with
  | false =>
    right; funext j
    change (joined h .read * afterChecks h ordered P).x (false,j) =
      (joined h .read * afterChecks h ordered P).x (true,j)
    rw [rd, one_mul,(words j).1,(words j).2]
    change _ = (encoderFrame h true).x j + _
    rw [show encoderFrame h true = 1 from other]
    simp
  | true =>
    left; funext j
    change (joined h .read * afterChecks h ordered P).x (false,j) = 0
    rw [rd,one_mul,(words j).1]
    change (encoderFrame h false).x j = 0
    rw [show encoderFrame h false = 1 from other]
    rfl

private theorem check_site_wire : ∀ b j t l, site b j t = Location.check l → j = l.wire := by
  decide +kernel

private def QuietAt (P : JointPauli) (j : Wire) := ∀ b, P.x (b,j) = 0 ∧ P.z (b,j) = 0

private theorem quiet_mul {A B : JointPauli} {j : Wire} (a : QuietAt A j) (b : QuietAt B j) :
    QuietAt (A*B) j := by intro v; simp [(a v).1,(a v).2,(b v).1,(b v).2]

private theorem check_quiet (P : JointPauli) {j : Wire} (q : QuietAt P j) (i : Wire) :
    QuietAt (checkFrame i P) j := by
  intro b
  change (Function.update P.x (true,i) _) _ = 0 ∧ (Function.update P.z (false,i) _) _ = 0
  by_cases eq : i = j
  · subst i; cases b <;> simp [Function.update_of_ne,(q true).1,(q false).1,(q true).2,(q false).2]
  · cases b <;> simp [Function.update_of_ne, Ne.symm eq,(q _).1,(q _).2]

private theorem check_support {h : History} {l : CheckLoc} (one : h.charged ⊆ {.check l}) :
    (candidate h).support ⊆ {l.wire} := by
  have enc (b : Bool) : encoderFrame h b = 1 := by
    apply empty_encoder <;> intros <;> apply quiet_frame <;> intro j <;>
      exact only_at one (by simp [site])
  intro j hj
  by_contra ne
  have diff : j ≠ l.wire := fun eq => ne (mem_singleton.mpr eq)
  have pin (t : Tick) (b : Bool) : ¬ h.live t b j := fun live => diff (check_site_wire b j t l
    (mem_singleton.mp (one ((charge_iff h _).mpr ⟨t,b,j,live,rfl⟩))))
  simp only [History.live, not_or, not_not] at pin
  have ins (t : Tick) : QuietAt (joined h t) j := by
    intro b
    cases b <;> simp [joined, Gadget.twoBlockPauli, History.frame, signed, pauli, xz, pin]
  have steps (ls : List Wire) (P : JointPauli) (q : QuietAt P j) :
      QuietAt (afterChecks h ls P) j := by
    induction ls generalizing P with
    | nil => exact q
    | cons i ls ih => exact ih _ (quiet_mul (ins _) (check_quiet _ q i))
  have empty : Gadget.twoBlockPauli (encoderFrame h false,encoderFrame h true) = 1 := by
    rw [enc,enc]; exact map_one _
  have result : QuietAt (finalFrame h) j := by
    unfold finalFrame
    rw [empty]
    exact quiet_mul (ins _) (steps _ _ (fun _ => ⟨rfl,rfl⟩))
  exact (GenPauli.mem_support.mp hj).elim (fun no => no (result false).1)
    (fun no => no (result false).2)

theorem accepted_representative {h : History} (one : h.charged.card ≤ 1)
    (ok : accepts (verifierFrame h).x = true) : (representativeOf (candidate h)).weight ≤ 1 := by
  let _ : Nonempty Location := ⟨.check (.gate 0)⟩
  obtain ⟨l,hl⟩ := card_le_one_iff_subset_singleton.mp one
  apply representative_small
  cases l with
  | check l => exact Or.inl ((card_le_card (check_support hl)).trans (by simp))
  | encode b l =>
    right
    rcases encoder_x hl with zero | copy
    · rw [zero]; exact S.zero_mem
    · rw [copy]; exact (accepts_iff _).mp ok

end Steane713.Ancilla.FactoryHistory
