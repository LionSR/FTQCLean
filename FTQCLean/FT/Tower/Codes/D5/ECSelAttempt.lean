/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.AttemptFrameEC
import FTQCLean.FT.Tower.Codes.D5.CertificateEC
import FTQCLean.FT.Tower.Codes.D5.WellFormed

/-!
# The verified ancillas of `[[17, 1, 5]]` error correction as attempts of their own

The data `Gadgets.ECSelRec` for the error-correction fragment `D5.ecFrag` (Gottesman,
Section 13.1 and Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7): its
selected locations, the two verified preparations of `|0̄⟩` and `|+̄⟩`, come before the columns of
Steane error correction and act on the ancillas only, where error correction is well formed; so
they form a well-formed fragment (`Frag.restrict_wellFormed`). Its order is the preparation of
`|0̄⟩` followed by that of `|+̄⟩` (`D5.restrict_order`), on disjoint qubits, so the record flip at
a location of either preparation is the flip of that preparation by itself
(`Frag.flipIn_embed`), and the acceptance `D5.ecAcc` is the rule `D5.ecAccFlip` on the record
flip (`D5.ecAcc_eq_ecAccFlip`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1,
Section 12.3.1, Section 13.1 and Section 14.5.2; Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7.

## Main definitions

* `FTQCLean.Tower.D5.ecAccFlip`, `FTQCLean.Tower.D5.ecSelRec`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.D5

open Tower.CSS

/-- The location of the preparation of `|0̄⟩` as a selected location. -/
def mz (y : zeroFrag.Loc) : {e // ecSel e} := ⟨.inl y, rfl⟩

/-- The location of the preparation of `|+̄⟩` as a selected location. -/
def mp (y : plusFrag.Loc) : {e // ecSel e} := ⟨.inr (.inl y), rfl⟩

theorem sel_of_mem_prepOrder {l : ELoc} (h : l ∈ prepOrder) : ecSel l := by
  simp only [prepOrder, List.mem_append, List.mem_map, Function.comp_apply] at h
  rcases h with ⟨y, -, rfl⟩ | ⟨y, -, rfl⟩ <;> rfl

theorem not_mem_tailOrder {l : ELoc} (h : l ∈ tailOrder) : ¬ ecSel l := by
  simp only [tailOrder, chunk, List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, -, k, -, rfl⟩ := h
  simp [ecSel, isPrepLoc]

/-- **The selected locations of error correction in time order**: the preparation of `|0̄⟩`,
then that of `|+̄⟩`. -/
theorem restrict_order :
    (ecFrag.restrict ecSel).order = zeroFrag.order.map mz ++ plusFrag.order.map mp := by
  refine List.map_injective_iff.2 Subtype.val_injective ?_
  rw [Frag.restrict_order_map_val, show ecFrag.order = prepOrder ++ tailOrder from rfl,
    List.filter_append,
    List.filter_eq_self.2 fun l hl => decide_eq_true (sel_of_mem_prepOrder hl),
    List.filter_eq_nil_iff.2 fun l hl h => not_mem_tailOrder hl (of_decide_eq_true h),
    List.append_nil, List.map_append, List.map_map, List.map_map]
  rfl

/-- **The selected locations of error correction form a well-formed fragment** (Gottesman,
Definition 10.1). -/
theorem restrict_wellFormed : (ecFrag.restrict ecSel).WellFormed := by
  refine Frag.restrict_wellFormed ecFrag ecSel ?_ ?_
  · refine List.pairwise_append.2 ⟨?_, ?_, fun a ha _ _ _ => sel_of_mem_prepOrder ha⟩
    · exact List.pairwise_of_forall_mem_list fun a ha _ _ _ => sel_of_mem_prepOrder ha
    · exact List.pairwise_of_forall_mem_list fun _ _ b hb h => absurd h (not_mem_tailOrder hb)
  · rintro (i | e) ⟨l, hl, hq⟩
    · exfalso
      rcases l with y | y | ⟨j, k⟩
      · obtain ⟨x, -, hx⟩ := Finset.mem_map.1 hq
        exact inl_ne_zEmb i _ hx.symm
      · obtain ⟨x, -, hx⟩ := Finset.mem_map.1 hq
        exact inl_ne_pEmb i _ hx.symm
      · exact absurd hl (by simp [ecSel, isPrepLoc])
    · exact wf_ec_anc e

/-- **The acceptance of the verified ancillas of error correction on the record flip** of
their locations: both preparations pass their verification (`D5.accRule`; Gottesman,
Section 13.1). -/
def ecAccFlip (r : {e // ecSel e} → F2) : Bool :=
  accRule zeroDets (fun y : zeroFrag.Loc => r (mz y)) &&
    accRule plusDets (fun y : plusFrag.Loc => r (mp y))

set_option maxRecDepth 2000 in
theorem flipIn_mz (φ : {e // ecSel e} → Symp EQ F2) (y : zeroFrag.Loc) :
    (ecFrag.restrict ecSel).flipIn 0 φ (mz y) = zeroFrag.flipIn 0 (selZ φ) y := by
  obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (zeroFrag.mem_order y)
  have hnot : y ∉ zeroFrag.order.takeWhile fun x => decide (x ≠ y) := fun h => by
    simpa using List.mem_takeWhile_imp h
  have hpfx : (ecFrag.restrict ecSel).order.takeWhile (fun x => decide (x ≠ mz y)) =
      (zeroFrag.order.takeWhile fun x => decide (x ≠ y)).map mz := by
    refine List.takeWhile_ne_of_eq_append (B := B.map mz ++ plusFrag.order.map mp) ?_ ?_
    · rw [restrict_order]
      conv_lhs => rw [hB]
      rw [List.map_append, List.map_cons, List.append_assoc, List.cons_append]
    · intro h
      obtain ⟨y', hy', e⟩ := List.mem_map.1 h
      have : y' = y := Sum.inl_injective (congrArg Subtype.val e)
      exact hnot (this ▸ hy')
  rw [Frag.flipIn_embed (ecFrag.restrict ecSel) zeroFrag zEmb mz (fun _ => rfl) [] 0 φ y hpfx]
  simp only [List.foldl_nil, map_zero]
  rfl

set_option maxRecDepth 2000 in
theorem flipIn_mp (φ : {e // ecSel e} → Symp EQ F2)
    (hφ : ∀ a, Symp.support (φ a) ⊆ (ecFrag.op a.val).support) (y : plusFrag.Loc) :
    (ecFrag.restrict ecSel).flipIn 0 φ (mp y) = plusFrag.flipIn 0 (selP φ) y := by
  obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (plusFrag.mem_order y)
  have hnot : y ∉ plusFrag.order.takeWhile fun x => decide (x ≠ y) := fun h => by
    simpa using List.mem_takeWhile_imp h
  have hpfx : (ecFrag.restrict ecSel).order.takeWhile (fun x => decide (x ≠ mp y)) =
      zeroFrag.order.map mz ++ (plusFrag.order.takeWhile fun x => decide (x ≠ y)).map mp := by
    refine List.takeWhile_ne_of_eq_append (B := B.map mp) ?_ ?_
    · rw [restrict_order]
      conv_lhs => rw [hB]
      rw [List.map_append, List.map_cons, ← List.append_assoc]
    · intro h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨y', -, e⟩ := List.mem_map.1 h
        exact Sum.inl_ne_inr (congrArg Subtype.val e)
      · obtain ⟨y', hy', e⟩ := List.mem_map.1 h
        have : y' = y := Sum.inl_injective (Sum.inr_injective (congrArg Subtype.val e))
        exact hnot (this ▸ hy')
  rw [Frag.flipIn_embed (ecFrag.restrict ecSel) plusFrag pEmb mp (fun _ => rfl) _ 0 φ y hpfx]
  have h0 : Symp.comap pEmb ((zeroFrag.order.map mz).foldl
      (errStep (ecFrag.restrict ecSel).op φ) 0) = 0 := by
    rw [comap_foldl_errStep_of_disjoint _ _ _ (fun a ha b hb => ?_) (fun a _ => hφ a), map_zero]
    obtain ⟨y', -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨x, -, hx⟩ := Finset.mem_map.1 hb
    exact zEmb_ne_pEmb _ b hx
  rw [h0]
  rfl

/-- **The acceptance of the verified ancillas of error correction is a rule on their record
flip** (Gottesman, Section 13.1), for faults on the qubits of their locations. -/
theorem ecAcc_eq_ecAccFlip (φ : {e // ecSel e} → Symp EQ F2)
    (hφ : ∀ a, Symp.support (φ a) ⊆ (ecFrag.op a.val).support) :
    ecAcc φ = ecAccFlip ((ecFrag.restrict ecSel).flipIn 0 φ) := by
  have hz : (fun y : zeroFrag.Loc => (ecFrag.restrict ecSel).flipIn 0 φ (mz y)) =
      zeroFrag.flipIn 0 (selZ φ) := funext (flipIn_mz φ)
  have hp : (fun y : plusFrag.Loc => (ecFrag.restrict ecSel).flipIn 0 φ (mp y)) =
      plusFrag.flipIn 0 (selP φ) := funext (flipIn_mp φ hφ)
  simp only [ecAccFlip, hz, hp]
  rfl

/-- **The verified ancillas of `[[17, 1, 5]]` error correction as attempts of their own**
(`Gadgets.ECSelRec`; Gottesman, Section 13.1 and Section 14.5.2). -/
def ecSelRec : (gadgets (data ecFrag ecTrack)).ECSelRec ecSelG ecAcc where
  wellFormed := restrict_wellFormed
  accFlip := ecAccFlip
  ecAcc_eq := ecAcc_eq_ecAccFlip

end FTQCLean.Tower.D5
