/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadSpec
import FTQCSkel.FT.MFUniversal.GadECB
import FTQCLean.FT.ExRec.HilbertMemoryColumns

/-!
# The transversal gates on bits and the controlled Pauli gates are correct

The gadgets of `hold`, `reset`, `bgate` and `cpauli` act column by column on the data wires:
the copy `i` of every bit, and the qubit `i` of the block of the target. A fault in the column
`i` changes the copy `i` of the bits and leaves an error on the qubit `i`; the repetition code
of seven bits and the 7-qubit code correct one error.

For the classical gates the blocks of the location are blocks of bits, whose decoder is a
relabelling of the basis states: a nonzero entry of the decoded gadget is a run of its columns
(`MFGad.Sem`). With at most one fault or one input error, all copies of the bits but one carry
the logical values, and every column applies the gate to its copy; so every output word is
within distance one of the repeated image of the logical values.

For the controlled Pauli gate the controls are blocks of bits and the target is a block of the
7-qubit code. Every column applies to the qubit `i` of the target the Pauli read from the copy
`i` of the controls; with at most one fault or one input error all copies of the controls but
one carry the logical values, so a Kraus operator acts on the target as the logical Pauli times
an error on at most one qubit, which the 7-qubit code corrects (`MFGad.isGaCoh_ctlPart`).

## Main statements

* `MFGad.gadOK_hold`, `MFGad.gadOK_reset`, `MFGad.gadOK_bgate`, `MFGad.gadOK_cpauli`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

/-! ### Words of the repetition code -/

set_option maxRecDepth 20000 in
/-- A syndrome of the repetition code of weight at most one is that of a word differing from a
repeated word in at most the bit `i₀`. -/
theorem exists_of_repWt_le_one : ∀ s : Fin 6 → F2, repWt s ≤ 1 →
    ∃ i₀ : Fin 7, ∀ i : Fin 6, i.succ ≠ i₀ → s i = if i₀ = 0 then 1 else 0 := by
  decide

/-- **A word of syndrome weight at most one agrees with its majority outside one bit.** -/
theorem exists_eq_maj7_of_repWt_le_one {d : Fin 7 → F2} (h : repWt (syn7 d) ≤ 1) :
    ∃ i₀, ∀ i, i ≠ i₀ → d i = maj7 d := by
  obtain ⟨i₀, hi₀⟩ := exists_of_repWt_le_one _ h
  have key : ∀ i, i ≠ i₀ → d i = d 0 + if i₀ = 0 then 1 else 0 := by
    intro i hi
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [ite_eq_right (Ne.symm hi), add_zero]
    · have hj : d j.succ + d 0 = _ := hi₀ j hi
      rw [← hj, add_comm (d j.succ), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  exact ⟨i₀, fun i hi => (key i hi).trans (maj7_eq_of_ne key).symm⟩

/-- **A word of syndrome weight at most `m ≤ 1` agrees with its majority outside at most `m`
bits.** -/
theorem exists_bad_of_repWt {d : Fin 7 → F2} {m : ℕ} (hm : m ≤ 1) (h : repWt (syn7 d) ≤ m) :
    ∃ Fd : Finset (Fin 7), Fd.card ≤ m ∧ ∀ i, i ∉ Fd → d i = maj7 d := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · have h0 := eq_of_repWt_syn7 h
    have hm : maj7 d = d 0 := by
      rw [show d = fun _ => d 0 from funext h0, maj7_const]
    exact ⟨∅, le_rfl, fun i _ => (h0 i).trans hm.symm⟩
  · obtain ⟨i₀, hi₀⟩ := exists_eq_maj7_of_repWt_le_one h
    exact ⟨{i₀}, (Finset.card_singleton i₀).le, fun i hi => hi₀ i (by simpa using hi)⟩

/-- **A word agreeing with a repeated bit `c` outside at most one bit** has syndrome weight at
most the number of exceptions, and majority `c`. -/
theorem repWt_maj7_of_agree {d : Fin 7 → F2} {c : F2} {Fo : Finset (Fin 7)} (hFo : Fo.card ≤ 1)
    (h : ∀ i, i ∉ Fo → d i = c) : repWt (syn7 d) ≤ Fo.card ∧ maj7 d = c := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hFo with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    have hd : d = fun _ => c := funext fun i => h i (Finset.notMem_empty i)
    subst hd
    exact ⟨(repWt_syn7_const c).le, maj7_const c⟩
  · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.1 h1
    have h' : ∀ i, i ≠ j₀ → d i = c := fun i hi => h i (by simpa using hi)
    exact ⟨(repWt_syn7_le_one h').trans (by simp), maj7_eq_of_ne h'⟩

/-! ### Columns of a transversal gadget on bits -/

section Columns

variable {W : Type} [DecidableEq W]

/-- **The copy `i` of the bits**: the data wire `i` of the block of every wire. -/
def cpy (y : W × ECQ2 → F2) (i : Fin 7) : W → F2 := fun w => y (w, dW i)

/-- A change of the wires of a column leaves the other copies unchanged. -/
theorem cpy_eq_of_off {k : WLoc (W × ECQ2)} {j : Fin 7} (hk : ∀ x ∈ k.supp, x.2 = dW j)
    {y z : W × ECQ2 → F2} (h : ∀ x, x ∉ k.supp → z x = y x) {i : Fin 7} (hij : i ≠ j) :
    cpy z i = cpy y i :=
  funext fun w => h (w, dW i) fun hw => hij (dW_inj.1 (hk _ hw))

/-- **The runs of columns**: if the location `g i` acts on the column `i` and its ideal
transitions apply `π` to the copy `i`, then a run of the columns of `L` with `b` faults applies
`π` to every copy of `L` outside at most `b` copies, and leaves the copies outside `L`
unchanged. -/
theorem sem_map_cols [Fintype W] {π : (W → F2) → W → F2} (g : Fin 7 → WLoc (W × ECQ2))
    (hsupp : ∀ i, ∀ x ∈ (g i).supp, x.2 = dW i)
    (hstep : ∀ i a y y', (g i).fam.op a y' y ≠ 0 → cpy y' i = π (cpy y i)) :
    ∀ L : List (Fin 7), L.Nodup → ∀ {b : ℕ} {y y' : W × ECQ2 → F2}, Sem (L.map g) b y y' →
      ∃ Fb : Finset (Fin 7), Fb.card ≤ b ∧ (∀ i ∈ L, i ∉ Fb → cpy y' i = π (cpy y i)) ∧
        ∀ i, i ∉ L → cpy y' i = cpy y i
  | [], _, b, y, y', h => by
    have hy : y' = y := h
    subst hy
    exact ⟨∅, Nat.zero_le _, fun i hi => absurd hi List.not_mem_nil, fun _ _ => rfl⟩
  | j :: L, hnd, b, y, y'', h => by
    obtain ⟨hjL, hnd⟩ := List.nodup_cons.1 hnd
    rcases h with ⟨z, ⟨a, ha⟩, h⟩ | ⟨c, rfl, z, hz, h⟩
    · have hz1 := hstep j a y z ha
      have hz2 : ∀ i, i ≠ j → cpy z i = cpy y i := fun i hij =>
        cpy_eq_of_off (hsupp j) (fun x hx => WLoc.apply_off_supp _ a ha hx) hij
      obtain ⟨Fb, hFb, h1, h2⟩ := sem_map_cols g hsupp hstep L hnd h
      refine ⟨Fb, hFb, fun i hi hiF => ?_, fun i hi => ?_⟩
      · rcases List.mem_cons.1 hi with rfl | hi
        · rw [h2 i hjL, hz1]
        · rw [h1 i hi hiF, hz2 i fun e => hjL (e ▸ hi)]
      · rw [h2 i fun h' => hi (List.mem_cons_of_mem _ h'),
          hz2 i fun e => hi (e ▸ List.mem_cons_self)]
    · obtain ⟨Fb, hFb, h1, h2⟩ := sem_map_cols g hsupp hstep L hnd h
      have hz2 : ∀ i, i ≠ j → cpy z i = cpy y i := fun i hij => cpy_eq_of_off (hsupp j) hz hij
      refine ⟨insert j Fb, (Finset.card_insert_le _ _).trans (by omega), fun i hi hiF => ?_,
        fun i hi => ?_⟩
      · have hij : i ≠ j := fun e => hiF (e ▸ Finset.mem_insert_self _ _)
        rcases List.mem_cons.1 hi with rfl | hi
        · exact absurd rfl hij
        · rw [h1 i hi fun h' => hiF (Finset.mem_insert_of_mem h'), hz2 i hij]
      · rw [h2 i fun h' => hi (List.mem_cons_of_mem _ h'),
          hz2 i fun e => hi (e ▸ List.mem_cons_self)]

omit [DecidableEq W] in
/-- **The words of the blocks after a run of the columns**: if every column applies `π` to its
copy outside at most `b ≤ s` copies, and every input word of a block of `T` is within `r w` of
a repeated bit with `∑ r + s ≤ 1`, then every output word of a block of `T` is within
`∑ r + s` of a repeated bit, and its majority is the image under `π` of the input majorities. -/
theorem word_of_cols {T : Finset W} {π : (W → F2) → W → F2}
    (hπon : ∀ x x', (∀ w ∈ T, x w = x' w) → ∀ w ∈ T, π x w = π x' w)
    {y y' : W × ECQ2 → F2} {b s : ℕ} (hbs : b ≤ s)
    (hcol : ∃ Fb : Finset (Fin 7), Fb.card ≤ b ∧ ∀ i, i ∉ Fb → cpy y' i = π (cpy y i))
    (r : W → ℕ) (hr : ∑ w ∈ T, r w + s ≤ 1)
    (hin : ∀ w ∈ T, repWt (syn7 fun i => y (w, dW i)) ≤ r w) :
    (∀ w ∈ T, repWt (syn7 fun i => y' (w, dW i)) ≤ ∑ w ∈ T, r w + s) ∧
      ∀ w ∈ T, maj7 (fun i => y' (w, dW i)) = π (fun v => maj7 fun i => y (v, dW i)) w := by
  obtain ⟨Fb, hFb, hcol⟩ := hcol
  have hrw : ∀ w ∈ T, r w ≤ 1 := fun w hw =>
    (Finset.single_le_sum (fun v _ => Nat.zero_le (r v)) hw).trans (by omega)
  have hbad : ∀ w, ∃ Fw : Finset (Fin 7), w ∈ T →
      Fw.card ≤ r w ∧ ∀ i, i ∉ Fw → y (w, dW i) = maj7 fun i => y (w, dW i) := by
    intro w
    by_cases hw : w ∈ T
    · obtain ⟨Fw, h1, h2⟩ := exists_bad_of_repWt (hrw w hw) (hin w hw)
      exact ⟨Fw, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hw⟩
  choose Fi hFi using hbad
  set Fo := T.biUnion Fi ∪ Fb
  have hFo : Fo.card ≤ ∑ w ∈ T, r w + s :=
    (Finset.card_union_le _ _).trans (add_le_add (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun w hw => (hFi w hw).1)) (hFb.trans hbs))
  have hout : ∀ w ∈ T, ∀ i, i ∉ Fo →
      y' (w, dW i) = π (fun v => maj7 fun i => y (v, dW i)) w := by
    intro w hw i hi
    have hiF : i ∉ Fb := fun h => hi (Finset.mem_union_right _ h)
    have hiT : ∀ v ∈ T, i ∉ Fi v := fun v hv h =>
      hi (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨v, hv, h⟩))
    change cpy y' i w = _
    rw [hcol i hiF]
    exact hπon _ _ (fun v hv => (hFi v hv).2 i (hiT v hv)) w hw
  have hFo1 : Fo.card ≤ 1 := hFo.trans hr
  exact ⟨fun w hw => (repWt_maj7_of_agree hFo1 (hout w hw)).1.trans hFo,
    fun w hw => (repWt_maj7_of_agree hFo1 (hout w hw)).2⟩

end Columns

/-! ### The gadget of a location as a run -/

section Chain

variable {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] in
/-- The locations of the gadget of a location act on the blocks of its wires. -/
theorem gad_supp_subset (k : WLoc W) (l : ℕ) :
    ((mfGad W).gad k l).supp ⊆ k.supp ×ˢ univ := by
  change ((gadL k).getD l (WLoc.idle ∅)).supp ⊆ _
  rcases getD_mem_or (gadL k) l (WLoc.idle ∅) with h | h
  · exact supp_subset_of_mem_gadL h
  · rw [h]
    exact Finset.empty_subset _

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The gadget of a location acts, grouped by block, on the blocks of the location.** -/
theorem isSupportedOn_gOp_gad (k : WLoc W) (f : ℕ → KFam ((W × ECQ2 → F2) × (W × ECQ2 → Eb)))
    (a0 N : ℕ) (hloc : ∀ l ≤ N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).gad k l).supp)
    (p : (KFam.chain f a0 (N + 1)).idx) :
    Matrix.IsSupportedOn (X := fun _ : W => (ECQ2 → F2) × (ECQ2 → Eb))
      (CompiledEC.gOp ((KFam.chain f a0 (N + 1)).op p)) k.supp :=
  CompiledEC.isSupportedOn_gOp (T := k.supp ×ˢ univ)
    (DepthOne.isBlockLocal_chain f a0 (N + 1)
      (fun i hi x => Matrix.IsSupportedOn.mono (hloc i (by omega) x) (gad_supp_subset k i))
      _ le_rfl p)
    fun x hx => (Finset.mem_product.1 hx).1

/-- **A nonzero entry of the chain of a gadget is a run of the gadget**, with at most as many
faults as faulty locations. -/
theorem sem_of_gad_chain (k : WLoc W) (N : ℕ) (hk : (gadL k).length ≤ N + 1)
    (f : ℕ → KFam ((W × ECQ2 → F2) × (W × ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ)
    (hloc : ∀ l ≤ N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).gad k l).supp)
    (hid : ∀ l ≤ N, l ∉ F → KFam.CohIdealOn ((mfGad W).gad k l).fam (f (a0 + l)))
    (p : (KFam.chain f a0 (N + 1)).idx) {y y' : W × ECQ2 → F2} {e e' : W × ECQ2 → Eb}
    (h : (KFam.chain f a0 (N + 1)).op p (y', e') (y, e) ≠ 0) :
    ∃ b ≤ F.card, Sem (gadL k) b y y' := by
  set Ls := gadL k ++ List.replicate (N + 1 - (gadL k).length) (WLoc.idle ∅)
  have hlen : Ls.length = N + 1 := by
    simp only [Ls, List.length_append, List.length_replicate]
    omega
  have hget : ∀ l (hl : l < Ls.length), Ls[l] = (mfGad W).gad k l := by
    intro l hl
    change Ls[l] = (gadL k).getD l (WLoc.idle ∅)
    by_cases hl' : l < (gadL k).length
    · rw [List.getElem_append_left hl', List.getD_eq_getElem _ _ hl']
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        List.getD_eq_default _ _ (by omega)]
  have hs := sem_of_chain Ls f a0 F
    (fun l hl x => by rw [hget l hl]; exact hloc l (by omega) x)
    (fun l hl hlF => by rw [hget l hl]; exact hid l (by omega) hlF) _ hlen.ge p y y' e e' h
  rw [List.take_of_length_le hlen.le] at hs
  obtain ⟨b₁, b₂, hb, z, h₁, h₂⟩ := sem_append hs
  have hz : y' = z := funext fun w => sem_frame h₂ w fun k hk => by
    rw [List.eq_of_mem_replicate hk]
    exact Finset.notMem_empty w
  subst hz
  exact ⟨b₁, (Nat.le_add_right b₁ b₂).trans (hb ▸ Finset.card_filter_le _ _), h₁⟩

end Chain

/-! ### Decoded coordinates of blocks of bits -/

section Decoded

open BlockCode

/-- **The filters of several blocks, each diagonal in decoded coordinates, are diagonal.** -/
theorem one_kronecker_fFilt_eq_diagonal {B Y Lb Rb : Type} [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Q : B → BlockCode Y Lb Rb) (S : Finset B) (P : B → ℕ → Lb × Rb → Prop)
    [∀ b m x, Decidable (P b m x)]
    (hP : ∀ b ∈ S, ∀ m, (1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt m =
      diagonal fun x => if P b m x then 1 else 0) (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r =
      diagonal fun u => if ∀ b ∈ S, P b (r b) (u.1 b, u.2 b) then 1 else 0 := by
  rw [one_kronecker_fFilt]
  have hd : ∀ b, (1 : Matrix Lb Lb ℂ) ⊗ₖ (if b ∈ S then (Q b).filt (r b) else 1) =
      diagonal fun x => if b ∈ S → P b (r b) x then 1 else 0 := by
    intro b
    by_cases hb : b ∈ S
    · simp only [hb, ↓reduceIte, true_imp_iff]
      exact hP b hb (r b)
    · simp only [hb, ↓reduceIte, false_imp_iff, one_kronecker_one, diagonal_one]
  simp only [hd]
  ext u u'
  simp only [submatrix_apply, piKron_apply, diagonal_apply]
  by_cases huu : u = u'
  · subst huu
    simp only [↓reduceIte]
    rw [Fintype.prod_boole]
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  · rw [ite_eq_right huu]
    have : ∃ b, (Equiv.arrowProdEquivProdArrow B (fun _ => Lb) (fun _ => Rb)).symm u b ≠
        (Equiv.arrowProdEquivProdArrow B (fun _ => Lb) (fun _ => Rb)).symm u' b := by
      by_contra hc
      push Not at hc
      exact huu ((Equiv.arrowProdEquivProdArrow B _ _).symm.injective (funext hc))
    obtain ⟨b, hb⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

/-- A nonzero entry of the decoder of several blocks has nonzero entries block by block. -/
theorem fDec_apply_ne_zero {B Y Lb Rb : Type} [Fintype B] [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    {Q : B → BlockCode Y Lb Rb} {u : (B → Lb) × (B → Rb)} {z : B → Y} (h : fDec Q u z ≠ 0)
    (b : B) : (Q b).D (u.1 b, u.2 b) (z b) ≠ 0 := by
  have e : fDec Q u z = ∏ c, (Q c).D (u.1 c, u.2 c) (z c) := rfl
  rw [e] at h
  exact Finset.prod_ne_zero_iff.1 h b (Finset.mem_univ b)

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **An operator on blocks that moves the logical values by `π`, acting on the blocks of `T`,
is a sum over the values of `T` of the gate `π` reading them, times operators on the
syndromes.** -/
theorem exists_eq_sum_permM_projOn {R : Type} {T : Finset W} {π : (W → F2) → W → F2}
    (hπoff : ∀ x w, w ∉ T → π x w = x w)
    (hπon : ∀ x x', (∀ w ∈ T, x w = x' w) → ∀ w ∈ T, π x w = π x' w)
    {M : Matrix ((W → F2) × (W → R)) ((W → F2) × (W → R)) ℂ} (hM : IsBlockLocal M T)
    (hz : ∀ u' u, u'.1 ≠ π u.1 → M u' u = 0) :
    ∃ A : Lab T → Matrix (W → R) (W → R) ℂ,
      M = ∑ s, (DepthOne.permM π * projOn T s) ⊗ₖ A s := by
  refine ⟨fun s => Matrix.of fun ρ' ρ => M (π s.val, ρ') (s.val, ρ), ?_⟩
  ext ⟨x', ρ'⟩ ⟨x, ρ⟩
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply, of_apply, projOn, mul_diagonal, DepthOne.permM_apply]
  rw [Finset.sum_eq_single (labOf T x) (fun s _ hs => by rw [ite_eq_right (Ne.symm hs)]; simp)
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]
  by_cases hx : x' = π x
  · subst hx
    rw [ite_eq_left rfl, one_mul]
    set x₀ := (labOf T x).val
    have hx₀ : ∀ w ∈ T, x w = x₀ w := fun w hw => (ite_eq_left hw).symm
    exact hM.apply_eq (σ := fun w => (π x w, ρ' w)) (τ := fun w => (x w, ρ w))
      (σ' := fun w => (π x₀ w, ρ' w)) (τ' := fun w => (x₀ w, ρ w))
      (fun v hv => by rw [hπon x x₀ hx₀ v hv]) (fun v hv => by rw [hx₀ v hv])
      fun v hv => by rw [hπoff x v hv, hπoff x₀ v hv]; simp
  · rw [ite_eq_right hx, zero_mul]
    exact hz (x', ρ') (x, ρ) hx

variable {bit : W → Bool} {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e : W × ECQ2 → Eb)

omit [Fintype W] [DecidableEq W] in
/-- The code of a block of a bit with environments. -/
theorem codeE_of_bit {w : W} (h : bit w = true) :
    mfCode.codeE bit e w = (mfCode.code true).envExt (ECQ2 → Eb) fun x => e (w, x) := by
  simp only [WCode.codeE, h]

/-- **A gadget on blocks of bits is correct up to the labels** when the nonzero entries of its
operator move the words of the blocks as a gate `π` on the logical values: every output word
within `∑ r + s` of a repeated bit, its majority the image under `π` of the input
majorities. -/
theorem isGaCoh_bits {T : Finset W} (hT : ∀ w ∈ T, bit w = true) {G : KFam (W → F2)}
    {π : (W → F2) → W → F2} (hπoff : ∀ x w, w ∉ T → π x w = x w)
    (hπon : ∀ x x', (∀ w ∈ T, x w = x' w) → ∀ w ∈ T, π x w = π x' w)
    (hG : ∀ s : Lab T, DepthOne.permM π * projOn T s ∈ Submodule.span ℂ (Set.range G.op))
    {Op : Matrix (W → (ECQ2 → F2) × (ECQ2 → Eb)) (W → (ECQ2 → F2) × (ECQ2 → Eb)) ℂ} {s : ℕ}
    (hsupp : Matrix.IsSupportedOn (X := fun _ : W => (ECQ2 → F2) × (ECQ2 → Eb)) Op T)
    (hrun : ∀ z z', Op z z' ≠ 0 → ∀ r : W → ℕ, ∑ w ∈ T, r w + s ≤ 1 →
      (∀ w ∈ T, repWt (syn7 (dat (z' w).1)) ≤ r w) →
      (∀ w ∈ T, repWt (syn7 (dat (z w).1)) ≤ ∑ w ∈ T, r w + s) ∧
        ∀ w ∈ T, maj7 (dat (z w).1) = π (fun v => maj7 (dat (z' v).1)) w) :
    IsGaCoh (mfCode.codeE bit e) 1 T G Op s := by
  let : DecidableEq ((W → F2) × (W → MRb × (ECQ2 → Eb))) := instDecidableEqProd
  set Q := mfCode.codeE bit e
  set X := fDec Q * Op * (fDec Q)ᴴ with hXdef
  have hX : IsBlockLocal X T := isBlockLocal_fDec_conj Q hsupp
  have hfilt := one_kronecker_fFilt_eq_diagonal Q T
    (fun _ m x => repWt (synE.symm x.2.1.1) ≤ m) fun b hb m => by
      rw [show Q b = _ from codeE_of_bit e (hT b hb)]
      exact one_kronecker_filt_ecB _ m
  have hent : ∀ u' u, X u' u ≠ 0 → ∃ z z', Op z z' ≠ 0 ∧
      (∀ w ∈ T, u'.1 w = maj7 (dat (z w).1) ∧ synE.symm (u'.2 w).1.1 = syn7 (dat (z w).1)) ∧
      ∀ w ∈ T, u.1 w = maj7 (dat (z' w).1) ∧ synE.symm (u.2 w).1.1 = syn7 (dat (z' w).1) := by
    intro u' u h
    obtain ⟨z, z', h1, h2, h3⟩ := exists_of_mul_conjTranspose_ne_zero h
    refine ⟨z, z', h2, fun w hw => ?_, fun w hw => ?_⟩
    · have h1' := fDec_apply_ne_zero h1 w
      rw [show Q w = _ from codeE_of_bit e (hT w hw)] at h1'
      exact decode_of_ne_zero _ h1'
    · have h3' := fDec_apply_ne_zero h3 w
      rw [show Q w = _ from codeE_of_bit e (hT w hw)] at h3'
      exact decode_of_ne_zero _ h3'
  have hoff : ∀ u' u, X u' u ≠ 0 → ∀ w, w ∉ T → u'.1 w = u.1 w := by
    intro u' u h w hw
    by_contra hne
    exact h (hX.1 (fun b => (u'.1 b, u'.2 b)) (fun b => (u.1 b, u.2 b))
      ⟨w, hw, fun e => hne (congrArg Prod.fst e)⟩)
  set G₀ : KFam (W → F2) := ⟨Lab T, fun s => DepthOne.permM π * projOn T s⟩
  suffices h : IsGaCoh Q 1 T G₀ Op s from h.of_spanLE hG
  refine ⟨hsupp, fun r hr => ?_, fun r hr => ?_⟩
  · -- the gadget propagation property
    rw [hfilt, hfilt]
    ext u' u
    rw [mul_diagonal, diagonal_mul, mul_diagonal, ← hXdef]
    by_cases h0 : X u' u = 0
    · simp [h0]
    by_cases hu : ∀ b ∈ T, repWt (synE.symm (u.2 b).1.1) ≤ r b
    · obtain ⟨z, z', hz, hz1, hz2⟩ := hent u' u h0
      have hout := (hrun z z' hz r hr fun w hw => (hz2 w hw).2 ▸ hu w hw).1
      rw [ite_eq_left fun b hb => (hz1 b hb).2 ▸ hout b hb, one_mul]
    · simp [hu]
  · -- the gadget correctness property up to the labels
    have hM : IsBlockLocal (X * ((1 : Matrix (W → F2) (W → F2) ℂ) ⊗ₖ fFilt Q T r)) T :=
      hX.mul (isBlockLocal_kronecker (Matrix.isSupportedOn_one T) (fFilt_supp Q T r))
    refine exists_eq_sum_permM_projOn hπoff hπon hM fun u' u hne => ?_
    rw [hfilt, mul_diagonal]
    by_contra h0
    have hX0 := left_ne_zero_of_mul h0
    have hu : ∀ b ∈ T, repWt (synE.symm (u.2 b).1.1) ≤ r b := by
      by_contra hc
      exact right_ne_zero_of_mul h0 (ite_eq_right hc)
    obtain ⟨z, z', hz, hz1, hz2⟩ := hent u' u hX0
    have hmaj := (hrun z z' hz r (by omega) fun w hw => (hz2 w hw).2 ▸ hu w hw).2
    refine hne (funext fun w => ?_)
    by_cases hw : w ∈ T
    · rw [(hz1 w hw).1, hmaj w hw]
      exact hπon _ _ (fun v hv => ((hz2 v hv).1).symm) w hw
    · rw [hoff u' u hX0 w hw, hπoff _ w hw]

end Decoded

/-! ### Gadget properties for families of codes -/

section Families

open BlockCode EnvCode EnvSlice

variable {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Lb]
  [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]

/-- **Decoding an operator on the blocks of `S` sees only the codes of the blocks of `S`.** -/
theorem fDec_conj_congr {Q Q' : B → BlockCode Y Lb Rb} {S : Finset B}
    (hQ : ∀ b ∈ S, Q b = Q' b) {op : Matrix (B → Y) (B → Y) ℂ}
    (hop : Matrix.IsSupportedOn (X := fun _ : B => Y) op S) :
    fDec Q * op * (fDec Q)ᴴ = fDec Q' * op * (fDec Q')ᴴ := by
  obtain ⟨K, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.1 hop
  rw [fDec_conj, fDec_conj, piKron_D_placeOn_conj, piKron_D_placeOn_conj]
  have h : (fun c : {c // c ∈ S} => (Q c.val).D) = fun c => (Q' c.val).D :=
    funext fun c => by rw [hQ c.val c.property]
  rw [h]

/-- **The filters of the blocks of `S` see only the codes of the blocks of `S`.** -/
theorem fFilt_congr {Q Q' : B → BlockCode Y Lb Rb} {S : Finset B}
    (hQ : ∀ b ∈ S, Q b = Q' b) (r : B → ℕ) : fFilt Q S r = fFilt Q' S r := by
  unfold fFilt
  congr 1
  funext b
  split_ifs with hb
  · rw [hQ b hb]
  · rfl

/-- **A gadget correct up to the labels stays so when the codes change off its blocks.** -/
theorem isGaCoh_congr_codes {Q Q' : B → BlockCode Y Lb Rb} {t : ℕ} {S : Finset B}
    {G : KFam (B → Lb)} {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : IsGaCoh Q' t S G op s)
    (hQ : ∀ b ∈ S, Q b = Q' b) : IsGaCoh Q t S G op s := by
  have hD := fDec_conj_congr hQ h.supp
  refine ⟨h.supp, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hD, fFilt_congr hQ, fFilt_congr hQ]
    exact h.gpp r hr
  · rw [hD, fFilt_congr hQ]
    exact h.gcp r hr

/-- **Gadget properties for codes read through bijections of the registers**: if every code
`Q b` is the code `Q₀ b` with its physical register relabelled by `β` and its syndrome register
by `α`, the gadget properties for the codes `Q₀ b` give those for the codes `Q b`. -/
theorem isGaCoh_of_reindex {Y₀ R₀ : Type} [Fintype Y₀] [DecidableEq Y₀] [Fintype R₀]
    [DecidableEq R₀] {Q₀ : B → BlockCode Y₀ Lb R₀} {Q : B → BlockCode Y Lb Rb} (β : Y₀ ≃ Y)
    (α : Rb ≃ R₀) (hD : ∀ b, (Q b).D = (Q₀ b).D.submatrix (Prod.map id α) β.symm)
    (hF : ∀ b r, (Q b).filt r = ((Q₀ b).filt r).submatrix α α) {t : ℕ} {S : Finset B}
    {G : KFam (B → Lb)} {op : Matrix (B → Y) (B → Y) ℂ} {s : ℕ}
    (h : IsGaCoh Q₀ t S G
      (op.submatrix (Equiv.piCongrRight fun _ => β) (Equiv.piCongrRight fun _ => β)) s) :
    IsGaCoh Q t S G op s := by
  set E : (B → Lb) × (B → Rb) ≃ (B → Lb) × (B → R₀) :=
    Equiv.prodCongr (Equiv.refl _) (Equiv.piCongrRight fun _ => α)
  set Fb : (B → Y₀) ≃ (B → Y) := Equiv.piCongrRight fun _ => β
  have hdec : fDec Q = (fDec Q₀).submatrix E Fb.symm := by
    ext ⟨x, ρ⟩ τ
    simp only [fDec, submatrix_apply, piKron_apply, hD]
    rfl
  have hconj : fDec Q * op * (fDec Q)ᴴ =
      (fDec Q₀ * op.submatrix Fb Fb * (fDec Q₀)ᴴ).submatrix E E := by
    have hop : op = (op.submatrix Fb Fb).submatrix Fb.symm Fb.symm := by
      rw [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
    rw [hdec, conjTranspose_submatrix]
    conv_lhs => rw [hop]
    rw [submatrix_mul_equiv, submatrix_mul_equiv]
  have hfilt : ∀ r, (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r =
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q₀ S r).submatrix E E := by
    intro r
    ext ⟨x, ρ⟩ ⟨x', ρ'⟩
    simp only [kroneckerMap_apply, submatrix_apply, fFilt, piKron_apply]
    refine congrArg _ (Finset.prod_congr rfl fun b _ => ?_)
    split_ifs with hb
    · rw [hF]
      rfl
    · simp [E, Matrix.one_apply, α.injective.eq_iff]
  refine ⟨?_, fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := CompiledEC.isSupportedOn_submatrix_piCongr h.supp β.symm
    convert h1 using 1
    ext σ τ
    exact congrArg₂ op (funext fun b => (β.apply_symm_apply (σ b)).symm)
      (funext fun b => (β.apply_symm_apply (τ b)).symm)
  · rw [hconj, hfilt, hfilt]
    simp only [submatrix_mul_equiv]
    rw [h.gpp r hr]
  · obtain ⟨A, hA⟩ := h.gcp r hr
    refine ⟨fun g => (A g).submatrix (Equiv.piCongrRight fun _ => α)
      (Equiv.piCongrRight fun _ => α), ?_⟩
    rw [hconj, hfilt, submatrix_mul_equiv, hA]
    ext ⟨x, ρ⟩ ⟨x', ρ'⟩
    simp only [submatrix_apply, Matrix.sum_apply, kroneckerMap_apply]
    rfl

variable {E : Type} [Fintype E] [DecidableEq E]

omit [DecidableEq B] in
/-- **The decoder of blocks with environments carried in the syndromes** is the decoder of the
blocks without environments times the identity on the environments. -/
theorem fDec_envExt (Q : B → BlockCode Y Lb Rb) (e₀ : E) :
    fDec (fun b => (Q b).envExt E e₀) = (fDec Q ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)).submatrix
      (eD B E Lb Rb) (eP B Y E) := by
  ext ⟨x, q⟩ f
  change ∏ b, ((Q b).D ⊗ₖ (1 : Matrix E E ℂ)) ((x b, (q b).1), (q b).2) (f b) = _
  simp only [submatrix_apply, kroneckerMap_apply, one_apply_pi, Finset.prod_mul_distrib]
  rfl

/-- The filters of blocks with environments carried in the syndromes. -/
theorem one_kronecker_fFilt_envExt (Q : B → BlockCode Y Lb Rb) (e₀ : E) (S : Finset B)
    (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt (fun b => (Q b).envExt E e₀) S r =
      (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) ⊗ₖ
        (1 : Matrix (B → E) (B → E) ℂ)).submatrix (eD B E Lb Rb) (eD B E Lb Rb) := by
  ext ⟨x, q⟩ ⟨x', q'⟩
  have hf : ∀ b, (if b ∈ S then ((Q b).envExt E e₀).filt (r b) else 1) =
      (if b ∈ S then (Q b).filt (r b) else 1) ⊗ₖ (1 : Matrix E E ℂ) := by
    intro b
    split_ifs
    · rfl
    · rw [one_kronecker_one]
  simp only [fFilt, submatrix_apply, kroneckerMap_apply, piKron_apply, hf, one_apply_pi,
    Finset.prod_mul_distrib]
  simp only [Equiv.coe_trans, Function.comp_apply, Equiv.prodCongr_apply, Equiv.coe_refl,
    Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply]
  rw [mul_assoc]
  rfl

/-- **Conjugation by the decoder of blocks with environments**, in regrouped coordinates. -/
theorem conj_fDec_envExt (Q : B → BlockCode Y Lb Rb) (e₀ : E)
    (op : Matrix (B → Y × E) (B → Y × E) ℂ) :
    fDec (fun b => (Q b).envExt E e₀) * op * (fDec (fun b => (Q b).envExt E e₀))ᴴ =
      ((fDec Q ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) *
          op.submatrix (eP B Y E).symm (eP B Y E).symm *
          ((fDec Q)ᴴ ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ))).submatrix
        (eD B E Lb Rb) (eD B E Lb Rb) := by
  have hop : op = (op.submatrix (eP B Y E).symm (eP B Y E).symm).submatrix (eP B Y E)
      (eP B Y E) := by
    simp [submatrix_submatrix]
  rw [fDec_envExt, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
  conv_lhs => rw [hop]
  rw [submatrix_mul_equiv, submatrix_mul_equiv]

/-- **Gadget properties up to the labels for blocks with environments** (Theorem 10.1 for
several codes): an operator supported on `S` all of whose environment slices are correct up to
the labels for the codes `Q b` is correct up to the labels for the codes with environments. -/
theorem isGaCoh_envExt_of_slices {Q : B → BlockCode Y Lb Rb} (e₀ : E) {t : ℕ} {S : Finset B}
    {G : KFam (B → Lb)} {op : Matrix (B → Y × E) (B → Y × E) ℂ} {s : ℕ}
    (hsupp : Matrix.IsSupportedOn (X := fun _ : B => Y × E) op S)
    (h : ∀ u u' : B → E,
      IsGaCoh Q t S G (esl u u' (op.submatrix (eP B Y E).symm (eP B Y E).symm)) s) :
    IsGaCoh (fun b => (Q b).envExt E e₀) t S G op s := by
  have hX : ∀ (u u' : B → E) (C : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ),
      esl u u' ((fDec Q ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) *
        op.submatrix (eP B Y E).symm (eP B Y E).symm *
        ((fDec Q)ᴴ ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)) * (C ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ))) =
        fDec Q * esl u u' (op.submatrix (eP B Y E).symm (eP B Y E).symm) * (fDec Q)ᴴ * C := by
    intro u u' C
    simp only [esl_mul_kron_one, esl_kron_one_mul]
  refine ⟨hsupp, fun r hr => ?_, fun r hr => ?_⟩
  · rw [conj_fDec_envExt, one_kronecker_fFilt_envExt, one_kronecker_fFilt_envExt,
      submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv]
    congr 1
    refine esl_ext fun u u' => ?_
    rw [hX]
    simp only [esl_mul_kron_one, esl_kron_one_mul]
    exact (h u u').gpp r hr
  · have hA : ∀ u u' : B → E, ∃ A : G.idx → Matrix (B → Rb) (B → Rb) ℂ,
        fDec Q * esl u u' (op.submatrix (eP B Y E).symm (eP B Y E).symm) * (fDec Q)ᴴ *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) = ∑ g, G.op g ⊗ₖ A g :=
      fun u u' => (h u u').gcp r hr
    choose A hA using hA
    refine ⟨fun g => Matrix.of fun q q' => A (fun b => (q b).2) (fun b => (q' b).2) g
      (fun b => (q b).1) (fun b => (q' b).1), ?_⟩
    rw [conj_fDec_envExt, one_kronecker_fFilt_envExt, submatrix_mul_equiv]
    ext ⟨x, q⟩ ⟨x', q'⟩
    have h1 := congrFun (congrFun (hA (fun b => (q b).2) (fun b => (q' b).2))
      (x, fun b => (q b).1)) (x', fun b => (q' b).1)
    rw [← hX] at h1
    refine h1.trans ?_
    simp only [Matrix.sum_apply, kroneckerMap_apply, of_apply]

end Families

/-! ### Transversal controlled Pauli gadgets in decoded coordinates -/

section CPauli

/-- The Pauli gate `X^a Z^b` of a wire is the Pauli matrix of the memory. -/
theorem pauli1_eq_pauliM (a b : F2) : pauli1 a b = MemEC.pauliM a b := by
  ext x y
  have hc : ∀ c : F2, c = 0 ∨ c = 1 := by decide
  have h01 : (0 : F2) ≠ 1 := by decide
  have h1 : (1 : F2).val = 1 := rfl
  simp only [pauli1, MemEC.pauliM, of_apply]
  rcases hc b with rfl | rfl <;> rcases hc y with rfl | rfl <;> simp [h01, h1]

/-- **A sum over the configurations of blocks, with weights forcing every block but `q` to the
configuration `φ`**, is a sum over the configurations of the block `q`. -/
theorem sum_prod_update {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
    (q : B) (φ : B → Y) (g : B → Y → ℂ)
    (hg : ∀ w, w ≠ q → ∀ y, g w y = if y = φ w then 1 else 0) (F : (B → Y) → ℂ) :
    ∑ z : B → Y, (∏ w, g w (z w)) * F z = ∑ y, g q y * F (Function.update φ q y) := by
  have h1 : ∀ z : B → Y, (∏ w, g w (z w)) * F z =
      if z = Function.update φ q (z q) then g q (z q) * F z else 0 := by
    intro z
    rw [← Finset.mul_prod_erase univ _ (mem_univ q)]
    split_ifs with hz
    · have h : ∏ w ∈ univ.erase q, g w (z w) = 1 := Finset.prod_eq_one fun w hw => by
        have hw' : z w = φ w := by
          rw [congrFun hz w, Function.update_of_ne (ne_of_mem_erase hw)]
        rw [hg w (ne_of_mem_erase hw), ite_eq_left hw']
      rw [h, mul_one]
    · have : ∃ w, w ≠ q ∧ z w ≠ φ w := by
        by_contra hc
        push Not at hc
        refine hz (funext fun w => ?_)
        by_cases hw : w = q
        · subst hw
          rw [Function.update_self]
        · rw [Function.update_of_ne hw]
          exact hc w hw
      obtain ⟨w, hw, hne⟩ := this
      rw [Finset.prod_eq_zero (mem_erase.2 ⟨hw, mem_univ w⟩)
        (by rw [hg w hw, ite_eq_right hne]), mul_zero, zero_mul]
  simp only [h1]
  rw [← Finset.sum_filter]
  have hf : univ.filter (fun z : B → Y => z = Function.update φ q (z q)) =
      univ.image (Function.update φ q) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hz
      exact ⟨z q, hz.symm⟩
    · rintro ⟨y, rfl⟩
      rw [Function.update_self]
  rw [hf, Finset.sum_image fun y _ y' _ h => Function.update_injective φ q h]
  simp only [Function.update_self]

/-- **The decoded entries of an operator on blocks decoded by bijections off the block `q`**:
the entries of the decoded operator of the block `q` between the configurations of the other
blocks given by the decoded registers. -/
theorem fDec_conj_apply {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Q : B → BlockCode Y Lb Rb) (q : B) (φ : B → Lb × Rb → Y)
    (hφ : ∀ w, w ≠ q → ∀ x y, (Q w).D x y = if y = φ w x then 1 else 0)
    (Op : Matrix (B → Y) (B → Y) ℂ) (u' u : (B → Lb) × (B → Rb)) :
    (BlockCode.fDec Q * Op * (BlockCode.fDec Q)ᴴ) u' u =
      ((Q q).D * Matrix.of (fun y' y => Op (Function.update (fun w => φ w (u'.1 w, u'.2 w)) q y')
        (Function.update (fun w => φ w (u.1 w, u.2 w)) q y)) * (Q q).Dᴴ)
        (u'.1 q, u'.2 q) (u.1 q, u.2 q) := by
  have e1 : ∀ x z, BlockCode.fDec Q x z = ∏ w, (Q w).D (x.1 w, x.2 w) (z w) := fun _ _ => rfl
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, e1]
  have inner : ∀ z, ∑ z', (∏ w, (Q w).D (u'.1 w, u'.2 w) (z' w)) * Op z' z =
      ∑ y', (Q q).D (u'.1 q, u'.2 q) y' *
        Op (Function.update (fun w => φ w (u'.1 w, u'.2 w)) q y') z :=
    fun z => sum_prod_update q (fun w => φ w (u'.1 w, u'.2 w))
      (fun w y => (Q w).D (u'.1 w, u'.2 w) y) (fun w hw y => hφ w hw _ y) (fun z' => Op z' z)
  simp only [inner]
  have outer := sum_prod_update q (fun w => φ w (u.1 w, u.2 w))
    (fun w y => star ((Q w).D (u.1 w, u.2 w) y))
    (fun w hw y => by rw [hφ w hw]; split_ifs <;> simp)
    (fun z => ∑ y', (Q q).D (u'.1 q, u'.2 q) y' *
      Op (Function.update (fun w => φ w (u'.1 w, u'.2 w)) q y') z)
  calc _ = ∑ z : B → Y, (∏ w, star ((Q w).D (u.1 w, u.2 w) (z w))) *
        ∑ y', (Q q).D (u'.1 q, u'.2 q) y' *
          Op (Function.update (fun w => φ w (u'.1 w, u'.2 w)) q y') z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [star_prod, mul_comm]
    _ = _ := by
          rw [outer]
          exact Finset.sum_congr rfl fun y _ => mul_comm _ _

/-- The decoder of the repetition code relabels the words. -/
theorem repCode_D_apply (x : F2 × (MemTower.κS → F2)) (d : Fin 7 → F2) :
    repCode.D x d = if d = repEq.symm x then 1 else 0 := by
  change (1 : Matrix (F2 × (MemTower.κS → F2)) (F2 × (MemTower.κS → F2)) ℂ) x (repEq d) = _
  rw [Matrix.one_apply]
  exact if_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) rfl rfl

/-- The filters of the repetition code are diagonal in decoded coordinates. -/
theorem one_kronecker_repCode_filt (m : ℕ) :
    (1 : Matrix F2 F2 ℂ) ⊗ₖ repCode.filt m =
      diagonal fun x => if repWt (synE.symm x.2) ≤ m then 1 else 0 := by
  ext ⟨l, σ⟩ ⟨l', σ'⟩
  simp [repCode, Matrix.one_apply, diagonal_apply]
  split_ifs <;> simp_all

/-- The filters of the Steane code are diagonal in decoded coordinates. -/
theorem one_kronecker_sCodeF_filt (m : ℕ) :
    (1 : Matrix F2 F2 ℂ) ⊗ₖ MemTower.sCodeF.filt m =
      diagonal fun x => if ∃ E : Pauli (Fin 7), E.weight ≤ m ∧
        Pauli.syndrome DepthOne.sFrame.gen E = x.2 then 1 else 0 := by
  ext ⟨l, σ⟩ ⟨l', σ'⟩
  simp [MemTower.sCodeF, Stab.blockCode, Pauli.syndromeFilter, Matrix.one_apply, diagonal_apply]
  split_ifs <;> simp_all

/-- **The gadget properties of the Steane code, with the logical register as `F2`.** -/
theorem isGab_sCodeF {t : ℕ} {U : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    {N : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {s : ℕ} (h : DepthOne.sCode.IsGab t U N s) :
    MemTower.sCodeF.IsGab t (U.submatrix MemTower.eF MemTower.eF) N s := by
  set E : F2 × (MemTower.κS → F2) ≃ (Fin 1 → F2) × (MemTower.κS → F2) :=
    Equiv.prodCongr MemTower.eF (Equiv.refl _)
  have hconj : MemTower.sCodeF.D * N * MemTower.sCodeF.Dᴴ =
      (DepthOne.sCode.D * N * DepthOne.sCode.Dᴴ).submatrix E E := by
    ext x y
    exact MemTower.mul_mul_conjTranspose_submatrix DepthOne.sCode.D N E x y
  have hfilt : ∀ m, (1 : Matrix F2 F2 ℂ) ⊗ₖ MemTower.sCodeF.filt m =
      ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt m).submatrix E E := by
    intro m
    ext ⟨x, σ⟩ ⟨x', σ'⟩
    simp only [kroneckerMap_apply, submatrix_apply, E, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id_eq, Matrix.one_apply, MemTower.eF.injective.eq_iff]
    rfl
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [hconj, hfilt, hfilt, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
      h.prop r hr]
  · obtain ⟨A, hA⟩ := h.correct r hr
    refine ⟨A, ?_⟩
    rw [hconj, hfilt, submatrix_mul_equiv, hA]
    ext ⟨x, σ⟩ ⟨x', σ'⟩
    rfl

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The codes of the data wires of the blocks**: the repetition code on a block of a bit, the
Steane code on a block of a qubit. -/
noncomputable def dCode (bit : W → Bool) (w : W) :
    BlockCode (Fin 7 → F2) F2 (MemTower.κS → F2) :=
  if bit w then repCode else MemTower.sCodeF

/-- The values of the controls `S` read from a column of the wires `insert q S`. -/
def colLab (S : Finset W) (q : W) (σ : {c // c ∈ insert q S} → F2) : Lab S :=
  labOf S fun w => if h : w ∈ insert q S then σ ⟨w, h⟩ else 0

/-- **The column operators of a controlled Pauli gate**: on a column of the wires `insert q S`,
the Pauli `X^{a s} Z^{b s}` on the target `q` controlled by the values `s` of the controls `S`,
with a coefficient `κ s`. -/
noncomputable def ctlMat (S : Finset W) (q : W) (a b : Lab S → F2) (κ : Lab S → ℂ) :
    Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ :=
  Matrix.of fun σ' σ => if ∀ c, c ≠ ⟨q, mem_insert_self q S⟩ → σ' c = σ c then
    κ (colLab S q σ) * pauli1 (a (colLab S q σ)) (b (colLab S q σ))
      (σ' ⟨q, mem_insert_self q S⟩) (σ ⟨q, mem_insert_self q S⟩) else 0

/-- **The partial transversal controlled Pauli gadgets**: transversal operators on the wires
`insert q S` whose columns from `m` on are the identity and whose good columns before `m` are
column operators of the controlled Pauli gate. -/
def ctlPart (S : Finset W) (q : W) (a b : Lab S → F2) (Fs : Finset (Fin 7)) (m : ℕ) :
    Set (Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ) :=
  {M | ∃ Wc : Fin 7 → Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ,
    (∀ i : Fin 7, m ≤ i.val → Wc i = 1) ∧
    (∀ i : Fin 7, i.val < m → i ∉ Fs → ∃ κ, Wc i = ctlMat S q a b κ) ∧
      M = placeOn (X := fun _ => Fin 7 → F2) (insert q S)
        (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)}

/-- A word of the repetition code decoded to `x` has majority `x.1` and syndrome `x.2`. -/
theorem maj7_syn7_repEq_symm (x : F2 × (MemTower.κS → F2)) :
    maj7 (repEq.symm x) = x.1 ∧ syn7 (repEq.symm x) = synE.symm x.2 := by
  have h : ((maj7 (repEq.symm x), synE (syn7 (repEq.symm x))) : F2 × (MemTower.κS → F2)) = x :=
    repEq.apply_symm_apply x
  refine ⟨congrArg Prod.fst h, ?_⟩
  rw [← congrArg Prod.snd h]
  exact (synE.symm_apply_apply _).symm

/-- **The column of an operator on the wires `insert q S` as an operator on the target**,
between the values `z'` and `z` of the controls. -/
def colAt (S : Finset W) (q : W)
    (V : Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ) (z' z : W → F2) :
    Matrix F2 F2 ℂ :=
  Matrix.of fun t' t => V (fun c => if c.val = q then t' else z' c.val)
    (fun c => if c.val = q then t else z c.val)

/-- **A column operator of the controlled Pauli gate as an operator on the target**: the Pauli
read by the input values of the controls, if the controls are unchanged. -/
theorem colAt_ctlMat {S : Finset W} {q : W} (hq : q ∉ S) (a b : Lab S → F2) (κ : Lab S → ℂ)
    (z' z : W → F2) :
    colAt S q (ctlMat S q a b κ) z' z =
      (if ∀ w ∈ S, z' w = z w then κ (labOf S z) else 0) •
        pauli1 (a (labOf S z)) (b (labOf S z)) := by
  have hlab : ∀ t, colLab S q (fun c => if c.val = q then t else z c.val) = labOf S z := by
    intro t
    refine labOf_eq_labOf_iff.2 fun w hw => ?_
    have hwq : w ≠ q := fun h => hq (h ▸ hw)
    simp only [mem_insert_of_mem hw, ↓reduceDIte, hwq, ↓reduceIte]
  have hagree : ∀ t' t, (∀ c : {c // c ∈ insert q S}, c ≠ ⟨q, mem_insert_self q S⟩ →
      (if c.val = q then t' else z' c.val) = if c.val = q then t else z c.val) ↔
      ∀ w ∈ S, z' w = z w := by
    intro t' t
    constructor
    · intro h w hw
      have hwq : w ≠ q := fun h => hq (h ▸ hw)
      have := h ⟨w, mem_insert_of_mem hw⟩ fun e => hwq (congrArg Subtype.val e)
      simpa [hwq] using this
    · intro h c hc
      have hcq : c.val ≠ q := fun e => hc (Subtype.ext e)
      have hcS : c.val ∈ S := (mem_insert.1 c.property).resolve_left hcq
      simp only [hcq, ↓reduceIte]
      exact h _ hcS
  ext t' t
  simp only [colAt, ctlMat, of_apply, hlab, hagree]
  split_ifs <;> simp

/-- **The operator on the block `q` between words `z'` and `z` of the other blocks.** -/
def sliceAt (q : W) (Op : Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ) (z' z : W → Fin 7 → F2) :
    Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.of fun y' y => Op (Function.update z' q y') (Function.update z q y)

/-- **A transversal operator on the wires `insert q S` between words of the other blocks** is
the product of its columns as operators on the target, if the words agree off `insert q S`. -/
theorem sliceAt_placeOn (S : Finset W) (q : W)
    (Wc : Fin 7 → Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ)
    (z' z : W → Fin 7 → F2) :
    sliceAt q (placeOn (X := fun _ => Fin 7 → F2) (insert q S)
        (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)) z' z =
      (if ∀ v ∉ insert q S, z' v = z v then (1 : ℂ) else 0) •
        piKron (fun i => colAt S q (Wc i) (fun w => z' w i) (fun w => z w i)) := by
  ext y' y
  have h1 : (∀ v ∉ insert q S, Function.update z' q y' v = Function.update z q y v) ↔
      ∀ v ∉ insert q S, z' v = z v := by
    refine forall₂_congr fun v hv => ?_
    have hvq : v ≠ q := fun e => hv (e ▸ mem_insert_self q S)
    rw [Function.update_of_ne hvq, Function.update_of_ne hvq]
  have h2 : ∀ (z : W → Fin 7 → F2) (x : Fin 7 → F2) (i : Fin 7),
      (fun c : {c // c ∈ insert q S} => Function.update z q x c.val i) =
        fun c => if c.val = q then x i else z c.val i := by
    intro z x i
    funext c
    rw [Function.update_apply]
    split_ifs <;> rfl
  rw [Matrix.smul_apply, piKron_apply, smul_eq_mul, sliceAt, of_apply, placeOn_apply,
    QCode.transversalOp_apply]
  simp only [h2]
  by_cases h : ∀ v ∉ insert q S, z' v = z v
  · rw [ite_eq_left (h1.2 h), ite_eq_left h, one_mul]
    rfl
  · rw [ite_eq_right (fun h' => h (h1.1 h')), ite_eq_right h, zero_mul]

/-- The words of the data wires of the blocks decoded to `u` by the repetition code. -/
noncomputable def repWords (u : (W → F2) × (W → MemTower.κS → F2)) : W → Fin 7 → F2 :=
  fun w => repEq.symm (u.1 w, u.2 w)

/-- **The controls of a nonzero entry of a transversal controlled Pauli gadget**: between
words of the repetition code whose input copies of the controls have at most `r w` errors, the
output copies of the controls have at most `r w + s` errors and keep the logical values. -/
theorem ctlPart_controls {S : Finset W} {q : W} (hq : q ∉ S) (a b : Lab S → F2)
    {Fs : Finset (Fin 7)} {s : ℕ} (hFs : Fs.card ≤ s)
    {Wc : Fin 7 → Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ}
    {κ : Fin 7 → Lab S → ℂ} (hκ : ∀ i, i ∉ Fs → Wc i = ctlMat S q a b (κ i)) {r : W → ℕ}
    (hr : ∑ w ∈ insert q S, r w + s ≤ 1) (u' u : (W → F2) × (W → MemTower.κS → F2))
    (hu : ∀ w ∈ S, repWt (synE.symm (u.2 w)) ≤ r w)
    (hN : sliceAt q (placeOn (X := fun _ => Fin 7 → F2) (insert q S)
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)) (repWords u') (repWords u) ≠ 0) :
    ∀ w ∈ S, repWt (synE.symm (u'.2 w)) ≤ r w + s ∧ u'.1 w = u.1 w := by
  have hKgood : ∀ (z' z : W → Fin 7 → F2) i, i ∉ Fs →
      colAt S q (Wc i) (fun w => z' w i) (fun w => z w i) =
        (if ∀ w ∈ S, z' w i = z w i then κ i (labOf S fun w => z w i) else 0) •
          pauli1 (a (labOf S fun w => z w i)) (b (labOf S fun w => z w i)) := by
    intro z' z i hi
    rw [hκ i hi]
    exact colAt_ctlMat hq a b (κ i) _ _
  have hrT : ∀ r : W → ℕ, ∑ w ∈ insert q S, r w = r q + ∑ w ∈ S, r w := fun r => sum_insert hq
  have hrS : ∀ (r : W → ℕ), ∀ w ∈ S, r w ≤ ∑ v ∈ S, r v := fun r w hw =>
    single_le_sum (fun _ _ => Nat.zero_le _) hw
  intro w hw
  rw [sliceAt_placeOn] at hN
  have hcol : ∀ i, i ∉ Fs → repWords u' w i = repWords u w i := by
    intro i hi
    by_contra hne
    have h : piKron (fun i => colAt S q (Wc i) (fun w => repWords u' w i)
        (fun w => repWords u w i)) = 0 := by
      ext x y
      rw [piKron_apply, Matrix.zero_apply]
      refine prod_eq_zero (mem_univ i) ?_
      rw [hKgood _ _ i hi, ite_eq_right fun hall => hne (hall w hw), zero_smul]
      rfl
    exact hN (by rw [h, smul_zero])
  have hrw : r w ≤ 1 := by have := hrS r w hw; have := hrT r; omega
  obtain ⟨hm, hsy⟩ := maj7_syn7_repEq_symm (u.1 w, u.2 w)
  obtain ⟨Fw, hFw, hFw'⟩ := exists_bad_of_repWt (d := repWords u w) hrw
    (by rw [repWords, hsy]; exact hu w hw)
  have hagree : ∀ i, i ∉ Fw ∪ Fs → repWords u' w i = u.1 w := by
    intro i hi
    rw [hcol i fun h => hi (mem_union_right _ h), hFw' i fun h => hi (mem_union_left _ h)]
    exact hm
  have hcard : (Fw ∪ Fs).card ≤ r w + s := (card_union_le _ _).trans (by omega)
  have hcard1 : (Fw ∪ Fs).card ≤ 1 := by
    have := hrS r w hw
    have := hrT r
    omega
  obtain ⟨h1, h2⟩ := repWt_maj7_of_agree hcard1 hagree
  obtain ⟨hm', hsy'⟩ := maj7_syn7_repEq_symm (u'.1 w, u'.2 w)
  refine ⟨?_, ?_⟩
  · rw [← hsy']
    exact h1.trans hcard
  · exact hm'.symm.trans h2

/-- **The target of a transversal controlled Pauli gadget**: between words of the repetition
code on the controls whose input copies have at most `r w` errors, the gadget acts on the target
as the logical Pauli read by the logical values of the controls, with at most `∑ r + s` faults
on the target. -/
theorem ctlPart_isGab {S : Finset W} {q : W} (hq : q ∉ S) (a b : Lab S → F2)
    {Fs : Finset (Fin 7)} {s : ℕ} (hFs : Fs.card ≤ s)
    {Wc : Fin 7 → Matrix ({c // c ∈ insert q S} → F2) ({c // c ∈ insert q S} → F2) ℂ}
    {κ : Fin 7 → Lab S → ℂ} (hκ : ∀ i, i ∉ Fs → Wc i = ctlMat S q a b (κ i)) {r : W → ℕ}
    (hr : ∑ w ∈ insert q S, r w + s ≤ 1) (u' u : (W → F2) × (W → MemTower.κS → F2))
    (hu : ∀ w ∈ S, repWt (synE.symm (u.2 w)) ≤ r w) :
    ∃ s', r q + s' ≤ ∑ w ∈ insert q S, r w + s ∧
      MemTower.sCodeF.IsGab 1 (MemEC.pauliM (a (labOf S u.1)) (b (labOf S u.1)))
        (sliceAt q (placeOn (X := fun _ => Fin 7 → F2) (insert q S)
          (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc)) (repWords u') (repWords u)) s' := by
  have hKgood : ∀ (z' z : W → Fin 7 → F2) i, i ∉ Fs →
      colAt S q (Wc i) (fun w => z' w i) (fun w => z w i) =
        (if ∀ w ∈ S, z' w i = z w i then κ i (labOf S fun w => z w i) else 0) •
          pauli1 (a (labOf S fun w => z w i)) (b (labOf S fun w => z w i)) := by
    intro z' z i hi
    rw [hκ i hi]
    exact colAt_ctlMat hq a b (κ i) _ _
  have hrT : ∀ r : W → ℕ, ∑ w ∈ insert q S, r w = r q + ∑ w ∈ S, r w := fun r => sum_insert hq
  have hrS : ∀ (r : W → ℕ), ∀ w ∈ S, r w ≤ ∑ v ∈ S, r v := fun r w hw =>
    single_le_sum (fun _ _ => Nat.zero_le _) hw
  set Op := placeOn (X := fun _ => Fin 7 → F2) (insert q S)
    (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc) with hOp
  set l := labOf S u.1 with hl
  set Pm := MemEC.pauliM (a l) (b l) with hPm
  have hbad : ∀ w, ∃ Fw : Finset (Fin 7), w ∈ S →
      Fw.card ≤ r w ∧ ∀ i, i ∉ Fw → repWords u w i = u.1 w := by
    intro w
    by_cases hw : w ∈ S
    · have hrw : r w ≤ 1 := by have := hrS r w hw; have := hrT r; omega
      obtain ⟨hm, hsy⟩ := maj7_syn7_repEq_symm (u.1 w, u.2 w)
      obtain ⟨Fw, h1, h2⟩ := exists_bad_of_repWt (d := repWords u w) hrw
        (by rw [repWords, hsy]; exact hu w hw)
      exact ⟨Fw, fun _ => ⟨h1, fun i hi => (h2 i hi).trans hm⟩⟩
    · exact ⟨∅, fun h => absurd h hw⟩
  choose Fw hFw using hbad
  set R := Fs ∪ S.biUnion Fw with hR
  refine ⟨R.card, ?_, ?_⟩
  · have h1 : R.card ≤ Fs.card + (S.biUnion Fw).card := card_union_le _ _
    have h2 : (S.biUnion Fw).card ≤ ∑ w ∈ S, r w :=
      card_biUnion_le.trans (sum_le_sum fun w hw => (hFw w hw).1)
    have := hrT r
    omega
  set Kc := fun i => colAt S q (Wc i) (fun w => repWords u' w i) (fun w => repWords u w i)
    with hKc
  have hlab : ∀ i, i ∉ S.biUnion Fw → labOf S (fun w => repWords u w i) = l := fun i hi =>
    labOf_eq_labOf_iff.2 fun w hw => (hFw w hw).2 i fun h => hi (mem_biUnion.2 ⟨w, hw, h⟩)
  have hc : ∀ i, ∃ c : ℂ, i ∉ R → Kc i * Pmᴴ = c • 1 := by
    intro i
    by_cases hi : i ∈ R
    · exact ⟨0, fun h => absurd hi h⟩
    · have hiF : i ∉ Fs := fun h => hi (mem_union_left _ h)
      have hiB : i ∉ S.biUnion Fw := fun h => hi (mem_union_right _ h)
      refine ⟨if ∀ w ∈ S, repWords u' w i = repWords u w i then κ i l else 0, fun _ => ?_⟩
      rw [hKc]
      simp only
      rw [hKgood _ _ i hiF, hlab i hiB, pauli1_eq_pauliM, Matrix.smul_mul,
        mul_eq_one_comm.1 (MemTower.pauliM_unitary _ _)]
  choose c hc using hc
  set Ef := (if ∀ v ∉ insert q S, repWords u' v = repWords u v then (1 : ℂ) else 0) •
    piKron (fun i => Kc i * Pmᴴ) with hEf
  have hEq : sliceAt q Op (repWords u') (repWords u) =
      Ef * FT.transversal1 (fun _ : Fin 7 => Pm) := by
    rw [hOp, sliceAt_placeOn, hEf, Matrix.smul_mul, FT.transversal1, piKron_mul]
    congr 2
    funext i
    rw [Matrix.mul_assoc, MemTower.pauliM_unitary, Matrix.mul_one]
  have hE : Ef ∈ siteErrors (fun _ : Fin 7 => F2) R.card := by
    refine Submodule.smul_mem _ _ ?_
    have h : piKron (fun i => Kc i * Pmᴴ) =
        (∏ i, if i ∈ R then 1 else c i) •
          piKron (fun i => if i ∈ R then Kc i * Pmᴴ else 1) := by
      rw [← Matrix.piKron_smul]
      congr 1
      funext i
      split_ifs with hi
      · rw [one_smul]
      · rw [hc i hi]
    rw [h]
    exact Submodule.smul_mem _ _ ((Matrix.isSupportedOn_piKron_ite R _).mem_siteErrors le_rfl)
  rw [hEq]
  have hga := Gadget.siteErrors_mul_transversal1_isGa DepthOne.sZero
    DepthOne.sFrame_isMinWeight (t := 1) Steane713.distGE_code (u := fun _ => Pm)
    (fun _ => Matrix.mem_unitaryGroup_iff'.2 (MemTower.pauliM_unitary _ _))
    (MemTower.hU_pauliM (a l) (b l)) hE
  have h := isGab_sCodeF (Stab.isGab_of_isGa hga)
  rwa [MemTower.pauliL_submatrix_eF] at h

/-- **The transversal controlled Pauli gadgets are correct** in the codes of the data wires
(the Steane code on the target `q`, the repetition code on the other blocks): every copy of the
controls but `∑ r` of them carries the logical values, so a Kraus operator acts on the target as
the logical Pauli read by the logical values, times an error on at most `∑ r + s` qubits. -/
theorem isGaCoh_ctlPart {S : Finset W} {q : W} (hq : q ∉ S) (a b : Lab S → F2)
    {Fs : Finset (Fin 7)} {s : ℕ} (hFs : Fs.card ≤ s)
    {M : Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ} (hM : M ∈ ctlPart S q a b Fs 7) :
    BlockCode.IsGaCoh (dCode fun w => decide (w ≠ q)) 1 (insert q S) (WLoc.cpauli S q a b).fam
      M s := by
  classical
  obtain ⟨Wc, -, hWc, rfl⟩ := hM
  set Q := dCode fun w => decide (w ≠ q) with hQ
  have hQw : ∀ w, w ≠ q → Q w = repCode := fun w hw => by simp [hQ, dCode, hw]
  have hQq : Q q = MemTower.sCodeF := by simp [hQ, dCode]
  set Op := placeOn (X := fun _ => Fin 7 → F2) (insert q S)
    (QCode.transversalOp (X := fun _ : Fin 7 => F2) Wc) with hOp
  have hsupp : Matrix.IsSupportedOn (X := fun _ : W => Fin 7 → F2) Op (insert q S) :=
    isSupportedOn_placeOn _ _
  set X := BlockCode.fDec Q * Op * (BlockCode.fDec Q)ᴴ with hXdef
  have hXloc : IsBlockLocal X (insert q S) := BlockCode.isBlockLocal_fDec_conj Q hsupp
  have hX : ∀ u' u, X u' u = (MemTower.sCodeF.D * sliceAt q Op (repWords u') (repWords u) *
      MemTower.sCodeF.Dᴴ) (u'.1 q, u'.2 q) (u.1 q, u.2 q) := by
    intro u' u
    rw [hXdef, fDec_conj_apply Q q (fun _ x => repEq.symm x)
      (fun w hw x y => by rw [hQw w hw]; exact repCode_D_apply x y) Op u' u, hQq]
    rfl
  have hκ : ∀ i, ∃ κ : Lab S → ℂ, i ∉ Fs → Wc i = ctlMat S q a b κ := by
    intro i
    by_cases hi : i ∈ Fs
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨κ, h⟩ := hWc i i.isLt hi
      exact ⟨κ, fun _ => h⟩
  choose κ hκ using hκ
  set P : W → ℕ → F2 × (MemTower.κS → F2) → Prop := fun w m x =>
    (w = q → ∃ E : Pauli (Fin 7), E.weight ≤ m ∧ Pauli.syndrome DepthOne.sFrame.gen E = x.2) ∧
      (w ≠ q → repWt (synE.symm x.2) ≤ m) with hPdef
  have hP : ∀ w ∈ insert q S, ∀ m, (1 : Matrix F2 F2 ℂ) ⊗ₖ (Q w).filt m =
      diagonal fun x => if P w m x then 1 else 0 := by
    intro w _ m
    by_cases hw : w = q
    · rw [hw, hQq, one_kronecker_sCodeF_filt]
      refine congrArg diagonal (funext fun x => if_congr ?_ rfl rfl)
      exact ⟨fun h => ⟨fun _ => h, fun h' => absurd rfl h'⟩, fun h => h.1 rfl⟩
    · rw [hQw w hw, one_kronecker_repCode_filt]
      refine congrArg diagonal (funext fun x => if_congr ?_ rfl rfl)
      exact ⟨fun h => ⟨fun h' => absurd h' hw, fun _ => h⟩, fun h => h.2 hw⟩
  have hfilt := one_kronecker_fFilt_eq_diagonal Q (insert q S) P hP
  have hrT : ∀ r : W → ℕ, ∑ w ∈ insert q S, r w = r q + ∑ w ∈ S, r w := fun r => sum_insert hq
  have hrS : ∀ (r : W → ℕ), ∀ w ∈ S, r w ≤ ∑ v ∈ S, r v := fun r w hw =>
    single_le_sum (fun _ _ => Nat.zero_le _) hw
  have hrep : ∀ (r : W → ℕ) (u : (W → F2) × (W → MemTower.κS → F2)),
      (∀ w ∈ insert q S, P w (r w) (u.1 w, u.2 w)) → ∀ w ∈ S, repWt (synE.symm (u.2 w)) ≤ r w :=
    fun r u hu w hw => (hu w (mem_insert_of_mem hw)).2 fun e => hq (e ▸ hw)
  have hbits : ∀ r : W → ℕ, ∑ w ∈ insert q S, r w + s ≤ 1 → ∀ u' u,
      (∀ w ∈ insert q S, P w (r w) (u.1 w, u.2 w)) → X u' u ≠ 0 →
      ∀ w ∈ S, repWt (synE.symm (u'.2 w)) ≤ r w + s ∧ u'.1 w = u.1 w := by
    intro r hr u' u hu h0
    refine ctlPart_controls hq a b hFs hκ hr u' u (hrep r u hu) fun h => h0 ?_
    rw [← hOp] at h
    rw [hX, h, Matrix.mul_zero, Matrix.zero_mul]
    rfl
  have hgab : ∀ r : W → ℕ, ∑ w ∈ insert q S, r w + s ≤ 1 → ∀ u' u,
      (∀ w ∈ insert q S, P w (r w) (u.1 w, u.2 w)) → ∃ s', r q + s' ≤ ∑ w ∈ insert q S, r w + s ∧
        MemTower.sCodeF.IsGab 1 (MemEC.pauliM (a (labOf S u.1)) (b (labOf S u.1)))
          (sliceAt q Op (repWords u') (repWords u)) s' :=
    fun r hr u' u hu => ctlPart_isGab hq a b hFs hκ hr u' u (hrep r u hu)
  refine ⟨hsupp, fun r hr => ?_, fun r hr => ?_⟩
  · -- the gadget propagation property
    rw [hfilt, hfilt]
    ext u' u
    rw [mul_diagonal, diagonal_mul, mul_diagonal, ← hXdef]
    by_cases hu : ∀ w ∈ insert q S, P w (r w) (u.1 w, u.2 w)
    swap
    · rw [ite_eq_right hu, mul_zero, mul_zero]
    by_cases h0 : X u' u = 0
    · rw [h0, mul_zero, zero_mul]
    have hout : ∀ w ∈ insert q S, P w (∑ v ∈ insert q S, r v + s) (u'.1 w, u'.2 w) := by
      intro w hw
      by_cases hwq : w = q
      · rw [hwq]
        refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
        obtain ⟨s', hs', hgb⟩ := hgab r hr u' u hu
        have he := congrFun (congrFun (hgb.prop (r q) (by omega)) (u'.1 q, u'.2 q))
          (u.1 q, u.2 q)
        rw [one_kronecker_sCodeF_filt, one_kronecker_sCodeF_filt, mul_diagonal, diagonal_mul,
          mul_diagonal, ← hX, ite_eq_left ((hu q (mem_insert_self q S)).1 rfl), mul_one,
          mul_one] at he
        by_cases hE : ∃ E : Pauli (Fin 7), E.weight ≤ r q + s' ∧
            Pauli.syndrome DepthOne.sFrame.gen E = u'.2 q
        · obtain ⟨E, h1, h2⟩ := hE
          exact ⟨E, h1.trans hs', h2⟩
        · rw [ite_eq_right hE, zero_mul] at he
          exact absurd he.symm h0
      · have hwS : w ∈ S := (mem_insert.1 hw).resolve_left hwq
        refine ⟨fun h => absurd h hwq, fun _ => ?_⟩
        have := (hbits r hr u' u hu h0 w hwS).1
        have := hrS r w hwS
        have := hrT r
        change repWt (synE.symm (u'.2 w)) ≤ _
        omega
    rw [ite_eq_left hout, one_mul]
  · -- the gadget correctness property up to the labels
    refine ⟨fun g => Matrix.of fun ρ' ρ => (X * ((1 : Matrix (W → F2) (W → F2) ℂ) ⊗ₖ
      BlockCode.fFilt Q (insert q S) r)) (Function.update g.val q (a g), ρ')
        (Function.update g.val q 0, ρ), ?_⟩
    have hG : ∀ g, (WLoc.cpauli S q a b).fam.op g =
        ctl1 S q (fun s => pauli1 (a s) (b s)) * projOn S g := fun g => rfl
    rw [hfilt]
    ext u' u
    rw [Matrix.sum_apply]
    simp only [hG, kroneckerMap_apply, of_apply, mul_diagonal, projOn]
    rw [← hXdef]
    by_cases hu : ∀ w ∈ insert q S, P w (r w) (u.1 w, u.2 w)
    swap
    · have hu' : ∀ x : W → F2, (∀ w ∈ insert q S, P w (r w) (x w, u.2 w)) = False :=
        fun _ => eq_false hu
      simp only [hu', ↓reduceIte, mul_zero, Finset.sum_const_zero]
    have hu' : ∀ x : W → F2, (∀ w ∈ insert q S, P w (r w) (x w, u.2 w)) = True :=
      fun _ => eq_true hu
    simp only [hu', ↓reduceIte, mul_one, mul_ite, mul_zero, ite_mul, zero_mul]
    refine Eq.trans ?_ (Finset.sum_eq_single (labOf S u.1) (fun g _ hg => ?_)
      (fun h => absurd (mem_univ _) h)).symm
    swap
    · exact ite_eq_right fun e => hg e.symm
    rw [ite_eq_left rfl]
    set l := labOf S u.1 with hl
    simp only [ctl1, of_apply]
    by_cases hag : ∀ w, w ≠ q → u'.1 w = u.1 w
    · rw [ite_eq_left hag]
      obtain ⟨s', hs', hgb⟩ := hgab r hr u' u hu
      obtain ⟨A, hA⟩ := hgb.correct (r q) (by omega)
      have huq := (hu q (mem_insert_self q S)).1 rfl
      have e : ∀ (x₁ : W → F2) (v : (W → F2) × (W → MemTower.κS → F2)),
          (∀ w, w ≠ q → x₁ w = v.1 w) → ∀ y,
            Function.update (repWords (x₁, v.2)) q y = Function.update (repWords v) q y := by
        intro x₁ v h y
        funext w
        by_cases hw : w = q
        · rw [hw, Function.update_self, Function.update_self]
        · rw [Function.update_of_ne hw, Function.update_of_ne hw]
          change repEq.symm (x₁ w, v.2 w) = repEq.symm (v.1 w, v.2 w)
          rw [h w hw]
      have hent : ∀ x' x : W → F2, (∀ w, w ≠ q → x' w = u'.1 w) →
          (∀ w, w ≠ q → x w = u.1 w) →
            X (x', u'.2) (x, u.2) = MemEC.pauliM (a l) (b l) (x' q) (x q) *
              A (u'.2 q) (u.2 q) := by
        intro x' x h1 h2
        have hs : sliceAt q Op (repWords (x', u'.2)) (repWords (x, u.2)) =
            sliceAt q Op (repWords u') (repWords u) := by
          simp only [sliceAt, e x' u' h1, e x u h2]
        have h := congrFun (congrFun hA (x' q, u'.2 q)) (x q, u.2 q)
        rw [one_kronecker_sCodeF_filt, mul_diagonal, ite_eq_left huq, mul_one, ← hs] at h
        rw [hX]
        exact h
      have hP1 : MemEC.pauliM (a l) (b l) (a l) 0 = 1 := by simp [MemEC.pauliM]
      have hmove : X (Function.update l.val q (a l), u'.2) (Function.update l.val q 0, u.2) =
          X (Function.update u'.1 q (a l), u'.2) (Function.update u.1 q 0, u.2) := by
        have hlv : ∀ v ∈ S, l.val v = u.1 v := fun v hv => ite_eq_left hv
        refine hXloc.apply_eq (σ := fun w => (Function.update l.val q (a l) w, u'.2 w))
          (τ := fun w => (Function.update l.val q 0 w, u.2 w))
          (σ' := fun w => (Function.update u'.1 q (a l) w, u'.2 w))
          (τ' := fun w => (Function.update u.1 q 0 w, u.2 w)) (fun v hv => ?_) (fun v hv => ?_)
          (fun v hv => ?_)
        · by_cases hvq : v = q
          · rw [hvq, Function.update_self, Function.update_self]
          · have hvS : v ∈ S := (mem_insert.1 hv).resolve_left hvq
            rw [Function.update_of_ne hvq, Function.update_of_ne hvq, hlv v hvS, hag v hvq]
        · by_cases hvq : v = q
          · rw [hvq, Function.update_self, Function.update_self]
          · have hvS : v ∈ S := (mem_insert.1 hv).resolve_left hvq
            rw [Function.update_of_ne hvq, Function.update_of_ne hvq, hlv v hvS]
        · have hvq : v ≠ q := fun e => hv (e ▸ mem_insert_self q S)
          have hvS : v ∉ S := fun h => hv (mem_insert_of_mem h)
          simp only [Function.update_of_ne hvq, l.property v hvS, hag v hvq, Prod.mk.injEq,
            true_and]
      rw [hmove, hent (Function.update u'.1 q (a l)) (Function.update u.1 q 0)
          (fun w hw => Function.update_of_ne hw _ _) (fun w hw => Function.update_of_ne hw _ _),
        Function.update_self, Function.update_self,
        hP1, one_mul, pauli1_eq_pauliM]
      exact hent u'.1 u.1 (fun _ _ => rfl) (fun _ _ => rfl)
    · rw [ite_eq_right hag, zero_mul]
      by_contra h0
      push Not at hag
      obtain ⟨w, hwq, hne⟩ := hag
      by_cases hwS : w ∈ S
      · exact hne (hbits r hr u' u hu h0 w hwS).2
      · have hwT : w ∉ insert q S := fun h => hwS ((mem_insert.1 h).resolve_left hwq)
        exact h0 (hXloc.1 (fun v => (u'.1 v, u'.2 v)) (fun v => (u.1 v, u.2 v))
          ⟨w, hwT, fun e => hne (congrArg Prod.fst e)⟩)

/-- **Linear combinations of gadgets correct up to the labels are correct up to the labels.** -/
theorem isGaCoh_of_mem_span {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    {Q : B → BlockCode Y Lb Rb} {t : ℕ} {S : Finset B} {G : KFam (B → Lb)} {s : ℕ}
    {P : Set (Matrix (B → Y) (B → Y) ℂ)} (hP : ∀ M ∈ P, BlockCode.IsGaCoh Q t S G M s)
    {M : Matrix (B → Y) (B → Y) ℂ} (hM : M ∈ Submodule.span ℂ P) :
    BlockCode.IsGaCoh Q t S G M s := by
  induction hM using Submodule.span_induction with
  | mem x hx => exact hP x hx
  | zero => exact ⟨Matrix.IsSupportedOn.zero S, fun _ _ => by simp, fun _ _ => ⟨0, by simp⟩⟩
  | add x y _ _ hx hy =>
    refine ⟨hx.supp.add hy.supp, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [Matrix.mul_add, Matrix.add_mul]
      rw [hx.gpp r hr, hy.gpp r hr]
    · obtain ⟨A, hA⟩ := hx.gcp r hr
      obtain ⟨A', hA'⟩ := hy.gcp r hr
      refine ⟨A + A', ?_⟩
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hA, hA', ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by rw [Pi.add_apply, kronecker_add]
  | smul c x _ hx =>
    refine ⟨hx.supp.smul c, fun r hr => ?_, fun r hr => ?_⟩
    · simp only [Matrix.mul_smul, Matrix.smul_mul]
      rw [hx.gpp r hr]
    · obtain ⟨A, hA⟩ := hx.gcp r hr
      refine ⟨c • A, ?_⟩
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, Finset.smul_sum]
      exact Finset.sum_congr rfl fun g _ => by rw [Pi.smul_apply, kronecker_smul]

/-- **The Kraus operators of the column `i` of the controlled Pauli gate** are its column
operators placed on the wires `(w, dW i)`, `w ∈ insert q S`, with the coefficient of one value
of the controls. -/
theorem cpauli_col_op {S : Finset W} {q : W} (a b : Lab S → F2) (i : Fin 7)
    (g : Lab (S.map (col i))) :
    ((WLoc.cpauli S q a b).map (col i)).fam.op g = liftI (CompiledEC.colι (insert q S) i)
      (ctlMat S q a b fun ℓ => if ℓ = labPull (col i) S g then 1 else 0) := by
  ext σ' σ
  change (ctl1 (S.map (col i)) (col i q)
    (fun s => pauli1 (a (labPull (col i) S s)) (b (labPull (col i) S s))) *
      projOn (S.map (col i)) g) σ' σ = _
  rw [projOn, mul_diagonal]
  simp only [ctl1, liftI, ctlMat, of_apply, Function.comp_apply]
  set qT : {c // c ∈ insert q S} := ⟨q, mem_insert_self q S⟩
  have hlab : colLab S q (σ ∘ CompiledEC.colι (insert q S) i) =
      labPull (col i) S (labOf (S.map (col i)) σ) := by
    rw [labPull_labOf_map]
    refine labOf_eq_labOf_iff.2 fun w hw => ?_
    simp only [mem_insert_of_mem hw, ↓reduceDIte]
    rfl
  have hc : (OffImg (CompiledEC.colι (insert q S) i) σ' σ ∧
      ∀ c, c ≠ qT → σ' (CompiledEC.colι (insert q S) i c) =
        σ (CompiledEC.colι (insert q S) i c)) ↔ ∀ x, x ≠ col i q → σ' x = σ x := by
    constructor
    · rintro ⟨h1, h2⟩ x hx
      by_cases hx' : ∃ c, CompiledEC.colι (insert q S) i c = x
      · obtain ⟨c, rfl⟩ := hx'
        exact h2 c fun e => hx (by rw [e]; rfl)
      · exact h1 x fun c hc => hx' ⟨c, hc⟩
    · intro h
      refine ⟨fun x hx => h x fun e => hx qT (by rw [e]; rfl), fun c hc => h _ fun e => hc ?_⟩
      exact Subtype.ext (congrArg Prod.fst e)
  by_cases h : ∀ x, x ≠ col i q → σ' x = σ x
  · obtain ⟨h1, h2⟩ := hc.2 h
    rw [ite_eq_left h, ite_eq_left h1, ite_eq_left h2, hlab]
    have hinj : labPull (col i) S (labOf (S.map (col i)) σ) = labPull (col i) S g ↔
        labOf (S.map (col i)) σ = g :=
      ⟨fun e => (labEquiv (col i) S).symm.injective e, fun e => e ▸ rfl⟩
    by_cases hg : labOf (S.map (col i)) σ = g
    · rw [ite_eq_left hg, ite_eq_left (hinj.2 hg), mul_one, one_mul]
      rfl
    · rw [ite_eq_right hg, ite_eq_right fun e => hg (hinj.1 e), mul_zero, zero_mul]
  · rw [ite_eq_right h, zero_mul]
    by_cases h1 : OffImg (CompiledEC.colι (insert q S) i) σ' σ
    · rw [ite_eq_left h1, ite_eq_right fun h2 => h (hc.1 ⟨h1, h2⟩)]
    · rw [ite_eq_right h1]

end CPauli

/-! ### Data slices of the transversal controlled Pauli gadgets -/

section Slices

open CompiledEC
open scoped Pointwise

variable {W : Type} [Fintype W] [DecidableEq W] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

omit [Fintype W] in
/-- **The column operators of a controlled Pauli gate are linear in their coefficients.** -/
theorem sum_smul_ctlMat {ι : Type} (t : Finset ι) (S : Finset W) (q : W) (a b : Lab S → F2)
    (c : ι → ℂ) (κ : ι → Lab S → ℂ) :
    ∑ g ∈ t, c g • ctlMat S q a b (κ g) = ctlMat S q a b fun ℓ => ∑ g ∈ t, c g * κ g ℓ := by
  ext σ' σ
  simp only [ctlMat, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun g _ => by ring
  · simp

omit [Fintype W] [Fintype Eb] [DecidableEq Eb] in
/-- The column operators of a sum of operators are the sums of their column operators. -/
theorem colK_sum {ι : Type} (t : Finset ι) (u u' : W → EnvE2 Eb)
    (N : ι → Matrix (L1 W Eb) (L1 W Eb) ℂ) (T : Finset W) (i : Fin 7) :
    colK u u' (∑ g ∈ t, N g) T i = ∑ g ∈ t, colK u u' (N g) T i := by
  ext x x'
  simp only [colK, dslice, of_apply, Matrix.sum_apply]

/-- **The operators of the column `i` of a transversal controlled Pauli gadget**: anything if
the column is faulty, a column operator of the gate if it is good. -/
def ctlCol (S : Finset W) (q : W) (a b : Lab S → F2) (Fs : Finset (Fin 7)) (i : Fin 7) :
    Set (Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ) :=
  {M | ∃ K, (i ∈ Fs ∨ ∃ κ, K = ctlMat S q a b κ) ∧
    M = placeOn (X := fun _ => Fin 7 → F2) (insert q S)
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) (Function.update (fun _ => 1) i K))}

/-- The identity is a partial transversal controlled Pauli gadget with no column. -/
theorem one_mem_ctlPart (S : Finset W) (q : W) (a b : Lab S → F2) (Fs : Finset (Fin 7)) :
    1 ∈ ctlPart S q a b Fs 0 :=
  ⟨fun _ => 1, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by
    rw [QCode.transversalOp_one, placeOn_one]⟩

/-- **A column after the first `i` columns of a transversal controlled Pauli gadget** gives the
first `i + 1` columns. -/
theorem ctlCol_mul_ctlPart (S : Finset W) (q : W) (a b : Lab S → F2) (Fs : Finset (Fin 7))
    (i : Fin 7) : ctlCol S q a b Fs i * ctlPart S q a b Fs i.val ⊆
      ctlPart S q a b Fs (i.val + 1) := by
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨Wc, hW1, hW2, rfl⟩, rfl⟩
  refine ⟨Function.update Wc i K, fun l hl => ?_, fun l hl hlF => ?_, ?_⟩
  · have hli : l ≠ i := fun h => by subst h; omega
    rw [Function.update_of_ne hli]
    exact hW1 l (by omega)
  · by_cases hli : l = i
    · subst hli
      rw [Function.update_self]
      exact hK.resolve_left hlF
    · rw [Function.update_of_ne hli]
      exact hW2 l (by have : l.val ≠ i.val := fun h => hli (Fin.ext h); omega) hlF
  · change placeOn _ _ * placeOn _ _ = _
    rw [← placeOn_mul, QCode.transversalOp_mul]
    congr 2
    funext l
    by_cases hli : l = i
    · subst hli
      rw [Function.update_self, Function.update_self, hW1 l le_rfl, Matrix.mul_one]
    · rw [Function.update_of_ne hli, Function.update_of_ne hli, Matrix.one_mul]

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The data slices of a location of the column `i` of a controlled Pauli gadget** are
operators of the column `i`: anything if the location is faulty, a column operator of the gate
if it is ideal up to operators on the environments. -/
theorem dslice_mem_ctlCol {S : Finset W} {q : W} (a b : Lab S → F2) (Fs : Finset (Fin 7))
    (i : Fin 7) {M : Matrix (L1 W Eb) (L1 W Eb) ℂ} (hM : IsBlockLocal M (insert q S ×ˢ {dq i}))
    (hid : i ∉ Fs → ∃ A : ((WLoc.cpauli S q a b).map (col i)).fam.idx →
      Matrix (W × ECQ2 → Eb) (W × ECQ2 → Eb) ℂ,
      M = ∑ g, ((WLoc.cpauli S q a b).map (col i)).fam.op g ⊗ₖ A g) (u u' : W → EnvE2 Eb) :
    dslice u u' M ∈ ctlCol S q a b Fs i := by
  rw [dslice_eq_column hM]
  refine ⟨_, ?_, rfl⟩
  by_cases hi : i ∈ Fs
  · exact Or.inl hi
  · obtain ⟨A, rfl⟩ := hid hi
    rw [colK_sum]
    have h : ∀ g, colK u u' (((WLoc.cpauli S q a b).map (col i)).fam.op g ⊗ₖ A g) (insert q S) i =
        (if ∀ c, (u c).1 = (u' c).1 then A g (envOf u) (envOf u') else 0) •
          ctlMat S q a b fun ℓ => if ℓ = labPull (col i) S g then 1 else 0 := fun g => by
      rw [cpauli_col_op a b i g, colK_ideal]
      congr
    exact Or.inr ⟨_, (Finset.sum_congr rfl fun g _ => h g).trans (sum_smul_ctlMat _ S q a b _ _)⟩

/-- **The data slices of the first `m ≤ 7` locations of a transversal controlled Pauli
gadget** lie in the span of the partial transversal controlled Pauli gadgets. -/
theorem dslice_chain_mem_ctlPart (S : Finset W) (q : W) (a b : Lab S → F2) (Fs : Finset (Fin 7))
    (f : ℕ → KFam (L1 W Eb)) (a0 : ℕ) (hf : ∀ (i : Fin 7) k (u u' : W → EnvE2 Eb),
      dslice u u' ((f (a0 + i.val)).op k) ∈ Submodule.span ℂ (ctlCol S q a b Fs i)) :
    ∀ m ≤ 7, ∀ p (u u' : W → EnvE2 Eb),
      dslice u u' ((KFam.chain f a0 m).op p) ∈ Submodule.span ℂ (ctlPart S q a b Fs m)
  | 0, _, _, u, u' => by
    change dslice u u' 1 ∈ _
    rw [dslice_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_ctlPart S q a b Fs))
  | m + 1, hm, p, u, u' => by
    change dslice u u' ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) ∈ _
    rw [dslice_mul]
    refine Submodule.sum_mem _ fun u'' _ => ?_
    have h := Submodule.mul_mem_mul (hf ⟨m, by omega⟩ p.2 u u'')
      (dslice_chain_mem_ctlPart S q a b Fs f a0 hf m (by omega) p.1 u'' u')
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono (ctlCol_mul_ctlPart S q a b Fs ⟨m, by omega⟩) h

omit [DecidableEq W] in
/-- **An operator on the blocks of no wire is a multiple of the identity.** -/
theorem eq_smul_one_of_isBlockLocal_empty {Lb E : Type} [DecidableEq Lb]
    [DecidableEq E] {M : Matrix ((W → Lb) × (W → E)) ((W → Lb) × (W → E)) ℂ}
    (h : IsBlockLocal M ∅) : ∃ c : ℂ, M = c • 1 := by
  obtain ⟨c, hc⟩ := Matrix.IsSupportedOn.exists_eq_smul_one_of_empty h
  refine ⟨c, ?_⟩
  have hM : M = (regroupOp M).submatrix (BlockCode.pairEquiv W Lb E).symm
      (BlockCode.pairEquiv W Lb E).symm := by
    rw [regroupOp, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]
  rw [hM, hc]
  ext x y
  simp [Matrix.one_apply, (BlockCode.pairEquiv W Lb E).symm.injective.eq_iff]

/-- **Locations on no block change the data slices by scalars**: if the locations from `m0` to
`N` act on no block, the data slices of the chain of the first `m` locations, `m0 ≤ m ≤ N`,
lie in every subspace containing those of the first `m0`. -/
theorem dslice_chain_mem_of_idle
    (P : Submodule ℂ (Matrix (W → Fin 7 → F2) (W → Fin 7 → F2) ℂ))
    (f : ℕ → KFam (L1 W Eb)) (a0 m0 N : ℕ)
    (hf : ∀ l, m0 ≤ l → l < N → ∀ k, IsBlockLocal ((f (a0 + l)).op k) ∅)
    (h0 : ∀ p (u u' : W → EnvE2 Eb), dslice u u' ((KFam.chain f a0 m0).op p) ∈ P) :
    ∀ m, m0 ≤ m → m ≤ N → ∀ p (u u' : W → EnvE2 Eb),
      dslice u u' ((KFam.chain f a0 m).op p) ∈ P := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact fun _ => h0
  | succ m hm ih =>
    intro hmN p u u'
    obtain ⟨c, hc⟩ := eq_smul_one_of_isBlockLocal_empty (hf m hm (by omega) p.2)
    change dslice u u' ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) ∈ P
    rw [hc, Matrix.smul_mul, Matrix.one_mul]
    exact P.smul_mem c (ih (by omega) p.1 u u')

end Slices

/-! ### The codes of the blocks with their environments -/

section Codes

variable {W : Type} {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The decoder of a block with its environments**, as the decoder of the code of its data
wires with the workspace and the environments in the syndrome register. -/
theorem codeE_D (bit : W → Bool) (e : W × ECQ2 → Eb) (e₀ : EnvE2 Eb) (w : W) :
    (mfCode.codeE bit e w).D =
      ((dCode bit w).envExt (EnvE2 Eb) e₀).D.submatrix
        (Prod.map id (Equiv.prodAssoc (MemTower.κS → F2) Wk (ECQ2 → Eb)))
        (blkEquiv2 Eb).symm := by
  ext ⟨l, ⟨s, wk⟩, env⟩ ⟨y, env'⟩
  have hb : (blkEquiv2 Eb).symm (y, env') =
      ((wkEquiv.symm y).1, ((wkEquiv.symm y).2, env')) := rfl
  simp only [WCode.codeE, mfCode, mfCodeOf, dCode, BlockCode.envExt, BlockCode.onReg,
    submatrix_apply, kroneckerMap_apply, hb, Prod.map_apply, id_eq, Equiv.prodAssoc_symm_apply,
    Equiv.prodAssoc_apply, Equiv.coe_refl, Matrix.one_apply, Prod.mk.injEq]
  rw [mul_assoc, ite_zero_mul_ite_zero, one_mul]

/-- **The filters of a block with its environments**, as the filters of the code of its data
wires with the workspace and the environments in the syndrome register. -/
theorem codeE_filt (bit : W → Bool) (e : W × ECQ2 → Eb) (e₀ : EnvE2 Eb) (w : W) (r : ℕ) :
    (mfCode.codeE bit e w).filt r =
      (((dCode bit w).envExt (EnvE2 Eb) e₀).filt r).submatrix
        (Equiv.prodAssoc (MemTower.κS → F2) Wk (ECQ2 → Eb))
        (Equiv.prodAssoc (MemTower.κS → F2) Wk (ECQ2 → Eb)) := by
  ext ⟨⟨s, wk⟩, env⟩ ⟨⟨s', wk'⟩, env'⟩
  simp only [WCode.codeE, mfCode, mfCodeOf, dCode, BlockCode.envExt, BlockCode.onReg,
    submatrix_apply, kroneckerMap_apply, Equiv.prodAssoc_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [mul_assoc, ite_zero_mul_ite_zero, one_mul]

end Codes

variable {W : Type} [Fintype W] [DecidableEq W]

/-! ### Transversal gadgets on bits -/

/-- **A transversal location on bits is correct with at most one fault** when its ideal channel
reads the values of its bits and applies a gate `π` to them, and its copy on the column `i`
applies `π` to the copy `i` of the bits. -/
theorem gadOK_of_bitCols {bit : W → Bool} {k : WLoc W} (hT : ∀ w ∈ k.supp, bit w = true)
    (hL : gadL k = (List.finRange 7).map fun i => k.map (col i)) {π : (W → F2) → W → F2}
    (hπoff : ∀ x w, w ∉ k.supp → π x w = x w)
    (hπon : ∀ x x', (∀ w ∈ k.supp, x w = x' w) → ∀ w ∈ k.supp, π x w = π x' w)
    (hG : ∀ s : Lab k.supp,
      DepthOne.permM π * projOn k.supp s ∈ Submodule.span ℂ (Set.range k.fam.op))
    (hstep : ∀ i a y y', (k.map (col i)).fam.op a y' y ≠ 0 → cpy y' i = π (cpy y i)) :
    GadOK bit k := by
  intro Eb _ _ e f a0 F hloc hid
  have hlen : (gadL k).length ≤ (mfGad W).M + 1 := by
    rw [hL, List.length_map, List.length_finRange]
    change 7 ≤ vList.length + 112 + 1
    omega
  generalize (mfGad W).M = N at hlen hloc hid ⊢
  intro p
  refine isGaCoh_bits e hT hπoff hπon hG (isSupportedOn_gOp_gad k f a0 N hloc p) ?_
  intro z z' hz r hr hin
  obtain ⟨b, hb, hsem⟩ := sem_of_gad_chain k N hlen f a0 F hloc hid p
    (y := fun x => (z' x.1).1 x.2) (y' := fun x => (z x.1).1 x.2)
    (e := fun x => (z' x.1).2 x.2) (e' := fun x => (z x.1).2 x.2) hz
  rw [hL] at hsem
  have hsupp : ∀ i, ∀ x ∈ (k.map (col i)).supp, x.2 = dW i := fun i x hx => by
    rw [WLoc.supp_map, Finset.mem_map] at hx
    obtain ⟨w, -, rfl⟩ := hx
    rfl
  obtain ⟨Fb, hFb, h1, -⟩ := sem_map_cols (fun i => k.map (col i)) hsupp hstep
    (List.finRange 7) (List.nodup_finRange 7) hsem
  exact word_of_cols hπon hb ⟨Fb, hFb, fun i hi => h1 i (List.mem_finRange i) hi⟩ r hr hin

/-- **The transversal wait of bits is correct with at most one fault.** -/
theorem gadOK_hold {bit : W → Bool} (S : Finset W) (h : (WLoc.hold S).Ok bit) :
    GadOK bit (WLoc.hold S) := by
  refine gadOK_of_bitCols (k := WLoc.hold S) (π := id) h rfl (fun _ _ _ => rfl)
    (fun _ _ hx w hw => hx w hw)
    (fun s => Submodule.subset_span ⟨s, by rw [DepthOne.permM_id]; rfl⟩) ?_
  intro i a y y' hy
  have h1 := (labFam_op_ne_zero hy).2
  rw [Ne, Matrix.one_apply, ite_eq_right_iff, Classical.not_imp] at h1
  rw [h1.1]
  rfl

/-- **The transversal reset of a bit is correct with at most one fault.** -/
theorem gadOK_reset {bit : W → Bool} (c : W) (h : (WLoc.reset c).Ok bit) :
    GadOK bit (WLoc.reset c) := by
  have hfam : ∀ s : Lab ({c} : Finset W),
      DepthOne.permM (fun σ => Function.update σ c 0) * projOn {c} s = (WLoc.reset c).fam.op s := by
    intro s
    ext σ τ
    change _ = eraseOp {c} (fun s => if s.val c = 0 then 1 else 0) s σ τ
    have hv : (labOf {c} σ).val c = σ c := ite_eq_left (Finset.mem_singleton_self c)
    rw [projOn, mul_diagonal, DepthOne.permM_apply]
    simp only [eraseOp, of_apply, hv, Function.eq_update_iff, Finset.mem_singleton]
    by_cases h1 : labOf {c} τ = s <;> by_cases h2 : σ c = 0 <;>
      by_cases h3 : ∀ x, x ≠ c → σ x = τ x <;> simp [h1, h2, h3]
  refine @gadOK_of_bitCols W _ _ bit (WLoc.reset c) ?_ rfl (fun σ => Function.update σ c 0) ?_ ?_
    (fun s => Submodule.subset_span ⟨s, (hfam s).symm⟩) ?_
  · intro w hw
    rw [Finset.mem_singleton.1 hw]
    exact h
  · intro x w hw
    exact Function.update_of_ne (by simpa [WLoc.supp] using hw) _ _
  · intro x x' _ w hw
    rw [Finset.mem_singleton.1 hw]
    simp
  intro i a y y' hy
  rw [eq_update_of_reset hy]
  funext w
  change Function.update y (c, dW i) 0 (w, dW i) = Function.update (cpy y i) c 0 w
  simp only [cpy, Function.update_apply, Prod.mk.injEq, and_true]

/-- **The transversal reversible gate on bits is correct with at most one fault**: the gate
acts on the copy `i` of its bits for every `i`. -/
theorem gadOK_bgate {bit : W → Bool} (S : Finset W) (g : Equiv.Perm (Lab S))
    (h : (WLoc.bgate S g).Ok bit) : GadOK bit (WLoc.bgate S g) := by
  refine gadOK_of_bitCols (k := WLoc.bgate S g) (π := bgMap S g) h rfl
    (fun x w (hw : w ∉ S) => by simp [bgMap, hw])
    (fun x x' (hx : ∀ w ∈ S, x w = x' w) w (hw : w ∈ S) => by
      simp only [bgMap, hw, ↓reduceIte, labOf_eq_labOf_iff.2 hx])
    (fun s => Submodule.subset_span ⟨s, rfl⟩) ?_
  intro i a y y' hy
  rw [eq_bgMap_of_bgate hy]
  exact bgMap_comp (col i) S g y

omit [Fintype W] [DecidableEq W] in
/-- **The gadget of a transversal location**: its seven columns, then locations on no wire. -/
theorem gad_eq_cols {k : WLoc W}
    (hk : gadL k = (List.finRange 7).map fun i => k.map (col i)) :
    (∀ i : Fin 7, (mfGad W).gad k i.val = k.map (col i)) ∧
      ∀ l, 7 ≤ l → (mfGad W).gad k l = WLoc.idle ∅ := by
  refine ⟨fun i => ?_, fun l hl => ?_⟩
  · change (gadL k).getD i.val (WLoc.idle ∅) = _
    rw [hk, List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_finRange]
    rfl
  · change (gadL k).getD l (WLoc.idle ∅) = _
    rw [hk]
    exact List.getD_eq_default _ _ (by simpa using hl)

/-! ### The bitwise controlled Pauli gate -/

open CompiledEC in
/-- **The bitwise controlled Pauli gate is correct with at most one fault** (Gottesman,
Section 15.3.1): the copy `i` of the bits controls the Pauli on the qubit `i`. -/
theorem gadOK_cpauli {bit : W → Bool} (S : Finset W) (q : W) (a b : Lab S → F2)
    (h : (WLoc.cpauli S q a b).Ok bit) : GadOK bit (WLoc.cpauli S q a b) := by
  obtain ⟨hS, hqb⟩ := h
  have hq : q ∉ S := fun hqS => by simpa [hqb] using hS q hqS
  obtain ⟨hcol, hpad⟩ := gad_eq_cols (k := WLoc.cpauli S q a b) rfl
  intro Eb _ _ e f a0 F hloc hid
  have hM : 7 ≤ (mfGad W).M := by
    change 7 ≤ vList.length + 112
    omega
  generalize (mfGad W).M = N at hM hloc hid ⊢
  intro p
  refine isGaCoh_congr_codes (Q' := mfCode.codeE (fun w => decide (w ≠ q)) e) ?_
    fun w hw => ?_
  swap
  · have hb : bit w = decide (w ≠ q) := by
      rcases mem_insert.1 hw with rfl | hwS
      · simpa using hqb
      · have hwq : w ≠ q := fun e => hq (e ▸ hwS)
        simpa [hwq] using hS w hwS
    unfold WCode.codeE
    rw [hb]
  set Fs : Finset (Fin 7) := univ.filter fun i : Fin 7 => i.val ∈ F
  have hFs : Fs.card ≤ F.card := card_le_card_of_injOn (fun i => i.val)
    (fun i hi => (mem_filter.1 hi).2) (fun i _ j _ h => Fin.ext h)
  have hsub : ∀ l ≤ N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (insert q S ×ˢ univ) := by
    intro l hl x
    refine Matrix.IsSupportedOn.mono (hloc l hl x) fun y hy => ?_
    rcases lt_or_ge l 7 with h7 | h7
    · obtain ⟨i, rfl⟩ : ∃ i : Fin 7, i.val = l := ⟨⟨l, h7⟩, rfl⟩
      rw [hcol i, WLoc.supp_map] at hy
      obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
      exact mem_product.2 ⟨hw, mem_univ _⟩
    · rw [hpad l h7] at hy
      exact absurd hy (Finset.notMem_empty y)
  have hmem : ∀ u u' : W → EnvE2 Eb, dslice u u' ((KFam.chain f a0 (N + 1)).op p) ∈
      Submodule.span ℂ (ctlPart S q a b Fs 7) := by
    refine dslice_chain_mem_of_idle _ f a0 7 (N + 1) (fun l hl hlM x => ?_)
      (dslice_chain_mem_ctlPart S q a b Fs f a0 (fun i x u u' => ?_) 7 le_rfl) _ (by omega)
      le_rfl p
    · have h := hloc l (by omega) x
      rwa [hpad l hl] at h
    · refine Submodule.subset_span (dslice_mem_ctlCol a b Fs i ?_ (fun hi => ?_) u u')
      · have h := hloc i.val (by omega) x
        rw [hcol i, WLoc.supp_map] at h
        refine Matrix.IsSupportedOn.mono h fun y hy => ?_
        obtain ⟨w, hw, rfl⟩ := mem_map.1 hy
        exact mem_product.2 ⟨hw, mem_singleton_self _⟩
      · have hiF : i.val ∉ F := fun h => hi (mem_filter.2 ⟨mem_univ _, h⟩)
        have h := hid i.val (by omega) hiF
        rw [hcol i] at h
        exact h x
  have hC := DepthOne.isBlockLocal_chain f a0 (N + 1)
    (fun l hl x => hsub l (by omega) x) _ le_rfl p
  generalize (KFam.chain f a0 (N + 1)).op p = C at hmem hC ⊢
  refine isGaCoh_of_reindex
    (Q₀ := fun w => (dCode (fun w => decide (w ≠ q)) w).envExt (EnvE2 Eb)
      (wk0, fun x => e (q, x))) (blkEquiv2 Eb)
    (Equiv.prodAssoc (MemTower.κS → F2) Wk (ECQ2 → Eb)) (codeE_D _ e _) (codeE_filt _ e _) ?_
  refine isGaCoh_envExt_of_slices _ (isSupportedOn_submatrix_piCongr
    (isSupportedOn_gOp hC fun x hx => (mem_product.1 hx).1) (blkEquiv2 Eb)) fun u u' => ?_
  change BlockCode.IsGaCoh _ 1 (insert q S) _ (dslice u u' C) F.card
  exact isGaCoh_of_mem_span (fun M hM => isGaCoh_ctlPart hq a b hFs hM) (hmem u u')

end MFGad

end HilbertMB
