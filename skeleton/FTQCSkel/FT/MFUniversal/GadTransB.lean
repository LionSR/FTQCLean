/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.MFUniversal.GadSpec
import FTQCSkel.FT.MFUniversal.GadECB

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

-- SKEL unit=g15.mg_trb size=L route=copy i controls the Pauli on qubit i: X̄^a Z̄^b transversal
/-- **The bitwise controlled Pauli gate is correct with at most one fault** (Gottesman,
Section 15.3.1): the copy `i` of the bits controls the Pauli on the qubit `i`. -/
theorem gadOK_cpauli {bit : W → Bool} (S : Finset W) (q : W) (a b : Lab S → F2)
    (h : (WLoc.cpauli S q a b).Ok bit) : GadOK bit (WLoc.cpauli S q a b) := by
  sorry

end MFGad

end HilbertMB
