/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.FinalWord
import FTQCLean.FT.Universal.CrFinal
/-!
# Adaptive words as circuits without measurement (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): a measurement becomes a copy of the qubit onto a
classical bit, the classical processing a reversible circuit on bits, and a gate chosen by
the processing a gate controlled by a bit.

An adaptive word (`CRec.ALetter`: gates `H`, `T`, `T†`, `CNOT`; measurements into record
slots; phase gates applied when a function of the records is true) is written here as a
Clifford+`T` circuit without measurement (`HilbertMB.MFGad.CTSpec`) on the qubits of the
word, one bit for every record slot and one scratch bit:

* a measurement of `q` into the slot `s` is the reset of the bit `s` and the copy of `q`
  onto it;
* a phase gate on `q` controlled by the function `f` of the records is the reversible gate
  adding `f` to the scratch bit (acting on the scratch bit and the bits `f` depends on), the
  phase gate on `q` controlled by the scratch bit, and the same reversible gate again.

The outcome distribution of the circuit is the outcome law of the adaptive word.

## Main definitions

* `MFGad.DepOn`, `MFGad.readSet`: the record slots a function of the records depends on.
* `MFGad.AW`, `MFGad.xorPerm`, `MFGad.alLocs`, `MFGad.awCT`: the circuit of an adaptive word.
* `MFGad.alFan`, `MFGad.aiFan`: the number of slots read by a letter, by an instruction.

## Main statements

* `MFGad.ideal_awCT`: the circuit has the outcome law of the adaptive word.
* `MFGad.card_supp_awCT_le`: its locations act on at most `max 2 (d + 1)` wires when every
  controlled phase gate reads at most `d` record slots.
* `MFGad.alFan_cword_le`: the compiled word of an ideal adaptive circuit reads at most as
  many slots as the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Definition 10.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MagicRealize CRec MemTower.FProg CSSTower

namespace MFGad

/-! ### The record slots read by a function -/

section Reads

variable {R α : Type}

/-- **The function `f` of the records depends on the slots of `D` only.** -/
def DepOn (f : (R → F2) → α) (D : Finset R) : Prop :=
  ∀ ρ ρ' : R → F2, (∀ s ∈ D, ρ s = ρ' s) → f ρ = f ρ'

/-- Every function of the records depends on all slots. -/
theorem depOn_univ [Fintype R] (f : (R → F2) → α) : DepOn f univ :=
  fun _ _ h => congrArg f (funext fun s => h s (mem_univ s))

variable [Finite R]

open scoped Classical in
/-- A set of slots of least cardinality on which `f` depends. -/
theorem exists_min_depOn (f : (R → F2) → α) :
    ∃ D : Finset R, DepOn f D ∧ ∀ D', DepOn f D' → D.card ≤ D'.card := by
  have := Fintype.ofFinite R
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image (univ.filter (DepOn f)) Finset.card
    ⟨univ, mem_filter.2 ⟨mem_univ _, depOn_univ f⟩⟩
  exact ⟨D, (mem_filter.1 hD).2, fun D' h' => hmin D' (mem_filter.2 ⟨mem_univ _, h'⟩)⟩

/-- **The slots read by a function of the records**: a set of slots of least cardinality on
which the function depends. -/
noncomputable def readSet (f : (R → F2) → α) : Finset R :=
  (exists_min_depOn f).choose

/-- A function of the records depends on the slots it reads. -/
theorem depOn_readSet (f : (R → F2) → α) : DepOn f (readSet f) :=
  (exists_min_depOn f).choose_spec.1

/-- The slots read are at most as many as any set of slots the function depends on. -/
theorem card_readSet_le {f : (R → F2) → α} {D : Finset R} (h : DepOn f D) :
    (readSet f).card ≤ D.card :=
  (exists_min_depOn f).choose_spec.2 D h

/-- A function of a function of the records reads at most as many slots. -/
theorem card_readSet_comp_le {β : Type} (f : (R → F2) → α) (g : α → β) :
    (readSet fun ρ => g (f ρ)).card ≤ (readSet f).card :=
  card_readSet_le fun ρ ρ' h => congrArg g (depOn_readSet f ρ ρ' h)

end Reads

/-! ### The wires and the gate adding a function of the records to the scratch bit -/

/-- **The wires of the circuit of an adaptive word**: the qubits `Q`, one bit for every
record slot of `R` and one scratch bit. -/
abbrev AW (Q R : Type) : Type := Q ⊕ (R ⊕ Unit)

variable {Q R : Type}

/-- The bit of the record slot `s`. -/
def recBit (s : R) : AW Q R := Sum.inr (Sum.inl s)

/-- The scratch bit. -/
def scrBit : AW Q R := Sum.inr (Sum.inr ())

/-- The bits of the record slots, as an embedding. -/
def recEmb : R ↪ AW Q R :=
  ⟨recBit, fun _ _ h => Sum.inl_injective (Sum.inr_injective h)⟩

/-- The wires that are bits: the record slots and the scratch bit. -/
def awBit : AW Q R → Bool :=
  Sum.elim (fun _ => false) fun _ => true

variable [DecidableEq Q] [DecidableEq R] [Fintype R]

/-- **The bits of the gate of a function `f` of the records**: the scratch bit and the bits
of the slots read by `f`. -/
noncomputable def xorSet (f : (R → F2) → Bool) : Finset (AW Q R) :=
  insert scrBit ((readSet f).map recEmb)

/-- The gate of `f` on the values of its bits: `f` of the records is added to the scratch
bit. -/
noncomputable def xorFun (f : (R → F2) → Bool) (s : Lab (xorSet (Q := Q) f)) :
    Lab (xorSet (Q := Q) f) :=
  ⟨fun w => if w = scrBit then s.val scrBit + bf (f fun r => s.val (recBit r)) else s.val w,
    fun w hw => by
      have hne : w ≠ scrBit := fun h => hw (h ▸ mem_insert_self _ _)
      exact (ite_eq_right hne).trans (s.property w hw)⟩

/-- The value of a bit after the gate of `f`. -/
theorem xorFun_val (f : (R → F2) → Bool) (s : Lab (xorSet (Q := Q) f)) (w : AW Q R) :
    (xorFun f s).val w =
      if w = scrBit then s.val scrBit + bf (f fun r => s.val (recBit r)) else s.val w :=
  rfl

/-- Adding `f` of the records to the scratch bit twice changes nothing. -/
theorem xorFun_involutive (f : (R → F2) → Bool) :
    Function.Involutive (xorFun (Q := Q) f) := by
  intro s
  refine Subtype.ext (funext fun w => ?_)
  have hne : ∀ r : R, (recBit r : AW Q R) ≠ scrBit := fun r h => by
    simp [recBit, scrBit] at h
  have hrec : ∀ r : R, (xorFun (Q := Q) f s).val (recBit r) = s.val (recBit r) := fun r => by
    rw [xorFun_val, ite_eq_right (hne r)]
  rw [xorFun_val]
  by_cases hw : w = scrBit
  · subst hw
    rw [ite_eq_left rfl, funext hrec, xorFun_val, ite_eq_left rfl, add_assoc,
      CharTwo.add_self_eq_zero, add_zero]
  · rw [ite_eq_right hw, xorFun_val, ite_eq_right hw]

/-- **The reversible gate adding the function `f` of the records to the scratch bit.** -/
noncomputable def xorPerm (f : (R → F2) → Bool) : Equiv.Perm (Lab (xorSet (Q := Q) f)) :=
  (xorFun_involutive f).toPerm

/-! ### The circuit of an adaptive word -/

/-- **The locations of a letter of an adaptive word**: those of a gate; the reset of the bit
of the slot and the copy of the qubit onto it for a measurement; for a phase gate controlled
by the function `f` of the records, the gate adding `f` to the scratch bit, the phase gate
controlled by the scratch bit, and the gate adding `f` again. -/
noncomputable def alLocs : ALetter Q R → List (CTLoc (AW Q R))
  | .gate a => rgLocs (rmap Function.Embedding.inl a)
  | .meas q s => [CTLoc.cl (WLoc.reset (recBit s)), CTLoc.cl (WLoc.copy (Sum.inl q) (recBit s))]
  | .sc q f => [CTLoc.cl (WLoc.bgate (xorSet f) (xorPerm f)),
      CTLoc.cl (WLoc.cphase (some scrBit) (Sum.inl q) 1),
      CTLoc.cl (WLoc.bgate (xorSet f) (xorPerm f))]

/-- **The number of record slots read by a letter**: those read by the function of a
controlled phase gate. -/
noncomputable def alFan : ALetter Q R → ℕ
  | .sc _ f => (readSet f).card
  | _ => 0

variable {k : ℕ}

/-- The locations of an adaptive word: those of its letters, in order. -/
noncomputable def awLocs (g : Fin k → ALetter Q R) : List (CTLoc (AW Q R)) :=
  (List.finRange k).flatMap fun i => alLocs (g i)

variable [Fintype Q]

/-- The locations of a letter are well typed. -/
theorem alLocs_ok (a : ALetter Q R) {l : CTLoc (AW Q R)} (hl : l ∈ alLocs a) :
    l.Ok awBit := by
  cases a with
  | gate a =>
    refine rgLocs_ok (fun w hw => ?_) hl
    rw [gateQs_rmap] at hw
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hw
    rfl
  | meas q s =>
    simp only [alLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact ⟨rfl, fun _ _ h => nomatch h⟩
    · exact ⟨⟨rfl, rfl⟩, fun _ _ h => nomatch h⟩
  | sc q f =>
    have hb : ∀ w ∈ xorSet (Q := Q) f, awBit w = true := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · rfl
      · obtain ⟨r, -, rfl⟩ := mem_map.1 hw
        rfl
    simp only [alLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨hb, fun _ _ h => nomatch h⟩
    · refine ⟨⟨fun w hw => ?_, rfl⟩, fun _ _ h => nomatch h⟩
      rw [Option.mem_toFinset, Option.mem_some_iff] at hw
      subst hw
      rfl
    · exact ⟨hb, fun _ _ h => nomatch h⟩

omit [Fintype Q] [DecidableEq Q] [DecidableEq R] [Fintype R] in
/-- If every copy of the list `L` and every copy of the list `M` is preceded by the reset of its
bit, so is every copy of `L ++ M`. -/
theorem copy_prev_append {W : Type} {L M : List (CTLoc W)}
    (hL : ∀ (j : ℕ) (q c : W), L[j]? = some (CTLoc.cl (WLoc.copy q c)) →
      0 < j ∧ L[j - 1]? = some (CTLoc.cl (WLoc.reset c)))
    (hM : ∀ (j : ℕ) (q c : W), M[j]? = some (CTLoc.cl (WLoc.copy q c)) →
      0 < j ∧ M[j - 1]? = some (CTLoc.cl (WLoc.reset c)))
    (j : ℕ) (q c : W) (h : (L ++ M)[j]? = some (CTLoc.cl (WLoc.copy q c))) :
    0 < j ∧ (L ++ M)[j - 1]? = some (CTLoc.cl (WLoc.reset c)) := by
  rcases lt_or_ge j L.length with hj | hj
  · rw [List.getElem?_append_left hj] at h
    obtain ⟨h0, h1⟩ := hL j q c h
    exact ⟨h0, by rw [List.getElem?_append_left (by omega), h1]⟩
  · rw [List.getElem?_append_right hj] at h
    obtain ⟨h0, h1⟩ := hM _ q c h
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by omega), ← h1]
    congr 1
    omega

omit [Fintype Q] in
/-- Every copy among the locations of a letter is preceded by the reset of its bit. -/
theorem alLocs_copy_prev (a : ALetter Q R) (j : ℕ) (q c : AW Q R)
    (h : (alLocs a)[j]? = some (CTLoc.cl (WLoc.copy q c))) :
    0 < j ∧ (alLocs a)[j - 1]? = some (CTLoc.cl (WLoc.reset c)) := by
  cases a with
  | gate a => exact absurd rfl (rgLocs_ne_copy (List.mem_of_getElem? h) q c)
  | meas q' s =>
    match j, h with
    | 1, h =>
      simp only [alLocs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        CTLoc.cl.injEq, WLoc.copy.injEq] at h
      rw [← h.2]
      exact ⟨Nat.one_pos, rfl⟩
    | 0, h => simp [alLocs] at h
    | j + 2, h => simp [alLocs] at h
  | sc q' f =>
    have hm := List.mem_of_getElem? h
    simp [alLocs] at hm

omit [Fintype Q] in
/-- Every copy of the circuit of an adaptive word writes onto a bit reset by the location
before it. -/
theorem awLocs_fresh (g : Fin k → ALetter Q R) (j : Fin ((awLocs g).length + 2))
    (q c : AW Q R) (h : kindOf (awLocs g) j = CTLoc.cl (WLoc.copy q c)) :
    ∃ i : Fin ((awLocs g).length + 2), i.val < j.val ∧
      kindOf (awLocs g) i = CTLoc.cl (WLoc.reset c) ∧
      ∀ l : Fin ((awLocs g).length + 2), i.val < l.val → l.val < j.val →
        c ∉ (kindOf (awLocs g) l).supp := by
  have key : ∀ (l : List (Fin k)) (j : ℕ) (q c : AW Q R),
      (l.flatMap fun i => alLocs (g i))[j]? = some (CTLoc.cl (WLoc.copy q c)) →
      0 < j ∧ (l.flatMap fun i => alLocs (g i))[j - 1]? = some (CTLoc.cl (WLoc.reset c)) := by
    intro l
    induction l with
    | nil => intro j q c h; simp at h
    | cons i l ih =>
      rw [List.flatMap_cons]
      exact copy_prev_append (alLocs_copy_prev (g i)) ih
  have hj : (awLocs g)[j.val]? = some (CTLoc.cl (WLoc.copy q c)) := by
    rw [kindOf, List.getD_eq_getElem?_getD] at h
    cases hx : (awLocs g)[j.val]? with
    | none => rw [hx] at h; simp at h
    | some x => rw [hx] at h; simpa using h
  obtain ⟨h0, h1⟩ := key _ j.val q c hj
  refine ⟨⟨j.val - 1, by omega⟩, by simp only; omega, ?_,
    fun l hl hl' => by simp at hl; omega⟩
  have h1' : (awLocs g)[j.val - 1]? = some (CTLoc.cl (WLoc.reset c)) := h1
  rw [kindOf, List.getD_eq_getElem?_getD]
  change ((awLocs g)[j.val - 1]?).getD _ = _
  rw [h1']
  rfl

/-- **The circuit without measurement of an adaptive word** (Gottesman, Section 15.3.1): the
wires are the qubits of the word, the bits of the record slots and the scratch bit, started
in `|0…0⟩`; the locations are those of the letters, followed by two waits of no qubit; at the
end every wire is read, and `rd` is applied to the values of the qubits and of the bits of
the record slots. -/
noncomputable def awCT {Out : Type} (g : Fin k → ALetter Q R)
    (rd : (Q → F2) → (R → F2) → Out) : CTSpec (AW Q R) (awLocs g).length Out where
  bit := awBit
  kind := kindOf (awLocs g)
  ok j := by
    rcases kindOf_mem_or (awLocs g) j with h | h
    · obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
      exact alLocs_ok (g i) hi
    · rw [h]
      exact idle_empty_ok _
  fresh := awLocs_fresh g
  input σ := if σ = 0 then 1 else 0
  input_norm := by
    simp [dotProduct, Pi.star_apply]
  read σ := rd (fun q => σ (Sum.inl q)) fun s => σ (recBit s)

/-- **The locations of the circuit of an adaptive word act on at most `max 2 (d + 1)`
wires**, when every controlled phase gate of the word reads at most `d` record slots. -/
theorem card_supp_awCT_le {Out : Type} (g : Fin k → ALetter Q R)
    (rd : (Q → F2) → (R → F2) → Out) {d : ℕ} (hd : ∀ i, alFan (g i) ≤ d)
    (j : Fin ((awLocs g).length + 2)) : ((awCT g rd).supp j).card ≤ max 2 (d + 1) := by
  change (kindOf (awLocs g) j).supp.card ≤ max 2 (d + 1)
  rcases kindOf_mem_or (awLocs g) j with h | h
  · obtain ⟨i, -, hl⟩ := List.mem_flatMap.1 h
    generalize kindOf (awLocs g) j = l at hl
    have hdi := hd i
    cases hgi : g i with
    | gate a =>
      rw [hgi] at hl
      exact (card_supp_rgLocs_le hl).trans (le_max_left _ _)
    | meas q s =>
      rw [hgi] at hl
      simp only [alLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
      refine le_trans ?_ (le_max_left _ _)
      rcases hl with rfl | rfl <;> simp [CTLoc.supp, WLoc.supp, Finset.card_le_two]
    | sc q f =>
      rw [hgi] at hl hdi
      simp only [alLocs, List.mem_cons, List.not_mem_nil, or_false] at hl
      have hx : (xorSet (Q := Q) f).card ≤ d + 1 :=
        (card_insert_le _ _).trans (by rw [card_map]; exact Nat.add_le_add_right hdi 1)
      rcases hl with rfl | rfl | rfl
      · exact hx.trans (le_max_right _ _)
      · refine le_trans ?_ (le_max_left _ _)
        simp [CTLoc.supp, WLoc.supp, Finset.card_le_two]
      · exact hx.trans (le_max_right _ _)
  · rw [h]
    simp [CTLoc.supp, WLoc.supp]

/-! ### Mixtures of branches -/

section Mix

variable {I L : Type} [Fintype I] [Fintype L]

/-- **The mixture of the vectors `v α`**: the operator `∑ α, |v α⟩⟨v α|`. -/
noncomputable def mixOf (v : I → L → ℂ) : Matrix L L ℂ :=
  ∑ α, vecMulVec (v α) (star (v α))

/-- **A family sending every vector of a mixture to one vector**: if one Kraus operator sends
`v α` to `w α` and the others send it to `0`, the family sends the mixture of the `v α` to the
mixture of the `w α`. -/
theorem app_mixOf {G : KFam L} {v w : I → L → ℂ}
    (h : ∀ α, ∃ a, G.op a *ᵥ v α = w α ∧ ∀ b, b ≠ a → G.op b *ᵥ v α = 0) :
    G.app (mixOf v) = mixOf w := by
  rw [mixOf, KFam.app_sum_vecMulVec, Fintype.sum_prod_type]
  refine sum_congr rfl fun α _ => ?_
  obtain ⟨a, ha, hb⟩ := h α
  rw [sum_eq_single a (fun b _ hba => by rw [hb b hba]; simp) (by simp), ha]

omit [Fintype L] in
/-- Phases of norm one do not change a mixture. -/
theorem mixOf_smul {θ : I → ℂ} (hθ : ∀ α, ‖θ α‖ = 1) (v : I → L → ℂ) :
    mixOf (fun α => θ α • v α) = mixOf v := by
  refine sum_congr rfl fun α _ => ?_
  rw [star_smul, smul_vecMulVec, vecMulVec_smul, smul_smul]
  have h : θ α * star (θ α) = 1 := by
    change θ α * (starRingEnd ℂ) (θ α) = 1
    rw [RCLike.mul_conj, hθ α]
    norm_num
  rw [h, one_smul]

end Mix

section Wires

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **A gate reading wires on a mixture of vectors of definite values**: if every vector `v α`
has the value `l α` on the wires of `D`, the gate `U` reading `D` sends the mixture to the
mixture of the `U v α`. -/
theorem app_labFam_mixOf {I : Type} [Fintype I] (U : Matrix (W → F2) (W → F2) ℂ)
    (D : Finset W) {v : I → (W → F2) → ℂ} (l : I → Lab D)
    (h : ∀ α σ, v α σ ≠ 0 → labOf D σ = l α) :
    (labFam U D).app (mixOf v) = mixOf fun α => U *ᵥ v α := by
  have hP : ∀ α s, projOn D s *ᵥ v α = if s = l α then v α else 0 := by
    intro α s
    funext σ
    rw [projOn, mulVec_diagonal]
    by_cases hσ : v α σ = 0
    · split_ifs <;> simp [hσ]
    · rw [h α σ hσ]
      split_ifs with h1 h2 h2 <;> simp_all
  refine app_mixOf fun α => ⟨l α, ?_, fun (b : Lab D) hb => ?_⟩
  · change (U * projOn D (l α)) *ᵥ v α = _
    rw [← mulVec_mulVec, hP, ite_eq_left rfl]
  · change (U * projOn D b) *ᵥ v α = 0
    rw [← mulVec_mulVec, hP]
    split_ifs with h'
    · exact absurd h' hb
    · exact mulVec_zero _

/-- The basis-state matrix of an involution acts on vectors by the involution. -/
theorem permM_mulVec_of_involutive {α : Type} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : Function.Involutive f) (v : α → ℂ) (x : α) :
    (DepthOne.permM f *ᵥ v) x = v (f x) := by
  simp only [mulVec, dotProduct, DepthOne.permM_apply, ite_mul, one_mul, zero_mul]
  rw [sum_eq_single (f x) (fun y _ hy => ite_eq_right fun h => hy (by rw [h, hf])) (by simp),
    ite_eq_left (hf x).symm]

/-- A controlled diagonal operator on the wire `q` multiplies every entry of a vector. -/
theorem ctl1_mulVec_of_diag {S : Finset W} {q : W} {P : Lab S → Matrix F2 F2 ℂ}
    (hP : ∀ s a b, a ≠ b → P s a b = 0) (v : (W → F2) → ℂ) (σ : W → F2) :
    (ctl1 S q P *ᵥ v) σ = P (labOf S σ) (σ q) (σ q) * v σ := by
  simp only [mulVec, dotProduct, ctl1, of_apply]
  rw [sum_eq_single σ (fun τ _ hτ => ?_) (by simp)]
  · simp
  · split_ifs with h
    · have hq : σ q ≠ τ q := fun e => hτ (funext fun w => by
        by_cases hw : w = q
        · subst hw
          exact e.symm
        · exact (h w hw).symm)
      rw [hP _ _ _ hq, zero_mul]
    · exact zero_mul _

/-- The Kraus operator `|ζ⟩⟨x|` on one wire `c` on a vector. -/
theorem eraseOp_single_mulVec (c : W) (ζ : Lab ({c} : Finset W) → ℂ) (x : Lab ({c} : Finset W))
    (v : (W → F2) → ℂ) (σ : W → F2) :
    (eraseOp {c} ζ x *ᵥ v) σ = ζ (labOf {c} σ) * v (Function.update σ c (x.val c)) := by
  simp only [mulVec, dotProduct, eraseOp, of_apply]
  rw [sum_eq_single (Function.update σ c (x.val c)) (fun τ _ hτ => ?_) (by simp)]
  · rw [ite_eq_left ⟨fun w hw => (Function.update_of_ne (by simpa using hw) _ _).symm,
      labOf_eq_iff.2 fun w hw => by rw [mem_singleton.1 hw, Function.update_self]⟩]
  · refine (congrArg (· * v τ) (ite_eq_right ?_)).trans (zero_mul _)
    rintro ⟨h1, h2⟩
    refine hτ (funext fun w => ?_)
    by_cases hw : w = c
    · subst hw
      rw [Function.update_self]
      exact labOf_eq_iff.1 h2 w (mem_singleton_self w)
    · rw [Function.update_of_ne hw]
      exact (h1 w (by simpa using hw)).symm

/-- **The reset of a bit that is `0` on every branch** changes nothing. -/
theorem app_reset_mixOf {I : Type} [Fintype I] (c : W) {v : I → (W → F2) → ℂ}
    (hv : ∀ α σ, v α σ ≠ 0 → σ c = 0) : (WLoc.reset c).fam.app (mixOf v) = mixOf v := by
  have h0 : (labOf ({c} : Finset W) 0).val c = 0 := ite_eq_left (mem_singleton_self c)
  refine app_mixOf fun α => ⟨labOf {c} 0, ?_, fun (b : Lab ({c} : Finset W)) hb => ?_⟩
  · funext σ
    change (eraseOp {c} _ _ *ᵥ v α) σ = v α σ
    rw [eraseOp_single_mulVec, h0]
    change (if (if c ∈ ({c} : Finset W) then σ c else 0) = 0 then (1 : ℂ) else 0) * _ = _
    rw [ite_eq_left (mem_singleton_self c)]
    by_cases hσ : σ c = 0
    · rw [ite_eq_left hσ, one_mul, Function.update_eq_self_iff.2 hσ.symm]
    · rw [ite_eq_right hσ, zero_mul]
      by_contra h
      exact hσ (hv α σ (Ne.symm h))
  · funext σ
    change (eraseOp {c} _ _ *ᵥ v α) σ = 0
    rw [eraseOp_single_mulVec]
    have hbc : b.val c ≠ 0 := fun h => hb (Subtype.ext (funext fun w => by
      by_cases hw : w = c
      · subst hw
        rw [h, h0]
      · rw [b.property w (by simpa using hw)]
        exact (ite_eq_right (by simpa using hw)).symm))
    have hz : v α (Function.update σ c (b.val c)) = 0 := by
      by_contra h
      have := hv α _ h
      rw [Function.update_self] at this
      exact hbc this
    rw [hz, mul_zero]

/-- **Gates reading no wire on a mixture**: a list of gates acts on the mixture of the `v α` by
their product, the first acting first. -/
theorem foldl_labFam_mixOf {I : Type} [Fintype I] (V : List (Matrix (W → F2) (W → F2) ℂ))
    (v : I → (W → F2) → ℂ) :
    (V.map fun M => labFam M ∅).foldl (fun ϱ F => F.app ϱ) (mixOf v) =
      mixOf fun α => V.reverse.prod *ᵥ v α := by
  induction V generalizing v with
  | nil => simp
  | cons M V ih =>
    rw [List.map_cons, List.foldl_cons, app_labFam_mixOf M ∅ (fun _ => labOf ∅ 0)
      (fun α σ _ => labOf_eq_labOf_iff.2 fun w hw => absurd hw (notMem_empty w)), ih]
    simp [List.reverse_cons, List.prod_append, mulVec_mulVec]

end Wires

/-- **The vector of a branch on the wires**: the state `ψ` of the qubits, with the records `ρ`
on the bits of the record slots and the value `b` on the scratch bit. -/
def awLift (ρ : R → F2) (b : F2) (ψ : (Q → F2) → ℂ) : (AW Q R → F2) → ℂ :=
  fun σ =>
    if (fun r => σ (recBit r)) = ρ ∧ σ scrBit = b then ψ fun q => σ (Sum.inl q) else 0

omit [DecidableEq Q] [DecidableEq R] [Fintype Q] in
/-- A nonzero entry of the vector of a branch has the records and the scratch bit of the
branch. -/
theorem awLift_ne_zero {ρ : R → F2} {b : F2} {ψ : (Q → F2) → ℂ} {σ : AW Q R → F2}
    (h : awLift ρ b ψ σ ≠ 0) :
    (fun r => σ (recBit r)) = ρ ∧ σ scrBit = b ∧ ψ (fun q => σ (Sum.inl q)) ≠ 0 := by
  unfold awLift at h
  split_ifs at h with h'
  · exact ⟨h'.1, h'.2, h⟩
  · exact absurd rfl h

omit [DecidableEq Q] [DecidableEq R] [Fintype Q] in
/-- The vector of a branch is linear in the state of the qubits. -/
theorem awLift_smul (ρ : R → F2) (b : F2) (c : ℂ) (ψ : (Q → F2) → ℂ) :
    awLift ρ b (c • ψ) = c • awLift ρ b ψ := by
  funext σ
  simp only [awLift, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **A gate reading bits on a mixture of branches** acts on the vector of every branch. -/
theorem app_labFam_awLift (U : Matrix (AW Q R → F2) (AW Q R → F2) ℂ) {D : Finset (AW Q R)}
    (hD : ∀ w ∈ D, awBit w = true) (β : (R → F2) → F2)
    (Φ : (R → F2) → (Q → F2) → ℂ) :
    (labFam U D).app (mixOf fun ρ => awLift ρ (β ρ) (Φ ρ)) =
      mixOf fun ρ => U *ᵥ awLift ρ (β ρ) (Φ ρ) := by
  refine app_labFam_mixOf U D (fun ρ => labOf D (Sum.elim 0 (Sum.elim ρ fun _ => β ρ)))
    fun ρ σ hσ => ?_
  obtain ⟨h1, h2, -⟩ := awLift_ne_zero hσ
  refine labOf_eq_labOf_iff.2 fun w hw => ?_
  rcases w with q | r | u
  · exact absurd (hD _ hw) (by simp [awBit])
  · exact congrFun h1 r
  · exact h2

/-- **A gate on the qubits acts on the vector of a branch** by its action on the state of the
qubits. -/
theorem embMat_inl_mulVec_awLift (M : Matrix (Q → F2) (Q → F2) ℂ) (ρ : R → F2) (b : F2)
    (ψ : (Q → F2) → ℂ) :
    CompilingEmbedded.embMat Sum.inl M *ᵥ awLift ρ b ψ = awLift ρ b (M *ᵥ ψ) := by
  funext σ
  have hag : ∀ τ : AW Q R → F2, (∀ i, (∀ k, Sum.inl k ≠ i) → τ i = σ i) →
      ((fun r => τ (recBit r)) = ρ ∧ τ scrBit = b ↔
        (fun r => σ (recBit r)) = ρ ∧ σ scrBit = b) := by
    intro τ hτ
    have h1 : (fun r => τ (recBit r)) = fun r => σ (recBit r) :=
      funext fun r => hτ _ fun k => Sum.inl_ne_inr
    rw [h1, hτ scrBit fun k => Sum.inl_ne_inr]
  have e : (CompilingEmbedded.embMat Sum.inl M *ᵥ awLift ρ b ψ) σ =
      ∑ τ, if ∀ i, (∀ k, Sum.inl k ≠ i) → τ i = σ i then
        (if (fun r => σ (recBit r)) = ρ ∧ σ scrBit = b then
          M (σ ∘ Sum.inl) (τ ∘ Sum.inl) * ψ (τ ∘ Sum.inl) else 0) else 0 := by
    simp only [mulVec, dotProduct, CompilingEmbedded.embMat_apply, awLift]
    refine sum_congr rfl fun τ _ => ?_
    by_cases hτ : ∀ i, (∀ k, Sum.inl k ≠ i) → τ i = σ i
    · have hτ' : ∀ i, (∀ k, Sum.inl k ≠ i) → σ i = τ i := fun i hi => (hτ i hi).symm
      rw [ite_eq_left hτ', ite_eq_left hτ]
      by_cases hc : (fun r => σ (recBit r)) = ρ ∧ σ scrBit = b
      · rw [ite_eq_left ((hag τ hτ).2 hc), ite_eq_left hc]
        rfl
      · rw [ite_eq_right (mt (hag τ hτ).1 hc), ite_eq_right hc, mul_zero]
    · have hτ' : ¬ ∀ i, (∀ k, Sum.inl k ≠ i) → σ i = τ i := fun h =>
        hτ fun i hi => (h i hi).symm
      rw [ite_eq_right hτ', ite_eq_right hτ, zero_mul]
  rw [e, CompilingEmbedded.sum_agree Sum.inl_injective σ
    fun v =>
      if (fun r => σ (recBit r)) = ρ ∧ σ scrBit = b then M (σ ∘ Sum.inl) v * ψ v else 0]
  simp only [awLift, mulVec, dotProduct]
  split_ifs <;> simp [Function.comp_def]

omit [Fintype Q] in
/-- **The gate of `f` adds `f` of the records to the scratch bit.** -/
theorem bgMap_xorPerm (f : (R → F2) → Bool) (σ : AW Q R → F2) :
    bgMap (xorSet f) (xorPerm f) σ =
      Function.update σ scrBit (σ scrBit + bf (f fun r => σ (recBit r))) := by
  funext w
  have hscr : (scrBit : AW Q R) ∈ xorSet f := mem_insert_self _ _
  by_cases hw : w ∈ xorSet (Q := Q) f
  · rw [bgMap, ite_eq_left hw, xorPerm, Function.Involutive.coe_toPerm, xorFun_val]
    by_cases hws : w = scrBit
    · subst hws
      rw [ite_eq_left rfl, Function.update_self]
      have h1 : (labOf (xorSet f) σ).val scrBit = σ scrBit := ite_eq_left hscr
      have h2 : (f fun r => (labOf (xorSet (Q := Q) f) σ).val (recBit r)) =
          f fun r => σ (recBit r) :=
        depOn_readSet f _ _ fun r hr => ite_eq_left (mem_insert_of_mem (mem_map_of_mem recEmb hr))
      rw [h1, h2]
    · rw [ite_eq_right hws, Function.update_of_ne hws]
      exact ite_eq_left hw
  · have hws : w ≠ scrBit := fun h => hw (h ▸ hscr)
    rw [bgMap, ite_eq_right hw, Function.update_of_ne hws]

omit [Fintype Q] in
/-- The gate of `f` is an involution of the configurations. -/
theorem bgMap_xorPerm_involutive (f : (R → F2) → Bool) :
    Function.Involutive (bgMap (xorSet (Q := Q) f) (xorPerm f)) := by
  intro σ
  have hr : (fun r => Function.update σ scrBit (σ scrBit + bf (f fun r => σ (recBit r)))
      (recBit r)) = fun r => σ (recBit r) :=
    funext fun r => Function.update_of_ne (by simp [recBit, scrBit]) _ _
  rw [bgMap_xorPerm, bgMap_xorPerm, hr, Function.update_self, Function.update_idem, add_assoc,
    CharTwo.add_self_eq_zero, add_zero, Function.update_eq_self]

/-- **The gate of `f` on the vector of a branch** adds `f` of its records to its scratch bit. -/
theorem bgate_mulVec_awLift (f : (R → F2) → Bool) (ρ : R → F2) (b : F2)
    (ψ : (Q → F2) → ℂ) :
    DepthOne.permM (bgMap (xorSet f) (xorPerm f)) *ᵥ awLift ρ b ψ =
      awLift ρ (b + bf (f ρ)) ψ := by
  funext σ
  rw [permM_mulVec_of_involutive (bgMap_xorPerm_involutive f), bgMap_xorPerm]
  have hr : (fun r => Function.update σ scrBit (σ scrBit + bf (f fun r => σ (recBit r)))
      (recBit r)) = fun r => σ (recBit r) :=
    funext fun r => Function.update_of_ne (by simp [recBit, scrBit]) _ _
  have hq : (fun q => Function.update σ scrBit (σ scrBit + bf (f fun r => σ (recBit r)))
      (Sum.inl q)) = fun q => σ (Sum.inl q) :=
    funext fun q => Function.update_of_ne (by simp [scrBit]) _ _
  simp only [awLift, hr, hq, Function.update_self]
  by_cases hρ : (fun r => σ (recBit r)) = ρ
  · rw [hρ]
    have e : σ scrBit + bf (f ρ) = b ↔ σ scrBit = b + bf (f ρ) := by
      constructor
      · intro h
        rw [← h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · intro h
        rw [h, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    simp only [true_and, e]
  · simp [hρ]

/-- **The phase gate on `q` controlled by the scratch bit, on the vector of a branch**: the state
of the qubits is multiplied by `i` where the scratch bit and `q` are `1`. -/
theorem cphase_mulVec_awLift (q : Q) (ρ : R → F2) (b : F2) (ψ : (Q → F2) → ℂ) :
    ctl1 (some (scrBit : AW Q R)).toFinset (Sum.inl q) (fun s => phaseM
      (if ∀ w ∈ (some (scrBit : AW Q R)).toFinset, s.val w = 1 then 1 else 0)) *ᵥ
        awLift ρ b ψ =
      awLift ρ b fun x => (if b = 1 ∧ x q = 1 then Complex.I else 1) * ψ x := by
  funext σ
  rw [ctl1_mulVec_of_diag fun s a b hab => ?_]
  swap
  · exact diagonal_apply_ne _ hab
  simp only [awLift, phaseM, diagonal_apply_eq]
  by_cases h : (fun r => σ (recBit r)) = ρ ∧ σ scrBit = b
  · rw [ite_eq_left h, ite_eq_left h]
    have hm : (scrBit : AW Q R) ∈ (some (scrBit : AW Q R)).toFinset := by simp
    have hval : (labOf (some (scrBit : AW Q R)).toFinset σ).val scrBit = b :=
      (labOf_eq_iff.1 rfl scrBit hm).symm.trans h.2
    have hS : (∀ w ∈ (some (scrBit : AW Q R)).toFinset,
        (labOf (some (scrBit : AW Q R)).toFinset σ).val w = 1) ↔ b = 1 := by
      constructor
      · intro H
        rw [← hval]
        exact H scrBit hm
      · intro hb w hw
        obtain rfl : w = scrBit := by simpa using hw
        rw [hval, hb]
    by_cases hb : b = 1
    · rw [ite_eq_left (hS.2 hb)]
      by_cases hx : σ (Sum.inl q) = 1
      · rw [ite_eq_left hx, ite_eq_left ⟨hb, hx⟩, show (1 : ZMod 4).val = 1 from rfl, pow_one]
      · rw [ite_eq_right hx, ite_eq_right fun (h : b = 1 ∧ σ (Sum.inl q) = 1) => hx h.2]
    · rw [ite_eq_right (mt hS.1 hb), ite_eq_right fun (h : b = 1 ∧ σ (Sum.inl q) = 1) => hb h.1]
      simp
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

omit [DecidableEq R] [Fintype R] in
/-- **The controlled phase of the circuit is the phase gate `S` up to a phase**:
`diag(1, i) = e^{iπ/4} S`. -/
theorem phase_eq_smul_sgate (q : Q) (ψ : (Q → F2) → ℂ) :
    (fun x => (if x q = 1 then Complex.I else 1) * ψ x) =
      Complex.exp (↑(Real.pi / 4) * Complex.I) • (STower.sgate false q *ᵥ ψ) := by
  funext x
  rw [Pi.smul_apply, sgate_eq, onSite_diagonal_mulVec, smul_eq_mul, ← mul_assoc]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases F2.eq_zero_or_eq_one (x q) with h | h
  · have e : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I +
        ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast
      ring
    rw [h, rf_zero, ← Complex.exp_add, ite_eq_right (by decide), e, Complex.exp_zero]
  · rw [h, rf_one, ← Complex.exp_add, ite_eq_left rfl]
    have e : ((Real.pi / 4 : ℝ) : ℂ) * Complex.I + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I =
        ↑Real.pi / 2 * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_pi_div_two_mul_I]

/-- **A Kraus operator of the copy of `q` onto the bit of the slot `s`, on the vector of a
branch**: when every branch with `ρ s ≠ 0` vanishes, the operator of the value `y` of the two
wires sends the branch of `ρ` to the branch of `ρ` with `y q` written into `s`, measured. -/
theorem copy_mulVec_awLift (q : Q) (s : R) (Φ : (R → F2) → (Q → F2) → ℂ)
    (hΦ : ∀ ρ, ρ s ≠ 0 → Φ ρ = 0) (ρ : R → F2)
    (y : Lab ({Sum.inl q, recBit s} : Finset (AW Q R))) :
    (DepthOne.permM (cnotMap (Sum.inl q) (recBit s)) * projOn {Sum.inl q, recBit s} y) *ᵥ
        awLift ρ 0 (Φ ρ) =
      if ρ s = 0 ∧ y.val (recBit s) = 0 then
        awLift (Function.update ρ s (y.val (Sum.inl q))) 0
          (bStep (.meas q s) Φ (Function.update ρ s (y.val (Sum.inl q))))
      else 0 := by
  have hne : (Sum.inl q : AW Q R) ≠ recBit s := by simp [recBit]
  have hF : ∀ x z : F2, x + z = 0 ↔ x = z := by decide
  funext σ
  rw [← mulVec_mulVec, permM_mulVec_of_involutive (cnotMap_involutive hne), projOn,
    mulVec_diagonal]
  have hrec : (fun r => cnotMap (Sum.inl q) (recBit s) σ (recBit r)) =
      Function.update (fun r => σ (recBit r)) s (σ (recBit s) + σ (Sum.inl q)) := by
    funext r
    by_cases hr : r = s
    · subst hr
      simp [cnotMap]
    · rw [Function.update_of_ne hr, cnotMap, Function.update_of_ne]
      simpa [recBit] using hr
  have hscr : cnotMap (Sum.inl q) (recBit s) σ scrBit = σ scrBit :=
    Function.update_of_ne (by simp [recBit, scrBit]) _ _
  have hqb : (fun x => cnotMap (Sum.inl q) (recBit s) σ (Sum.inl x)) =
      fun x => σ (Sum.inl x) :=
    funext fun x => Function.update_of_ne (by simp [recBit]) _ _
  have hlab : labOf {Sum.inl q, recBit s} (cnotMap (Sum.inl q) (recBit s) σ) = y ↔
      σ (Sum.inl q) = y.val (Sum.inl q) ∧
        σ (recBit s) + σ (Sum.inl q) = y.val (recBit s) := by
    rw [labOf_eq_iff]
    simp [cnotMap, Function.update_of_ne hne]
  simp only [awLift, hrec, hscr, hqb, hlab, Function.update_eq_iff]
  by_cases hcase : ρ s = 0 ∧ y.val (recBit s) = 0
  · rw [ite_eq_left hcase]
    have hρs : Function.update ρ s 0 = ρ := by
      rw [← hcase.1]
      exact Function.update_eq_self s ρ
    simp only [awLift, bStep, Function.eq_update_iff, Function.update_self, Function.update_idem,
      hρs, hcase.1, hcase.2, hF]
    by_cases h1 : σ (Sum.inl q) = y.val (Sum.inl q)
    · by_cases h2 : σ (recBit s) = σ (Sum.inl q)
      · simp only [h1, h2, and_self, ite_true, one_mul, true_and]
      · have h3 : σ (recBit s) ≠ y.val (Sum.inl q) := fun h => h2 (h.trans h1.symm)
        simp [h2, h3]
    · simp only [h1, false_and, ite_false, zero_mul]
      split_ifs <;> rfl
  · rw [ite_eq_right hcase, Pi.zero_apply]
    by_cases hρ : ρ s = 0
    · have hy : y.val (recBit s) ≠ 0 := fun h => hcase ⟨hρ, h⟩
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun h1 => ite_eq_right fun h2 => hy ?_)
      have h1' := (ite_ne_right_iff.1 h1).1.2
      rw [← h1', h2.1.1, hρ]
    · rw [hΦ ρ hρ]
      simp

/-- **The copy of the qubit `q` onto the bit of the slot `s` on a mixture of branches**: if every
branch with `ρ s ≠ 0` vanishes, the copy acts as the measurement of `q` into `s`. -/
theorem app_copy_awLift (q : Q) (s : R) (Φ : (R → F2) → (Q → F2) → ℂ)
    (hΦ : ∀ ρ, ρ s ≠ 0 → Φ ρ = 0) :
    (WLoc.copy (Sum.inl q) (recBit s)).fam.app (mixOf fun ρ => awLift ρ 0 (Φ ρ)) =
      mixOf fun ρ => awLift ρ 0 (bStep (.meas q s) Φ ρ) := by
  have hne : (Sum.inl q : AW Q R) ≠ recBit s := by simp [recBit]
  rw [mixOf, KFam.app_sum_vecMulVec]
  change ∑ p : (R → F2) × Lab ({Sum.inl q, recBit s} : Finset (AW Q R)),
    vecMulVec ((DepthOne.permM (cnotMap (Sum.inl q) (recBit s)) *
        projOn {Sum.inl q, recBit s} p.2) *ᵥ awLift p.1 0 (Φ p.1))
      (star ((DepthOne.permM (cnotMap (Sum.inl q) (recBit s)) *
        projOn {Sum.inl q, recBit s} p.2) *ᵥ awLift p.1 0 (Φ p.1))) = _
  simp only [copy_mulVec_awLift q s Φ hΦ, apply_ite (fun v => vecMulVec v (star v)), star_zero,
    vecMulVec_zero]
  rw [← sum_filter, mixOf]
  refine sum_nbij' (fun p => Function.update p.1 s (p.2.val (Sum.inl q)))
    (fun ρ => (Function.update ρ s 0, labOf _ (Pi.single (Sum.inl q) (ρ s))))
    (fun _ _ => mem_univ _) (fun ρ _ => ?_) (fun p hp => ?_) (fun ρ _ => ?_) fun _ _ => rfl
  · simp only [mem_filter, mem_univ, true_and, Function.update_self]
    change (if recBit s ∈ _ then _ else 0) = 0
    simp [hne.symm]
  · simp only [mem_filter, mem_univ, true_and] at hp
    refine Prod.ext ?_ (labOf_eq_iff.2 fun w hw => ?_)
    · simp only [Function.update_idem]
      rw [← hp.1]
      exact Function.update_eq_self s p.1
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · simp
      · simp [hne.symm, hp.2]
  · simp only [Function.update_idem]
    change Function.update ρ s (if Sum.inl q ∈ _ then _ else 0) = ρ
    simp

/-- **The locations of a gate on a mixture of branches** apply the gate to every branch. -/
theorem foldl_rgLocs_awLift (a : RGate Q) (Φ : (R → F2) → (Q → F2) → ℂ) :
    (rgLocs (rmap Function.Embedding.inl a)).foldl (fun ϱ l => l.fam.app ϱ)
        (mixOf fun ρ => awLift ρ 0 (Φ ρ)) =
      mixOf fun ρ => awLift ρ 0 (a.mat *ᵥ Φ ρ) := by
  obtain ⟨V, μ, hμ, hV, hprod⟩ :=
    exists_rgLocs_prod (rmap (Function.Embedding.inl (β := R ⊕ Unit)) a)
  have e : (rgLocs (rmap Function.Embedding.inl a)).foldl (fun ϱ l => l.fam.app ϱ)
      (mixOf fun ρ => awLift ρ 0 (Φ ρ)) =
      ((rgLocs (rmap Function.Embedding.inl a)).map CTLoc.fam).foldl (fun ϱ F => F.app ϱ)
        (mixOf fun ρ => awLift ρ 0 (Φ ρ)) := by
    rw [List.foldl_map]
  rw [e, hV, foldl_labFam_mixOf, hprod, mat_rmap,
    ← mixOf_smul (fun _ => hμ) fun ρ => awLift ρ 0 (a.mat *ᵥ Φ ρ)]
  congr 1
  funext ρ
  rw [Matrix.smul_mulVec]
  exact congrArg (μ • ·) (embMat_inl_mulVec_awLift a.mat ρ 0 (Φ ρ))

/-- **The locations of a letter on a mixture of branches** perform the step of the letter on
the branches, when every branch with a nonzero record in the slot of a measurement vanishes. -/
theorem foldl_alLocs_awLift (a : ALetter Q R) (Φ : (R → F2) → (Q → F2) → ℂ)
    (hΦ : ∀ q s, a = .meas q s → ∀ ρ, ρ s ≠ 0 → Φ ρ = 0) :
    (alLocs a).foldl (fun ϱ l => l.fam.app ϱ) (mixOf fun ρ => awLift ρ 0 (Φ ρ)) =
      mixOf fun ρ => awLift ρ 0 (bStep a.toB Φ ρ) := by
  cases a with
  | gate a => exact foldl_rgLocs_awLift a Φ
  | meas q s =>
    have hΦ' := hΦ q s rfl
    simp only [alLocs, List.foldl_cons, List.foldl_nil, CTLoc.fam]
    rw [app_reset_mixOf (recBit s) fun ρ σ hσ => ?_, app_copy_awLift q s Φ hΦ']
    · rfl
    · obtain ⟨h1, -, h3⟩ := awLift_ne_zero hσ
      have hρ : ρ s = 0 := by
        by_contra h
        rw [hΦ' ρ h] at h3
        exact h3 rfl
      rw [← hρ, ← h1]
  | sc q f =>
    have hb : ∀ w ∈ xorSet (Q := Q) f, awBit w = true := by
      intro w hw
      rcases mem_insert.1 hw with rfl | hw
      · rfl
      · obtain ⟨r, -, rfl⟩ := mem_map.1 hw
        rfl
    have hc : ∀ w ∈ (some (scrBit : AW Q R)).toFinset, awBit w = true := by
      intro w hw
      obtain rfl : w = scrBit := by simpa using hw
      rfl
    simp only [alLocs, List.foldl_cons, List.foldl_nil, CTLoc.fam, WLoc.fam]
    rw [app_labFam_awLift _ hb (fun _ => 0)]
    simp only [bgate_mulVec_awLift]
    rw [app_labFam_awLift _ hc]
    simp only [cphase_mulVec_awLift]
    rw [app_labFam_awLift _ hb]
    simp only [bgate_mulVec_awLift]
    have hθ : ∀ ρ, ‖(if f ρ then Complex.exp (↑(Real.pi / 4) * Complex.I) else 1)‖ = 1 :=
      fun ρ => by
        split_ifs
        · exact Complex.norm_exp_ofReal_mul_I _
        · exact norm_one
    rw [← mixOf_smul hθ fun ρ => awLift ρ 0 (bStep (ALetter.sc q f).toB Φ ρ)]
    congr 1
    funext ρ
    rw [← awLift_smul]
    cases hf : f ρ
    · simp [bf, ALetter.toB, bStep, hf]
    · simp only [bf, ↓reduceIte, ALetter.toB, bStep, hf]
      have h2 : (0 + 1 + 1 : F2) = 0 := by decide
      have h1 : (0 + 1 : F2) = 1 := by decide
      rw [h2, ← phase_eq_smul_sgate]
      simp only [h1, true_and]

/-- **The branches after the first letters of an adaptive word, as a mixture**: the locations of
the first `i` letters send the initial mixture to the mixture of the branches of the first `i`
steps of the word, every record slot being written by at most one measurement. -/
theorem foldl_take_awLift (g : Fin k → ALetter Q R) (hg : SlotsInj g) :
    ∀ i, i ≤ k → ((List.finRange k).take i).foldl
        (fun ϱ j => (alLocs (g j)).foldl (fun ϱ l => l.fam.app ϱ) ϱ)
        (mixOf fun ρ => awLift ρ 0 (brRun ([] : List (BStep Q R)) ρ)) =
      mixOf fun ρ => awLift ρ 0
        (brRun (((List.finRange k).take i).map fun j => (g j).toB) ρ)
  | 0, _ => by simp
  | i + 1, hi => by
    have hik : i < k := hi
    have htake : (List.finRange k).take (i + 1) = (List.finRange k).take i ++ [⟨i, hik⟩] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hik)]
      simp
    rw [htake, List.foldl_append, foldl_take_awLift g hg i hik.le, List.foldl_cons,
      List.foldl_nil, foldl_alLocs_awLift _ _ fun q s hgi ρ hρ => ?_, List.map_append,
      List.map_singleton, brRun_append_singleton]
    rw [brRun_take g hg i hik.le]
    refine Finset.sum_eq_zero fun u _ => ite_eq_right fun ⟨hu, hr⟩ => ?_
    obtain ⟨j, hjs, hju⟩ : ∃ j, (g j).slot = some s ∧ u j = true := by
      by_contra hn
      apply hρ
      rw [← hr]
      simp [recAllU, hn, bf]
    obtain rfl := hg j ⟨i, hik⟩ s hjs (by rw [hgi]; rfl)
    rw [hu _ (Or.inl le_rfl)] at hju
    exact Bool.false_ne_true hju

/-- The initial state of the circuit of an adaptive word is the mixture of the initial
branches. -/
theorem inState_awCT {Out : Type} (g : Fin k → ALetter Q R)
    (rd : (Q → F2) → (R → F2) → Out) :
    (awCT g rd).circuit.inState =
      mixOf fun ρ => awLift ρ 0 (brRun ([] : List (BStep Q R)) ρ) := by
  rw [mixOf, sum_eq_single 0 (fun ρ _ hρ => ?_) (by simp)]
  · have e : awLift (0 : R → F2) 0 (brRun ([] : List (BStep Q R)) 0) = (awCT g rd).input := by
      funext σ
      simp only [awLift, brRun, List.foldl_nil, true_and]
      change _ = if σ = 0 then 1 else 0
      by_cases hσ : σ = 0
      · subst hσ
        simp [show (fun _ : R => (0 : F2)) = 0 from rfl,
          show (fun _ : Q => (0 : F2)) = 0 from rfl]
      · have h :
            ¬ ((fun r => σ (recBit r)) = 0 ∧ σ scrBit = 0 ∧ (fun q => σ (Sum.inl q)) = 0) :=
          fun ⟨h1, h2, h3⟩ => hσ (funext fun w => by
            rcases w with q | r | u
            · exact congrFun h3 q
            · exact congrFun h1 r
            · exact h2)
        rw [ite_eq_right hσ]
        split_ifs with h' h''
        · exact absurd ⟨h'.1, h'.2, h''⟩ h
        · rfl
        · rfl
    rw [e]
    rfl
  · have : awLift ρ 0 (brRun ([] : List (BStep Q R)) ρ) = 0 := by
      funext σ
      simp [awLift, brRun, hρ]
    rw [this]
    simp

/-- The ideal state of the circuit of an adaptive word after its first `m` locations. -/
theorem idealState_awCT_of_le {Out : Type} (g : Fin k → ALetter Q R)
    (rd : (Q → F2) → (R → F2) → Out) {m : ℕ} (hm : m ≤ (awLocs g).length) :
    (awCT g rd).circuit.idealState m =
      ((awLocs g).take m).foldl (fun ϱ l => l.fam.app ϱ) (awCT g rd).circuit.inState := by
  induction m with
  | zero => simp [ChCircuit.idealState, KFam.chain, KFam.app_one]
  | succ m ih =>
    rw [ChCircuit.idealState_succ, ih (by omega), List.take_add_one,
      List.getElem?_eq_getElem (by omega : m < (awLocs g).length)]
    simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    congr 1
    rw [ChCircuit.gateN, dite_eq_left (by omega)]
    change (kindOf (awLocs g) ⟨m, _⟩).fam = _
    rw [kindOf, List.getD_eq_getElem?_getD]
    dsimp only
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

omit [DecidableEq Q] [Fintype Q] in
/-- The diagonal of a mixture of branches with scratch bit `0`. -/
theorem mixOf_awLift_apply_self (Φ : (R → F2) → (Q → F2) → ℂ) (σ : AW Q R → F2) :
    ((mixOf fun ρ => awLift ρ 0 (Φ ρ)) σ σ).re =
      if σ scrBit = 0 then ‖Φ (fun s => σ (recBit s)) fun q => σ (Sum.inl q)‖ ^ 2
      else 0 := by
  rw [mixOf, Matrix.sum_apply, sum_eq_single (fun s => σ (recBit s)) (fun ρ _ hρ => ?_)
    (by simp)]
  · simp only [vecMulVec_apply, Pi.star_apply, awLift, true_and]
    split_ifs
    · rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    · simp
  · simp only [vecMulVec_apply, Pi.star_apply, awLift]
    rw [ite_eq_right fun h => hρ h.1.symm]
    simp

/-- A sum over the configurations of the wires of an adaptive word, as a sum over the qubits,
the records and the scratch bit. -/
theorem sum_aw {M : Type} [AddCommMonoid M] (F : (AW Q R → F2) → M) :
    ∑ σ, F σ = ∑ x : Q → F2, ∑ ρ : R → F2, ∑ u : Unit → F2,
      F (Sum.elim x (Sum.elim ρ u)) := by
  let e : (Q → F2) × ((R → F2) × (Unit → F2)) ≃ (AW Q R → F2) :=
    (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _).symm).trans
      (Equiv.sumArrowEquivProdArrow _ _ _).symm
  rw [← Fintype.sum_equiv e _ _ fun _ => rfl, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  rfl

/-- **The ideal state of the circuit of an adaptive word**: after all locations, the
probability of the configuration `σ` of the wires is `‖Ψ ρ x‖²` for the branch `Ψ` of the
word (`CRec.brRun`) with the records `ρ` and the qubits `x` read off `σ`, when the scratch bit
of `σ` is `0`, and zero otherwise. Every record slot is written by at most one
measurement. -/
theorem idealState_awCT {Out : Type} (g : Fin k → ALetter Q R) (hg : SlotsInj g)
    (rd : (Q → F2) → (R → F2) → Out) (σ : AW Q R → F2) :
    ((awCT g rd).circuit.idealState ((awLocs g).length + 2) σ σ).re =
      if σ scrBit = 0 then
        ‖brRun (wordB g) (fun s => σ (recBit s)) (fun q => σ (Sum.inl q))‖ ^ 2
      else 0 := by
  have hn : (awCT g rd).circuit.idealState (awLocs g).length =
      mixOf fun ρ => awLift ρ 0 (brRun (wordB g) ρ) := by
    rw [idealState_awCT_of_le g rd le_rfl, List.take_length, inState_awCT]
    have h := foldl_take_awLift g hg k le_rfl
    rw [List.take_of_length_le (by simp)] at h
    rw [wordB, ← h, awLocs, List.foldl_flatMap]
  have hidle : ∀ m, (awLocs g).length ≤ m → m < (awLocs g).length + 2 →
      (awCT g rd).circuit.gateN m = labFam 1 ∅ := by
    intro m hm hm'
    rw [ChCircuit.gateN, dite_eq_left hm']
    change (kindOf (awLocs g) ⟨m, hm'⟩).fam = _
    rw [kindOf, List.getD_eq_default _ _ hm]
    rfl
  have hone : ∀ v : (R → F2) → (AW Q R → F2) → ℂ,
      (labFam 1 ∅).app (mixOf v) = mixOf v := by
    intro v
    rw [app_labFam_mixOf 1 ∅ (fun _ => labOf ∅ 0)
      (fun α σ _ => labOf_eq_labOf_iff.2 fun w hw => absurd hw (notMem_empty w))]
    simp only [one_mulVec]
  rw [ChCircuit.idealState_succ, ChCircuit.idealState_succ, hn, hidle _ le_rfl (by omega),
    hidle _ (by omega) (by omega), hone, hone, mixOf_awLift_apply_self]

/-- **The circuit of an adaptive word has the outcome law of the word** (Gottesman,
Section 15.3.1): if every record slot is written by at most one measurement, the ideal
outcome distribution of the circuit without measurement, with exact gates `T`, is the law of
the final measurement of every qubit and of the records of the adaptive word. -/
theorem ideal_awCT {Out : Type} [DecidableEq Out] (g : Fin k → ALetter Q R)
    (hg : SlotsInj g) (rd : (Q → F2) → (R → F2) → Out) :
    (awCT g rd).circuit.ideal = awLaw g rd := by
  funext o
  rw [ChCircuit.ideal, sum_filter, awLaw, brLaw, sum_aw, sum_comm]
  refine sum_congr rfl fun ρ _ => sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_eq_single 0 fun u hu => ?_]
  · change (if rd x ρ = o then _ else 0) = _
    rw [idealState_awCT g hg]
    rfl
  · have h : Sum.elim x (Sum.elim ρ u) (scrBit : AW Q R) ≠ 0 :=
      fun h => hu (funext fun _ => h)
    change (if rd x ρ = o then _ else 0) = 0
    rw [idealState_awCT g hg, ite_eq_right h, ite_self]

/-! ### Ideal adaptive circuits -/

section Circuit

variable {K : Type} {κ A : K → Type} [∀ k, Fintype (κ k)] [∀ k, Fintype (A k)]
  [∀ k, DecidableEq (A k)] [∀ k, Nonempty (κ k)] {ι : Type} [DecidableEq ι]

/-- **The number of record slots read by an instruction of an ideal adaptive circuit**:
those read by the function choosing the parameter of a gate. -/
noncomputable def aiFan : AInstr κ A ι R → ℕ
  | .gate _ _ f => (readSet f).card
  | .meas _ _ => 0

omit [DecidableEq R] in
/-- **The compiled word of an ideal adaptive circuit reads at most as many record slots as
the circuit**: if the gate of every instruction is chosen by a function of at most `d`
slots, every controlled phase gate of the compiled word reads at most `d` slots. -/
theorem alFan_cword_le (c : ACircuit κ A ι R) (w : ∀ k, List (RGate (κ k ⊕ A k))) {d : ℕ}
    (hd : ∀ a ∈ c.layers.flatten, aiFan a ≤ d) (i : Fin (cword c w).length) :
    alFan ((cword c w).get i) ≤ d := by
  obtain ⟨a, ha, hl⟩ := List.mem_flatMap.1 (List.get_mem (cword c w) i)
  generalize (cword c w).get i = l at hl
  have hda := hd a ha
  cases a with
  | meas q s =>
    obtain rfl := List.mem_singleton.1 hl
    exact Nat.zero_le _
  | gate k e f =>
    have hload : ∀ l ∈ loads k e f, alFan l ≤ d := by
      intro l hl
      obtain ⟨a', -, hl⟩ := List.mem_flatMap.1 hl
      simp only [loadL, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact Nat.zero_le _
      · exact (card_readSet_comp_le f fun x => decide (x = a')).trans hda
      · exact (card_readSet_comp_le f fun x => decide (x = a')).trans hda
      · exact Nat.zero_le _
    simp only [iword, List.mem_append] at hl
    rcases hl with (hl | hl) | hl
    · exact hload l hl
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hl
      exact Nat.zero_le _
    · exact hload l hl

end Circuit

end MFGad

end HilbertMB
