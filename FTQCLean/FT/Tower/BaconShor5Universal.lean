/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Input
import FTQCLean.FT.Tower.BaconShor5Line
import FTQCLean.FT.Tower.MagicTower

/-!
# A universal threshold theorem for the `[[25, 1, 5]]` tower, on a single line

Gottesman (Section 15.2.2, p. 284) builds a fault-tolerant **quantum computer** on a single line
of qubits with a distance-5 code. `FTQCLean.FT.Tower.BaconShor5Line` proves the single-line
threshold for CSS circuits only. This file makes it universal.

## Universality without transversal `H` or `S`

The `[[25, 1, 5]]` Bacon–Shor code has transversal CSS gadgets only. The circuit class used here
is closed under its simulation and is universal:

* **CSS circuits whose bases are chosen by classical feed-forward** (`BS5Tower.UCirc`): the basis
  of every location (`Z` or `X` measurement, `|0⟩` or `|+⟩` preparation, `CNOT` direction) is a
  causal function of the earlier records (`CSSInput.CausalB`);
* **on an input density matrix** (`UCirc.ρ`), which may hold the non-stabilizer states
  `|A⟩ = T|+⟩` and `|Y⟩ = S|+⟩`.

A `|Y⟩` injection (`CNOT` from the data to `|Y⟩`, then a measurement of the `|Y⟩` qubit) applies
`S` up to a Pauli operator when the measurement is in the `Z` basis, and the identity up to a
Pauli operator when it is in the `X` basis. With `|Y⟩` injections in fixed bases, `S` and
`√X` (hence `H ∝ S √X S`) are applied up to Pauli operators; the `T` gate is the injection of
`|A⟩` followed by `S^m`, a `|Y⟩` injection whose basis is chosen on the outcome `m`. The Pauli
corrections are classical (they are tracked by the readout and by the basis choices). This
compilation is the standard one (Gottesman, Section 13.2); it is not formalized here as a
theorem about arbitrary Clifford + `T` circuits.

## The towers

* `BS5Tower.ULevel`, `BS5Tower.ulevel`: the levels `B_{k+1} = FT(B_k)` (`BS5Tower.ftR`), with the
  transversal bases chosen on the decoded logical record and the input encoded once more
  (`BS5Tower.encode`, `FTQCLean.FT.Tower.BaconShor5Input`).
* `BS5Tower.ULevel.lnext`, `BS5Tower.ultower`: the **line tower**, every level the SWAP conversion
  (`CSSLine.lineConv`) of the compact `FT` (`BS5Line.ftC`, one ancilla site per block) of the
  level below, placed on the line by `BS5Line.e26`, the input encoded once more by the compact
  encoder (`BS5Tower.encWc`).
* The physical controller decodes the logical record in time order: the decoder of `FT(C)` is
  causal (`BS5Tower.track_causal`), so the decoded record is the unique fixed point
  (`ULevel.dec`), and the physical outcome distribution (`ULevel.physLaw`) is normalized
  (`CSSInput.sum_adaptive_recDistI`).

## Main statements

* `BS5Tower.ulevelReduction` (**Lemma 14.5, Theorem 14.6 with feed-forward on encoded inputs,
  `t = 2`**) and `BS5Tower.universal_statDist_le`, `BS5Tower.universal_toleratesRate`
  (**Theorems 14.7 and 10.4 for universal circuits with the `[[25, 1, 5]]` code**, threshold
  `C(5785, 3) ^ (-1/2)`).
* `BS5Tower.conv_simE`, `BS5Tower.ftC_grecord`, `BS5Tower.exists_simLine`,
  `BS5Tower.bornLawI_line`: the SWAP conversion and the compaction from every encoded initial
  point, and the Born law of a line level on the compact encoded input.
* `BS5Tower.ulineReduction` (**level reduction on a single line**, with the bad locations and
  malignant sets of `BS5Line.lineLevelReduction`) and `BS5Tower.uline_statDist_le`,
  `BS5Tower.uline_statDist_le_of_advNoise`, `BS5Tower.uline_toleratesRate` (**the single-line
  threshold theorem for universal circuits**: every rate `p ≤ 10⁻²⁷` is tolerated, the level `l`
  is within `T (c p)^(2^l) / c` of the ideal adaptive Born law, `c = C(5785, 3) · (1440 · 151)³`).
* `BS5Tower.UCirc.loc`, `BS5Tower.UCirc.loc_bornLaw`, `BS5Tower.convR_record_law`,
  `BS5Tower.uline_localize_toleratesRate` (**every universal circuit on a single line**): the
  logical circuit laid out on the line by SWAP gates keeps its adaptive Born law on every input,
  and its line tower tolerates every rate `p ≤ 10⁻²⁷`.
* `BS5Tower.mxU_bornLaw`, `BS5Tower.mx_uline_statDist_le` (non-vacuity): a magic state measured
  in the `X` basis has the ideal law `((2 + √2) / 4, (2 - √2) / 4)`, reproduced by every level of
  the line tower.

## Restrictions

* The non-Clifford resources (`|A⟩`, `|Y⟩`) enter as a **noiseless input encoded `l` times**, as
  in `MTower`; they are not injected or distilled inside the `[[25, 1, 5]]` tower.
* Pauli faults, adversarial local stochastic, possibly depending on the logical record.
* `uline_statDist_le` assumes the logical circuit acts on neighbours of the line
  (`CSSLine.LineNN e₀ A.C.prog`); `uline_localize_toleratesRate` removes this by the SWAP layout.
* The compilation of an arbitrary Clifford + `T` circuit into the class is not formalized; the
  non-vacuity instance has no feed-forward.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.2 (magic states, injection, classically controlled corrections), 14.2 (Lemma 14.5),
14.4 (Theorem 14.6), 14.7 (Theorem 14.7), 15.2.2 (a single line, a distance-5 code), 16.3
(gadgets with a spread), Theorem 10.4.
-/

open Finset Matrix

open scoped ComplexOrder

set_option synthInstance.maxSize 1024

namespace BS5Tower

open CSSTower PhaseTower CSSInput

/-! ### The decoder of `FT(C)` reads the record in time order -/

section Causal

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem trEC_reg (anch o : Bool) (k : Lnk P) (r : Site P → Bool) (tr : Tr5 Q L) :
    (trEC P anch o k r tr).reg = tr.reg := rfl

theorem trEcs_reg (anch o : Bool) (l : L) (r : Site P → Bool) :
    ∀ (qs : List Q) (tr : Tr5 Q L), (trEcs P anch o l r tr qs).reg = tr.reg
  | [], _ => rfl
  | q :: qs, tr => by
    simp only [trEcs, List.foldl_cons]
    rw [show qs.foldl _ _ = trEcs P anch o l r _ qs from rfl, trEcs_reg anch o l r qs]
    split_ifs <;> rfl

/-- **The decoder step through the block of `x` writes the decoded record at `x` only.** -/
theorem trStep_reg_ne (β : L → Bool) (o : Bool) (r : Site P → Bool) (tr : Tr5 Q L)
    (x : L × Op Q) {j : L} (hj : j ≠ x.1) : (trStep P β o r tr x).reg j = tr.reg j := by
  obtain ⟨l, op⟩ := x
  simp only [trStep, trEcs_reg]
  cases op with
  | meas q =>
    simp only [trGad]
    split_ifs
    · rfl
    · exact Function.update_of_ne hj _ _
  | prep q => rfl
  | cnot a c h => simp only [trGad]; split_ifs <;> rfl
  | wait q => rfl

theorem trEC_congr (anch o : Bool) (k : Lnk P) {r r' : Site P → Bool}
    (h : ∀ e, r (es P k e) = r' (es P k e)) (tr : Tr5 Q L) :
    trEC P anch o k r tr = trEC P anch o k r' tr := by
  have he : ∀ i, eSyn P o k i r = eSyn P o k i r' := fun i => by
    simp only [eSyn, h]
  simp only [trEC, he]

theorem trEcs_congr (anch o : Bool) (l : L) {r r' : Site P → Bool}
    (h : ∀ (k : Lnk P) e, k.val.1 = l → r (es P k e) = r' (es P k e)) (qs : List Q)
    (tr : Tr5 Q L) : trEcs P anch o l r tr qs = trEcs P anch o l r' tr qs := by
  have hF : (fun (tr : Tr5 Q L) q => if hk : BitTower.IsLink (skel P) (l, q) then
      trEC P anch o ⟨(l, q), hk⟩ r tr else tr) = (fun (tr : Tr5 Q L) q =>
        if hk : BitTower.IsLink (skel P) (l, q) then trEC P anch o ⟨(l, q), hk⟩ r' tr else tr) := by
    funext tr q
    split_ifs with hk
    · exact trEC_congr anch o _ (fun e => h _ e rfl) tr
    · rfl
  unfold trEcs
  rw [hF]

/-- **The decoder step through the block of `x` reads the records of that block and the basis
of `x` only.** -/
theorem trStep_congr {β β' : L → Bool} (o : Bool) {r r' : Site P → Bool} (tr : Tr5 Q L)
    (x : L × Op Q) (hb : β x.1 = β' x.1) (hr : ∀ s, owner P s = x.1 → r s = r' s) :
    trStep P β o r tr x = trStep P β' o r' tr x := by
  obtain ⟨l, op⟩ := x
  simp only at hb hr
  have hg : trGad P (β' l) o l r tr op = trGad P (β' l) o l r' tr op := by
    cases op with
    | meas q =>
      have hm : mRec P o l r = mRec P o l r' := by
        simp only [mRec]
        congr 1
        funext p
        exact hr _ rfl
      simp only [trGad, hm]
    | _ => rfl
  simp only [trStep]
  rw [hb, hg]
  exact trEcs_congr _ o l (fun k e hk => hr _ hk) _ _

theorem foldl_trStep_causal (f : L → ℕ) {β β' : L → Bool} (o : Bool) {r r' : Site P → Bool}
    (l : L) (xs : List (L × Op Q)) (hs : xs.Pairwise (fun x y => f x.1 ≤ f y.1))
    (hxs : ∀ x ∈ xs, f x.1 ≤ f l → β x.1 = β' x.1 ∧ ∀ s, owner P s = x.1 → r s = r' s)
    (t t' : Tr5 Q L) (ht : t = t' ∨ (t.reg l = t'.reg l ∧ ∀ x ∈ xs, f l < f x.1)) :
    (xs.foldl (trStep P β o r) t).reg l = (xs.foldl (trStep P β' o r') t').reg l := by
  induction xs generalizing t t' with
  | nil =>
    simp only [List.foldl_nil]
    rcases ht with h | ⟨h, -⟩
    · rw [h]
    · exact h
  | cons x xs ih =>
    rw [List.pairwise_cons] at hs
    simp only [List.foldl_cons]
    refine ih hs.2 (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) _ _ ?_
    by_cases hfx : f x.1 ≤ f l
    · rcases ht with h | ⟨-, hlt⟩
      · obtain ⟨hb, hr⟩ := hxs x List.mem_cons_self hfx
        rw [h]
        exact Or.inl (trStep_congr o t' x hb hr)
      · exact absurd (hlt x List.mem_cons_self) (Nat.not_lt.mpr hfx)
    · have hne : l ≠ x.1 := fun he => hfx (he ▸ le_rfl)
      have hlx : f l < f x.1 := Nat.lt_of_not_le hfx
      refine Or.inr ⟨?_, fun y hy => Nat.lt_of_lt_of_le hlx (hs.1 y hy)⟩
      rw [trStep_reg_ne _ _ _ _ _ hne, trStep_reg_ne _ _ _ _ _ hne]
      rcases ht with h | ⟨hreg, -⟩
      · rw [h]
      · exact hreg

/-- **The decoder is causal**: if the program is sorted by `f`, the decoded record at `l`
depends only on the bases and the records of the blocks of the locations `x` with
`f x ≤ f l`. -/
theorem track_causal (f : L → ℕ) (hs : P.Pairwise fun x y => f x.1 ≤ f y.1) {β β' : L → Bool}
    (o : Bool) {r r' : Site P → Bool} (l : L)
    (h : ∀ x ∈ P, f x.1 ≤ f l → β x.1 = β' x.1 ∧ ∀ s, owner P s = x.1 → r s = r' s) :
    (track P β o r).reg l = (track P β' o r').reg l :=
  foldl_trStep_causal f o l P hs h _ _ (Or.inl rfl)

variable {f : L → ℕ}

/-- The program of `FT(C)` is sorted by the rank of the owners of its sites. -/
theorem pairwise_ftProg (hs : P.Pairwise fun x y => f x.1 ≤ f y.1) :
    (ftProg P).Pairwise fun x y => f (owner P x.1) ≤ f (owner P y.1) := by
  rw [ftProg, List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, hs.imp fun {x y} hxy a ha b hb => ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
      (fun _ _ => trivial))
    intro a b ha hb _
    rw [owner_of_mem_block (List.mem_map_of_mem ha), owner_of_mem_block (List.mem_map_of_mem hb)]
  · rw [owner_of_mem_block (List.mem_map_of_mem ha), owner_of_mem_block (List.mem_map_of_mem hb)]
    exact hxy

end Causal

/-! ### Circuits with adaptive bases on input states, and their tower -/

section Univ

variable {Out : Type}

/-- **A universal circuit**: a CSS circuit whose bases are chosen by causal classical
feed-forward, on an input density matrix. With the inputs `|A⟩ = T|+⟩` and `|Y⟩ = S|+⟩` this
class contains the `T` gate by injection with its `S` correction (`|Y⟩` injection whose
measurement basis is chosen on the injection outcome), and the Hadamard and phase gates (three
and one `|Y⟩` injections with Pauli corrections), the Pauli corrections being classical. -/
structure UCirc (Out : Type) where
  /-- The underlying CSS circuit (its static bases are not used). -/
  C : Circuit Out
  /-- The bases on a record. -/
  bas : (C.L → Bool) → C.L → Bool
  /-- The time order of the decisions. -/
  rk : C.L → ℕ
  /-- The bases are causal. -/
  causal : CausalB C bas rk
  /-- The input state. -/
  ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ
  /-- The input is a density matrix. -/
  hρ : MTower.IsDensity ρ

/-- **The ideal outcome distribution of a universal circuit**: the record `r` has the Born
probability of `r` on the input in the circuit with the bases chosen on `r`. -/
noncomputable def UCirc.bornLaw [DecidableEq Out] (A : UCirc Out) (x : Out) : ℝ :=
  ∑ r, if A.C.readout r = x then recDistI (rebase A.C (A.bas r)) A.ρ 0 r else 0

/-- A circuit with new bases and readout. -/
abbrev reb {O O' : Type} (B : Circuit O') (b : B.L → Bool) (ro : (B.L → Bool) → O) :
    Circuit O where
  Q := B.Q
  L := B.L
  prog := B.prog
  nodup := B.nodup
  complete := B.complete
  basis := b
  readout := ro

variable (A : UCirc Out)

/-- **A level of the universal tower**: a circuit `B`, its bases `basK κ` and the decoder
`roK κ` of the logical record when the logical record is `κ`, the logical location owning every
location, and the encoded input. -/
structure ULevel where
  /-- The circuit of the level. -/
  B : Circuit (A.C.L → Bool)
  /-- The bases on a logical record. -/
  basK : (A.C.L → Bool) → B.L → Bool
  /-- The decoder of the logical record. -/
  roK : (A.C.L → Bool) → (B.L → Bool) → A.C.L → Bool
  /-- The logical location owning a location. -/
  own : B.L → A.C.L
  /-- The input of the level. -/
  inp : Matrix (B.Q → F2) (B.Q → F2) ℂ

namespace ULevel

variable {A}

/-- The slice of a level on the logical record `κ`. -/
abbrev slice (lv : ULevel A) (κ : A.C.L → Bool) : Circuit (A.C.L → Bool) :=
  reb lv.B (lv.basK κ) (lv.roK κ)

/-- **The next level**: the `[[25, 1, 5]]` simulation of the level, its transversal gadgets with
the bases chosen on the logical record, its decoder composed with that of the level, and its
input encoded once more. -/
noncomputable def next (lv : ULevel A) : ULevel A where
  B := ftR false (lv.slice 0)
  basK κ := ftBasis lv.B.prog (lv.basK κ) false
  roK κ := (ft false (lv.slice κ)).readout
  own s := lv.own (owner lv.B.prog s)
  inp := encW (Lnk lv.B.prog × Chk) false * lv.inp * (encW (Lnk lv.B.prog × Chk) false)ᴴ

/-- **The slices of the next level are the simulations of the slices**, on the encoded input. -/
theorem slice_next (lv : ULevel A) (κ : A.C.L → Bool) : lv.next.slice κ = ftR false (lv.slice κ) :=
  rfl

theorem inp_next (lv : ULevel A) (κ : A.C.L → Bool) :
    lv.next.inp = encode false (lv.slice κ) lv.inp := rfl

end ULevel

/-- The level `0`: the circuit itself, whose logical record is its record. -/
def ulevel0 : ULevel A where
  B := reb A.C A.C.basis id
  basK := A.bas
  roK _ ρ := ρ
  own l := l
  inp := A.ρ

/-- **The universal tower.** -/
noncomputable def ulevel : ℕ → ULevel A
  | 0 => ulevel0 A
  | k + 1 => (ulevel k).next

/-- The invariants of a level: causal bases, a sorted program, a causal decoder, a density
matrix as input. -/
structure UGood (lv : ULevel A) : Prop where
  bas : ∀ κ κ' s, (∀ i, A.rk i < A.rk (lv.own s) → κ i = κ' i) → lv.basK κ s = lv.basK κ' s
  sorted : lv.B.prog.Pairwise fun x y => A.rk (lv.own x.1) ≤ A.rk (lv.own y.1)
  ro : ∀ κ κ' ρ ρ' i, (∀ j, A.rk j < A.rk i → κ j = κ' j) →
    (∀ t, A.rk (lv.own t) ≤ A.rk i → ρ t = ρ' t) → lv.roK κ ρ i = lv.roK κ' ρ' i
  inp : MTower.IsDensity lv.inp

theorem ugood_level0 : UGood A (ulevel0 A) where
  bas := A.causal.bas
  sorted := A.causal.sorted
  ro _ _ _ _ i _ h := h i le_rfl
  inp := A.hρ

variable {A}

/-- **The decoder of `FT` of a level is causal.** -/
theorem UGood.ft_ro {lv : ULevel A} (hg : UGood A lv) (κ κ' : A.C.L → Bool)
    (ρ ρ' : Site lv.B.prog → Bool) (i : A.C.L) (hκ : ∀ j, A.rk j < A.rk i → κ j = κ' j)
    (hρ : ∀ t, A.rk (lv.own (owner lv.B.prog t)) ≤ A.rk i → ρ t = ρ' t) :
    (ft false (lv.slice κ)).readout ρ i = (ft false (lv.slice κ')).readout ρ' i := by
  change lv.roK κ _ i = lv.roK κ' _ i
  refine hg.ro _ _ _ _ i hκ fun t ht => ?_
  have hb : ∀ y : lv.B.L, A.rk (lv.own y) ≤ A.rk i → lv.basK κ y = lv.basK κ' y :=
    fun y hy => hg.bas κ κ' y fun j hj => hκ j (lt_of_lt_of_le hj hy)
  have htr : ∀ (β β' : lv.B.L → Bool) (o : Bool),
      (∀ y, A.rk (lv.own y) ≤ A.rk i → β y = β' y) →
      (track lv.B.prog β o ρ).reg t = (track lv.B.prog β' o ρ').reg t := by
    intro β β' o hββ
    refine track_causal (fun l => A.rk (lv.own l)) hg.sorted o t fun x _ hx =>
      ⟨hββ x.1 (le_trans hx ht), fun s hs => hρ s ?_⟩
    rw [hs]
    exact le_trans hx ht
  change (if lv.basK κ t then _ else _) = (if lv.basK κ' t then _ else _)
  rw [hb t ht]
  split_ifs
  · exact htr _ _ _ fun y hy => by simp only [hb y hy]
  · exact htr _ _ _ hb

theorem UGood.ft_bas {lv : ULevel A} (hg : UGood A lv) (κ κ' : A.C.L → Bool) (s : Site lv.B.prog)
    (h : ∀ i, A.rk i < A.rk (lv.own (owner lv.B.prog s)) → κ i = κ' i) :
    ftBasis lv.B.prog (lv.basK κ) false s = ftBasis lv.B.prog (lv.basK κ') false s := by
  rcases s with ⟨k, e⟩ | ⟨l, g⟩
  · rfl
  · exact hg.bas κ κ' l h

theorem UGood.next {lv : ULevel A} (hg : UGood A lv) : UGood A lv.next where
  bas κ κ' s h := hg.ft_bas κ κ' s h
  sorted := pairwise_ftProg (f := fun l => A.rk (lv.own l)) hg.sorted
  ro κ κ' ρ ρ' i hκ hρ := hg.ft_ro κ κ' ρ ρ' i hκ hρ
  inp := isDensity_encode false (lv.slice 0) hg.inp

theorem ugood_level : ∀ k, UGood A (ulevel A k)
  | 0 => ugood_level0 A
  | k + 1 => (ugood_level k).next

/-! ### Decoding in time order, and the physical outcome distribution -/

namespace ULevel

variable (lv : ULevel A)

/-- **The logical record decoded from the physical record `ρ`** (the fixed point of the decoder:
the record decoded by a controller that decodes and acts in time order). -/
noncomputable def dec (ρ : lv.B.L → Bool) : A.C.L → Bool :=
  if h : ∃ κ, lv.roK κ ρ = κ then h.choose else 0

variable {lv}

theorem existsUnique_roK (hg : UGood A lv) (ρ : lv.B.L → Bool) : ∃! κ, lv.roK κ ρ = κ :=
  ATower.existsUnique_fix A.rk (fun κ => lv.roK κ ρ) fun κ κ' j h =>
    hg.ro κ κ' ρ ρ j h fun _ _ => rfl

theorem roK_dec (hg : UGood A lv) (ρ : lv.B.L → Bool) : lv.roK (lv.dec ρ) ρ = lv.dec ρ := by
  have h : ∃ κ, lv.roK κ ρ = κ := (existsUnique_roK hg ρ).exists
  rw [dec, dite_eq_left h]
  exact h.choose_spec

theorem roK_eq_iff (hg : UGood A lv) (ρ : lv.B.L → Bool) (κ : A.C.L → Bool) :
    lv.roK κ ρ = κ ↔ κ = lv.dec ρ :=
  ⟨fun h => (existsUnique_roK hg ρ).unique h (roK_dec hg ρ), fun h => h ▸ roK_dec hg ρ⟩

/-- **The decoded logical outcome of `j` depends only on the physical outcomes up to the block
of `j`.** -/
theorem dec_congr (hg : UGood A lv) {ρ ρ' : lv.B.L → Bool} (j : A.C.L)
    (h : ∀ t, A.rk (lv.own t) ≤ A.rk j → ρ t = ρ' t) : lv.dec ρ j = lv.dec ρ' j := by
  have key : ∀ n, ∀ i, A.rk i = n → A.rk i ≤ A.rk j → lv.dec ρ i = lv.dec ρ' i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi hij
      rw [← roK_dec hg ρ, ← roK_dec hg ρ']
      exact hg.ro _ _ _ _ i (fun i' hi' => ih _ (hi ▸ hi') i' rfl (by omega))
        fun t ht => h t (le_trans ht hij)
  exact key _ j rfl le_rfl

/-- **The bases applied by the controller are causal.** -/
theorem causal_dec (hg : UGood A lv) :
    CausalB lv.B (fun ρ => lv.basK (lv.dec ρ)) fun s => A.rk (lv.own s) where
  sorted := hg.sorted
  bas _ _ s h := hg.bas _ _ s fun i hi => dec_congr hg i fun t ht => h t (lt_of_le_of_lt ht hi)

variable [DecidableEq Out]

variable (lv) in
/-- **The physical outcome distribution of a level** under the Pauli faults `F`: the physical
record `ρ` has the Born probability of `ρ` on the input of the level, in the circuit with the
bases chosen on the logical record `dec ρ`; the outcome is the readout of `dec ρ`. -/
noncomputable def physLaw (F : lv.B.L → Fault) (x : Out) : ℝ :=
  ∑ ρ, if A.C.readout (lv.dec ρ) = x then recDistI (lv.slice (lv.dec ρ)) lv.inp F ρ else 0

/-- **The physical outcome distribution is a probability distribution.** -/
theorem isProbDist_physLaw [Fintype Out] (hg : UGood A lv) (F : lv.B.L → Fault) :
    IsProbDist (lv.physLaw F) where
  nonneg x := Finset.sum_nonneg fun ρ _ => by
    split_ifs
    · exact recDistI_nonneg (lv.slice (lv.dec ρ)) hg.inp.psd F ρ
    · exact le_rfl
  sum_eq_one := by
    unfold physLaw
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h := sum_adaptive_recDistI (causal_dec hg) lv.inp F
    rw [hg.inp.trace_eq, Complex.one_re] at h
    exact h

variable (lv) in
/-- The outcome distribution of a level with faults `G κ` depending on the logical record. -/
noncomputable def lawG (G : (A.C.L → Bool) → lv.B.L → Fault) (x : Out) : ℝ :=
  ∑ κ, if A.C.readout κ = x then bornLawI (lv.slice κ) lv.inp (G κ) κ else 0

/-- **With faults not depending on the logical record, `lawG` is the physical outcome
distribution.** -/
theorem lawG_const (hg : UGood A lv) (F : lv.B.L → Fault) :
    lv.lawG (fun _ => F) = lv.physLaw F := by
  funext x
  unfold lawG physLaw
  have e : ∀ κ, (if A.C.readout κ = x then bornLawI (lv.slice κ) lv.inp F κ else 0) =
      ∑ ρ, if κ = lv.dec ρ then
        (if A.C.readout κ = x then recDistI (lv.slice κ) lv.inp F ρ else 0) else 0 := by
    intro κ
    unfold bornLawI
    split_ifs with hx
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      by_cases hk : κ = lv.dec ρ
      · have h1 : lv.roK κ ρ = κ := (roK_eq_iff hg ρ κ).mpr hk
        rw [ite_eq_left h1, ite_eq_left hk]
      · have h1 : ¬ lv.roK κ ρ = κ := fun h => hk ((roK_eq_iff hg ρ κ).mp h)
        rw [ite_eq_right h1, ite_eq_right hk]
    · simp
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ (lv.dec ρ), ite_eq_left (Finset.mem_univ _)]

end ULevel

/-- **The overhead of the tower**: at most `2905 ^ l` times the locations of the circuit. -/
theorem card_ulevel_le (l : ℕ) :
    Fintype.card (ulevel A l).B.L ≤ 2905 ^ l * Fintype.card A.C.L :=
  card_loc_le_pow_mul (Loc := fun k => (ulevel A k).B.L)
    (fun k => card_ft_le false ((ulevel A k).slice 0)) l

/-! ### The noisy levels and the level reduction -/

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit of a level**: the realizations confined to `Φ` are the fault patterns
confined to `Φ` that may depend on the logical record, with a normalized outcome distribution
(those that do not depend on it are the physical ones, `ULevel.lawG_const`). -/
noncomputable def unoisy (lv : ULevel A) (hg : UGood A lv) : NoisyCircuit lv.B.L Out where
  Real Φ := {G : (A.C.L → Bool) → lv.B.L → Fault //
    (∀ κ l, l ∉ Φ → G κ l = 0) ∧ IsProbDist (lv.lawG G)}
  out G := lv.lawG G.val
  ideal := lv.lawG fun _ => 0
  isProbDist_out G := G.property.2
  isProbDist_ideal := by
    rw [ULevel.lawG_const hg]
    exact ULevel.isProbDist_physLaw hg 0
  out_empty G := by
    have : G.val = fun _ => 0 :=
      funext fun κ => funext fun l => G.property.1 κ l (Finset.notMem_empty l)
    change lv.lawG G.val = _
    rw [this]

/-- **Level reduction for universal circuits and the `[[25, 1, 5]]` code** (Lemma 14.5 and
Theorem 14.6 for the Born rule, `t = 2`): the next level and a level form a `LevelReduction`,
with the bad locations of Procedure 14.1 and the malignant triples of the exRecs. On every
logical record, `BS5Tower.bornLawI_ft` applies to the slice on that record and its encoded
input. -/
noncomputable def ulevelReduction (lv : ULevel A) (hg : UGood A lv) :
    LevelReduction (unoisy lv.next hg.next) (unoisy lv hg) where
  bad Φ := badS lv.B.nodup Φ
  malignant := (levelReduction false (lv.slice 0)).malignant
  sim {Φ} G := by
    have hS : ∀ κ, ∃ G' : lv.B.L → Fault, (∀ l, l ∉ badS lv.B.nodup Φ → G' l = 0) ∧
        bornLawI (lv.slice κ) lv.inp G' = bornLawI (lv.next.slice κ) lv.next.inp (G.val κ) := by
      intro κ
      obtain ⟨G', hG', h⟩ := bornLawI_ft false (lv.slice κ) (Φ := Φ) (G.property.1 κ)
      exact ⟨G', hG', (h lv.inp).symm⟩
    choose G' hG' hlaw using hS
    have he : lv.lawG G' = lv.next.lawG G.val := by
      funext x
      simp only [ULevel.lawG, hlaw]
    refine ⟨⟨G', fun κ => hG' κ, he ▸ G.property.2⟩, ?_⟩
    change lv.lawG G' = lv.next.lawG G.val
    exact he
  exists_disjoint_witness := (levelReduction false (lv.slice 0)).exists_disjoint_witness

/-- **The ideal outcome distribution of the tower is the adaptive Born law of the circuit.** -/
theorem unoisy_level_zero_ideal :
    (unoisy (ulevel A 0) (ugood_level 0)).ideal = A.bornLaw := by
  change (ulevel0 A).lawG (fun _ => 0) = _
  rw [ULevel.lawG_const (ugood_level0 A)]
  have hd : ∀ ρ, (ulevel0 A).dec ρ = ρ := fun ρ =>
    ((ULevel.roK_eq_iff (ugood_level0 A) ρ ρ).mp rfl).symm
  funext x
  unfold ULevel.physLaw UCirc.bornLaw
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [hd]
  rfl

/-! ### The threshold theorem -/

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for universal circuits with the `[[25, 1, 5]]` code** (`t = 2`, adversarial
form): for `0 ≤ p ≤ p_th = C(5785, 3) ^ (-1/2)` and every adversarial local stochastic Pauli
noise of rate at most `p` on the level `l` (fault patterns that may depend on the logical
record), the outcome distribution is within `|L| p_th (p / p_th) ^ (3 ^ l)` of the ideal
adaptive Born law of the circuit on its input. -/
theorem universal_statDist_le_of_advNoise {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold)
    (l : ℕ) (ν : AdvNoise (unoisy (ulevel A l) (ugood_level l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.bornLaw ≤
      Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (3 ^ l)) := by
  rw [← unoisy_level_zero_ideal]
  exact tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (ulevel A k).B.L) (A := 5785)
    (t := 2) (fun k => unoisy (ulevel A k) (ugood_level k))
    (fun k => ulevelReduction (ulevel A k) (ugood_level k)) two_ne_zero (by norm_num)
    (fun k j => (wir ((ulevel A k).slice 0).nodup).exRec (Le := ELab) (Lg := fun _ => Pos) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le ((ulevel A k).slice 0) j _) hp0 hp l ν hν

/-- **The physical noisy circuit of a level**: Pauli faults fixed in advance, confined to the
fault path, and the physical outcome distribution (the controller decoding in time order and
choosing the bases on the decoded record). -/
noncomputable def pnoisy (lv : ULevel A) (hg : UGood A lv) : NoisyCircuit lv.B.L Out where
  Real Φ := {F : lv.B.L → Fault // ∀ l, l ∉ Φ → F l = 0}
  out F := lv.physLaw F.val
  ideal := lv.physLaw 0
  isProbDist_out F := ULevel.isProbDist_physLaw hg F.val
  isProbDist_ideal := ULevel.isProbDist_physLaw hg 0
  out_empty F := by
    have : F.val = 0 := funext fun l => F.property l (Finset.notMem_empty l)
    change lv.physLaw F.val = _
    rw [this]

/-- **Theorem 14.7 for universal circuits on a distance-5 code, physical form** (`t = 2`): let
the Pauli faults on the level `l` of the tower be local stochastic of rate at most
`p ≤ p_th = C(5785, 3) ^ (-1/2)`. Then the physical outcome distribution of the level `l` (the
input encoded `l` times, the controller decoding in time order and choosing the transversal
measurement bases on the decoded record) is within `|L| p_th (p / p_th) ^ (3 ^ l)` of the ideal
adaptive Born law of the circuit. No hypothesis on the levels. -/
theorem universal_statDist_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (pnoisy (ulevel A l) (ugood_level l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (ulevel A l).physLaw (ν.real i).val x) A.bornLaw ≤
      Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (3 ^ l)) := by
  have hg := ugood_level (A := A) l
  let ν' : AdvNoise (unoisy (ulevel A l) hg) I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
        rw [ULevel.lawG_const hg]; exact ULevel.isProbDist_physLaw hg _⟩
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le }
  have h := universal_statDist_le_of_advNoise hp0 hp l ν' hν
  convert h using 2
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ν.w i * (ulevel A l).lawG (fun _ => (ν.real i).val) x
  rw [ULevel.lawG_const hg]

/-- **Theorem 10.4 for universal circuits with the `[[25, 1, 5]]` code**: every rate below
`p_th = C(5785, 3) ^ (-1/2)` is tolerated by the tower. -/
theorem universal_toleratesRate {p : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (ulevel A k).B.L) I
      (fun k => unoisy (ulevel A k) (ugood_level k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (ulevel A k).B.L) (A := 5785) (t := 2)
    (I := I) (fun k => unoisy (ulevel A k) (ugood_level k))
    (fun k => ulevelReduction (ulevel A k) (ugood_level k)) two_ne_zero (by norm_num)
    (fun k j => (wir ((ulevel A k).slice 0).nodup).exRec (Le := ELab) (Lg := fun _ => Pos) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le ((ulevel A k).slice 0) j _) hp0 hp

end Univ

/-! ### The line conversion and the compact `FT(C)` from any initial point -/

section LineInit

variable {Out : Type}

/-- The record from a point is the record from `0` plus the ideal record of the point. -/
theorem grecord_split (C : Circuit Out) (x z : C.Q → Bool) (F : C.L → Fault)
    (ω : C.L → Bool) : grecord C x z F ω = C.record F ω + grecord C x z 0 0 := by
  have e1 : ∀ (β : C.L → Bool) (G : C.L → PF) (v : C.Q → Bool),
      run β C.prog G ω ⟨v, 0⟩ = run β C.prog G ω 0 + run β C.prog 0 0 ⟨v, 0⟩ := by
    intro β G v
    have e : (0 : PSt C.Q C.L) + ⟨v, 0⟩ = ⟨v, 0⟩ := by ext q <;> simp
    have := run_add β C.prog G 0 ω 0 (0 : PSt C.Q C.L) ⟨v, 0⟩
    rw [add_zero, add_zero, e] at this
    exact this
  funext l
  simp only [grecord, grec, grun, Circuit.record, Circuit.xRun, Circuit.zRun, Pi.add_apply]
  split_ifs
  · rw [e1]
    rfl
  · rw [e1]
    rfl

theorem ext_zero {α X : Type} [DecidableEq α] [Zero X] {S : Finset α} :
    CSSLine.ext (S := S) (fun _ => (0 : X)) = 0 := by
  funext y
  unfold CSSLine.ext
  split_ifs <;> rfl

/-- **The converted circuit propagates an initial frame as the circuit**: at the main
locations, the ideal record from a point is that of `D`. -/
theorem conv_frame (D : Circuit Out) {path : D.Q → D.Q → List D.Q}
    (hpath : CSSLine.PathOK path D.prog) (c : Bool) (β : D.L → Bool) (v : D.Q → Bool)
    (l : D.L) :
    (run (fun y : (CSSLine.conv D path).L => CSSLine.bas β c y.val) (CSSLine.conv D path).prog 0 0
      ⟨v, 0⟩).r (CSSLine.main D path l) = (run β D.prog 0 0 ⟨v, 0⟩).r l := by
  have h1 := (CSSLine.relS_run_pmap (fun y : (CSSLine.conv D path).L => CSSLine.bas β c y.val)
    0 0 (CSSLine.rawProg path D.prog)
    (fun _ hy => List.mem_toFinset.mpr (List.mem_map_of_mem hy))
    (s := ⟨v, 0⟩) (s₀ := ⟨v, 0⟩) ⟨rfl, fun _ => rfl⟩).2 (CSSLine.main D path l)
  refine h1.trans ?_
  have hβ : ∀ x ∈ CSSLine.rawProg path D.prog,
      CSSLine.ext (fun y : (CSSLine.conv D path).L => CSSLine.bas β c y.val) x.1 =
        CSSLine.bas β c x.1 ∧
        CSSLine.ext (0 : (CSSLine.conv D path).L → PF) x.1 = (0 : CSSLine.RL D.L D.Q → PF) x.1 ∧
        CSSLine.ext (0 : (CSSLine.conv D path).L → Bool) x.1 =
          (0 : CSSLine.RL D.L D.Q → Bool) x.1 := by
    intro x hx
    have hm : x.1 ∈ CSSLine.Lab D path := List.mem_toFinset.mpr (List.mem_map_of_mem hx)
    refine ⟨?_, ?_, ?_⟩ <;> unfold CSSLine.ext <;> simp only [hm, ↓reduceDIte] <;> rfl
  refine (congrArg (fun s : PSt D.Q (CSSLine.RL D.L D.Q) => s.r (l, none))
    (run_congr hβ ⟨v, 0⟩)).trans ?_
  exact (CSSLine.run_rawProg_ideal β c path 0 D.prog hpath ⟨rfl, fun _ => rfl⟩).2 l

/-- The circuit `D` with the identity readout (its record). -/
abbrev recC (D : Circuit Out) : Circuit (D.L → Bool) := reb D D.basis id

/-- **The conversion from every initial point**: for faults `F` of the converted circuit
confined to `Φ` there are faults `G` of `D` on the parents of `Φ` such that from every point
`(v, z)` the outcome of the converted circuit is that of `D` from the same point, with the tape of
the main locations. -/
theorem conv_simE (D : Circuit Out) {path : D.Q → D.Q → List D.Q} {ok : D.L → D.L → Prop}
    (hpath : CSSLine.PathOK path D.prog) (hatt : CSSLine.AttOK path D.prog ok)
    {Φ : Finset (CSSLine.conv D path).L} {F : (CSSLine.conv D path).L → Fault}
    (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : D.L → Fault, (∀ l, l ∉ Φ.biUnion (fun y => CSSLine.parents D.prog ok y.val) →
      G l = 0) ∧ ∀ (v z : D.Q → Bool) ω,
        (CSSLine.conv D path).readout (grecord (CSSLine.conv D path) v z F ω) =
          D.readout (grecord D v z G (CSSLine.tapeHom D path ω)) := by
  obtain ⟨G, hG, hout⟩ := CSSLine.exists_outcome (recC D) hpath hatt (Φ := Φ) hF
  refine ⟨G, hG, fun v z ω => ?_⟩
  have hrec : ∀ l, (CSSLine.conv D path).record F ω (CSSLine.main D path l) =
      D.record G (CSSLine.tapeHom D path ω) l := fun l => congrFun (hout ω) l
  change D.readout _ = _
  congr 1
  funext l
  rw [grecord_split (CSSLine.conv D path) v z F ω, grecord_split D v z G]
  change (CSSLine.conv D path).record F ω (CSSLine.main D path l) +
    grecord (CSSLine.conv D path) v z 0 0 (CSSLine.main D path l) = _
  rw [hrec, Pi.add_apply]
  congr 1
  simp only [grecord, grec, grun]
  have hb : (CSSLine.conv D path).basis (CSSLine.main D path l) = D.basis l := rfl
  rw [hb]
  split_ifs
  · have := conv_frame D hpath true (fun l => !D.basis l) z l
    refine Eq.trans ?_ this
    congr 1
    refine congrArg (fun β => (run β _ _ _ _)) ?_
    funext y
    exact CSSLine.not_bas _ _ _
  · exact conv_frame D hpath false D.basis v l

/-- **The compact `FT(C)` from a point** is `FT(C)` from the point read on the sites. -/
theorem ftC_grecord (o : Bool) (C : Circuit Out) (X Z : C.Q × Fin 26 → Bool)
    (F : Site C.prog → Fault) (ω : Site C.prog → Bool) :
    grecord (BS5Line.ftC o C) X Z F ω =
      grecord (ft o C) (X ∘ BS5Line.σB C.prog) (Z ∘ BS5Line.σB C.prog) F ω := by
  have hrel : ∀ W : C.Q × Fin 26 → Bool, BS5Line.RelO (BS5Line.σB C.prog) BS5Line.occ₀
      (⟨W, 0⟩ : PSt (C.Q × Fin 26) (Site C.prog))
      (⟨W ∘ BS5Line.σB C.prog, 0⟩ : PSt (BQ C.prog) (Site C.prog)) := by
    intro W
    refine ⟨rfl, fun b a h => ?_⟩
    have hσ : BS5Line.σB C.prog a = b := (BS5Line.relO_occ₀ (P := C.prog)).2 b a h |>.1
    exact ⟨hσ, by simp [hσ]⟩
  have h := fun β F' W => (BS5Line.relO_run (BS5Line.σB C.prog) β F' ω (ftProg C.prog)
    ((BS5Line.goodOps_ftProg (P := C.prog)) _ BS5Line.invD_occ₀).1 (hrel W)).1
  funext s
  simp only [grecord, grec, grun]
  change (if (ft o C).basis s then _ else _) = (if (ft o C).basis s then _ else _)
  split_ifs
  · exact congrFun (h _ _ Z) s
  · exact congrFun (h _ _ X) s

end LineInit

/-! ### The compact encoder and the line level on encoded inputs -/

section LineBorn

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The sites of a compact block**: the data qubit `p` on the site `1 + idx p`, the ancilla on
the site `0` (as `BS5Line.σB`). -/
def τc (Q : Type) : (Q × Pos) ⊕ Q ≃ Q × Fin 26 where
  toFun
    | .inl (q, p) => (q, (BS5Line.idx p).succ)
    | .inr q => (q, 0)
  invFun x := if h : x.2 = 0 then .inr x.1 else .inl (x.1, BS5Line.idx.symm (x.2.pred h))
  left_inv := by
    rintro (⟨q, p⟩ | q)
    · simp [Fin.succ_ne_zero]
    · simp
  right_inv := by
    rintro ⟨q, i⟩
    by_cases h : i = 0
    · subst h; simp
    · simp [h]

/-- **The compact encoder**: the encoder `encW` with one ancilla per block, on the sites of the
compact block. -/
noncomputable def encWc (o : Bool) : Matrix (Q × Fin 26 → F2) (Q → F2) ℂ :=
  Matrix.of fun A u => encW (Q := Q) Q o (A ∘ τc Q) u

theorem sum_comp_τc {M : Type} [AddCommMonoid M] (f : ((Q × Pos) ⊕ Q → F2) → M) :
    ∑ A : Q × Fin 26 → F2, f (A ∘ τc Q) = ∑ B : (Q × Pos) ⊕ Q → F2, f B :=
  Fintype.sum_equiv (Equiv.arrowCongr (τc Q).symm (Equiv.refl F2)) _ _ fun A => by
    simp [Equiv.arrowCongr, Function.comp_def]

theorem encWc_isometry (o : Bool) : (encWc (Q := Q) o)ᴴ * encWc (Q := Q) o = 1 := by
  have h := encW_isometry (Q := Q) Q o
  ext u v
  have h' := congrFun (congrFun h u) v
  rw [Matrix.mul_apply] at h' ⊢
  rw [← h']
  simp only [conjTranspose_apply, encWc, Matrix.of_apply]
  exact sum_comp_τc (fun B => star (encW (Q := Q) Q o B u) * encW Q o B v)

omit [DecidableEq Q] in
/-- A phase-point operator read on the compact sites. -/
theorem ppoB_comp (X Z : (Q × Pos) ⊕ Q → Bool) (A B : Q × Fin 26 → F2) :
    ppoB (X ∘ (τc Q).symm) (Z ∘ (τc Q).symm) A B = ppoB X Z (A ∘ τc Q) (B ∘ τc Q) := by
  simp only [ppoB, ppo_apply]
  have hB : (B = toF (X ∘ (τc Q).symm)) ↔ (B ∘ τc Q = toF X) := by
    constructor
    · rintro rfl; funext i; simp [toF]
    · intro h; funext i
      have := congrFun h ((τc Q).symm i)
      simpa [toF] using this
  by_cases hb : B ∘ τc Q = toF X
  · rw [ite_eq_left (hB.mpr hb), ite_eq_left hb]
    congr 1
    simp only [dotProduct, Pi.add_apply, toF_apply, Function.comp_apply]
    exact Fintype.sum_equiv (τc Q).symm _ _ fun i => by simp
  · rw [ite_eq_right (fun h => hb (hB.mp h)), ite_eq_right hb]

/-- **An encoded phase point on the compact sites.** -/
noncomputable def encPtC (o : Bool) (x z : Q → Bool) :
    Matrix (Q × Fin 26 → F2) (Q × Fin 26 → F2) ℂ :=
  ((#(VX Q o x) * (#(CZ z) * 2 ^ Fintype.card Q) : ℕ) : ℂ)⁻¹ •
    ∑ X ∈ VX Q o x, ∑ c ∈ CZ z, ∑ a : Q → Bool,
      ppoB (X ∘ (τc Q).symm) (Zof Q o c a ∘ (τc Q).symm)

theorem encWc_ppo (o : Bool) (x z : Q → Bool) :
    encWc (Q := Q) o * ppoB x z * (encWc (Q := Q) o)ᴴ = encPtC o x z := by
  ext A B
  have h := congrFun (congrFun (encW_ppo (Q := Q) Q o x z) (A ∘ τc Q)) (B ∘ τc Q)
  have e1 : (encWc (Q := Q) o * ppoB x z * (encWc (Q := Q) o)ᴴ) A B =
      (encW (Q := Q) Q o * ppoB x z * (encW (Q := Q) Q o)ᴴ) (A ∘ τc Q) (B ∘ τc Q) := rfl
  rw [e1, h]
  simp only [encPt, encPtC, Matrix.smul_apply, Matrix.sum_apply, ppoB_comp]

end LineBorn

section LineLevel

variable {Out : Type} {N : ℕ}

/-- **One level on the line**: the compact `FT(C)` placed on the line by `e26 e` and converted by
SWAP gates (`BS5Line`, `CSSLine.lineConv`), as a reducible definition. -/
noncomputable abbrev lineR (C : Circuit Out) (e : C.Q ≃ Fin N) : Circuit Out where
  Q := C.Q × Fin 26
  L := CSSLine.Lab (BS5Line.ftC false C) (LineBitTower.linePath (BS5Line.e26 e))
  prog := (CSSLine.lineConv (BS5Line.ftC false C) (BS5Line.e26 e)).prog
  nodup := (CSSLine.lineConv (BS5Line.ftC false C) (BS5Line.e26 e)).nodup
  complete := (CSSLine.lineConv (BS5Line.ftC false C) (BS5Line.e26 e)).complete
  basis := (CSSLine.lineConv (BS5Line.ftC false C) (BS5Line.e26 e)).basis
  readout := (CSSLine.lineConv (BS5Line.ftC false C) (BS5Line.e26 e)).readout

/-- The parents of the faults of the line circuit (`CSSLine.parents`). -/
noncomputable abbrev lpar (C : Circuit Out) (e : C.Q ≃ Fin N) (Φ : Finset (lineR C e).L) :
    Finset (Site C.prog) :=
  Φ.biUnion fun y => CSSLine.parents (BS5Line.ftC false C).prog CSSLine.SameCell y.val

/-- **The line level from every encoded point**: the outcome of the line circuit from a compact
point is that of `C` from the logical point, with faults confined to the bad locations of the
parents of the faults. -/
theorem exists_simLine (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : CSSLine.LineNN e C.prog)
    {Φ : Finset (lineR C e).L} {F : (lineR C e).L → Fault} (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup (lpar C e Φ) → G l = 0) ∧
      ∃ (π : ((lineR C e).L → Bool) →+ (C.L → Bool)), Function.Surjective π ∧
        ∃ h : C.L → Bool, ∀ (x z : C.Q → Bool) (X Z : (C.Q × Pos) ⊕ C.Q → Bool),
          EncP false x X → EncP true z Z → ∀ ω,
            (lineR C e).readout (grecord (lineR C e) (X ∘ (τc C.Q).symm)
              (Z ∘ (τc C.Q).symm) F ω) = C.readout (grecord C x z G (π ω + h)) := by
  obtain ⟨G1, hG1, hconv⟩ := conv_simE (BS5Line.ftC false C)
    (CSSLine.pathOK_linePath (BS5Line.e26 e) _) (BS5Line.attOK e hNN) (Φ := Φ) hF
  obtain ⟨G2, hG2, h, hsim⟩ := exists_simE false C (Φ := lpar C e Φ) (F := G1) hG1
  refine ⟨G2, hG2, (piHom C.prog C.basis false).comp
    (CSSLine.tapeHom (BS5Line.ftC false C) (LineBitTower.linePath (BS5Line.e26 e))),
    (piHom_surjective C.basis false).comp (CSSLine.tapeHom_surjective _ _), h,
    fun x z X Z hX hZ ω => ?_⟩
  have hdata : ∀ W : (C.Q × Pos) ⊕ C.Q → Bool, ∀ q,
      blkW ((W ∘ (τc C.Q).symm) ∘ BS5Line.σB C.prog) q = blkW W q := by
    intro W q
    funext p
    simp only [blkW, Function.comp_apply]
    congr 1
    exact (τc C.Q).symm_apply_apply (.inl (q, p))
  have hX' : EncP false x ((X ∘ (τc C.Q).symm) ∘ BS5Line.σB C.prog) := fun q => by
    rw [hdata]; exact hX q
  have hZ' : EncP (!false) z ((Z ∘ (τc C.Q).symm) ∘ BS5Line.σB C.prog) := fun q => by
    rw [hdata]; exact hZ q
  have h1 := hconv (X ∘ (τc C.Q).symm) (Z ∘ (τc C.Q).symm) ω
  have h2 := hsim x z _ _ hX' hZ'
    (CSSLine.tapeHom (BS5Line.ftC false C) (LineBitTower.linePath (BS5Line.e26 e)) ω)
  refine h1.trans ?_
  exact (congrArg (ft false C).readout (ftC_grecord false C _ _ _ _)).trans h2

/-- **The compact encoded input** of the line level. -/
noncomputable def encodeC (C : Circuit Out) (e : C.Q ≃ Fin N)
    (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) : Matrix ((lineR C e).Q → F2) ((lineR C e).Q → F2) ℂ :=
  encWc (Q := C.Q) false * ρ * (encWc (Q := C.Q) false)ᴴ

theorem isDensity_encodeC (C : Circuit Out) (e : C.Q ≃ Fin N)
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) :
    MTower.IsDensity (encodeC C e ρ) where
  psd := hρ.psd.mul_mul_conjTranspose_same _
  trace_eq := by
    rw [encodeC, Matrix.trace_mul_comm, ← Matrix.mul_assoc, encWc_isometry, Matrix.one_mul,
      hρ.trace_eq]

theorem encodeC_eq (C : Circuit Out) (e : C.Q ≃ Fin N) (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    encodeC C e ρ =
      ∑ x : C.Q → Bool, ∑ z : C.Q → Bool, ppCoef ρ x z • encPtC (Q := C.Q) false x z := by
  rw [encodeC]
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, encWc_ppo]

/-- **Lemma 14.5 and Theorem 14.6 for the line level, on every input, in the Born rule**: for
Pauli faults `F` of the line circuit confined to `Φ` there are Pauli faults `G` of `C` confined
to the bad locations of the parents of `Φ` such that, for every input `ρ`, the Born-rule outcome
distribution of the line circuit on the compact encoded input is that of `C` on `ρ`. -/
theorem bornLawI_line [DecidableEq Out] (C : Circuit Out) (e : C.Q ≃ Fin N)
    (hNN : CSSLine.LineNN e C.prog) {Φ : Finset (lineR C e).L} {F : (lineR C e).L → Fault}
    (hF : ∀ y, y ∉ Φ → F y = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup (lpar C e Φ) → G l = 0) ∧
      ∀ ρ, bornLawI (lineR C e) (encodeC C e ρ) F = bornLawI C ρ G := by
  obtain ⟨G, hG, π, hπ, h, hsim⟩ := exists_simLine C e hNN hF
  refine ⟨G, hG, fun ρ => funext fun out => ?_⟩
  rw [bornLawI_eq_wtr, bornLawI_eq_wtr, encodeC_eq]
  conv_rhs => rw [← sum_ppCoef_smul ρ]
  congr 1
  rw [wtr_finsum, wtr_finsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wtr_sum, wtr_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  set W := wtr C G (fun r => if C.readout r = out then 1 else 0) (ppoB x z)
  have hpt : ∀ X ∈ VX C.Q false x, ∀ c ∈ CZ z, ∀ a : C.Q → Bool,
      wtr (lineR C e) F (fun r => if (lineR C e).readout r = out then 1 else 0)
        (ppoB (X ∘ (τc C.Q).symm) (Zof C.Q false c a ∘ (τc C.Q).symm)) = W := by
    intro X hX c hc a
    have hX' : EncP false x X := by
      simp only [VX, mem_filter, mem_univ, true_and] at hX
      exact hX.2
    rw [wtr_ppoB, show W = _ from wtr_ppoB C G _ x z]
    have e1 := lawOf_eq_avg (fun ω => (lineR C e).readout (grecord (lineR C e)
      (X ∘ (τc C.Q).symm) (Zof C.Q false c a ∘ (τc C.Q).symm) F ω)) out
    have e2 := lawOf_eq_avg (fun τ => C.readout (grecord C x z G τ)) out
    rw [← e1, ← e2]
    refine congrArg Complex.ofReal ?_
    have e3 : (fun ω => (lineR C e).readout (grecord (lineR C e)
        (X ∘ (τc C.Q).symm) (Zof C.Q false c a ∘ (τc C.Q).symm) F ω)) =
        fun ω => C.readout (grecord C x z G (π ω + h)) :=
      funext fun ω => hsim x z X _ hX' (encP_Zof C.Q false hc a) ω
    rw [e3]
    exact congrFun (lawOf_comp_add π hπ h fun τ => C.readout (grecord C x z G τ)) out
  have eX : ∀ X ∈ VX C.Q false x, wtr (lineR C e) F
      (fun r => if (lineR C e).readout r = out then 1 else 0)
      (∑ c ∈ CZ z, ∑ a : C.Q → Bool,
        ppoB (X ∘ (τc C.Q).symm) (Zof C.Q false c a ∘ (τc C.Q).symm)) =
      (#(CZ z) : ℂ) * ((2 : ℂ) ^ Fintype.card C.Q * W) := by
    intro X hX
    rw [wtr_finsum]
    have ec : ∀ c ∈ CZ z, wtr (lineR C e) F
        (fun r => if (lineR C e).readout r = out then 1 else 0)
        (∑ a : C.Q → Bool, ppoB (X ∘ (τc C.Q).symm) (Zof C.Q false c a ∘ (τc C.Q).symm)) =
        (2 : ℂ) ^ Fintype.card C.Q * W := by
      intro c hc
      rw [wtr_finsum, Finset.sum_congr rfl fun a _ => hpt X hX c hc a, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
      push_cast
      rfl
    rw [Finset.sum_congr rfl ec, Finset.sum_const, nsmul_eq_mul]
  rw [encPtC, wtr_smul, wtr_finsum, Finset.sum_congr rfl eX, Finset.sum_const, nsmul_eq_mul]
  have hpos : (0 : ℕ) < #(VX C.Q false x) * (#(CZ z) * 2 ^ Fintype.card C.Q) := by
    refine Nat.mul_pos ?_ (Nat.mul_pos (Finset.card_pos.mpr ⟨fun q k => z q && decide (k = 0),
      by simp only [CZ, mem_filter, mem_univ, true_and]; exact fun q => sum_line_single (z q)⟩)
      (by positivity))
    rw [card_VX]
    exact card_VX_pos C.Q false
  have hne : ((#(VX C.Q false x) * (#(CZ z) * 2 ^ Fintype.card C.Q) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have key : ∀ a b c w : ℂ, a * (b * c) ≠ 0 → (a * (b * c))⁻¹ * (a * (b * (c * w))) = w := by
    intro a b c w hn
    rw [show a * (b * (c * w)) = a * (b * c) * w by ring, ← mul_assoc, inv_mul_cancel₀ hn,
      one_mul]
  push_cast at hne ⊢
  exact key _ _ _ _ hne

end LineLevel

/-! ### The universal tower on a single line -/

section ULineTower

variable {Out : Type} {N : ℕ}

theorem pairwise_rawProg {Q L : Type} [DecidableEq Q] (path : Q → Q → List Q)
    (P : List (L × Op Q)) (f : L → ℕ) (hs : P.Pairwise fun x y => f x.1 ≤ f y.1) :
    (CSSLine.rawProg path P).Pairwise fun x y => f x.1.1 ≤ f y.1.1 := by
  unfold CSSLine.rawProg
  rw [List.pairwise_flatMap]
  refine ⟨fun x _ => ?_, hs.imp fun {x y} hxy a ha b hb => ?_⟩
  · refine List.Pairwise.imp_of_mem ?_ (List.pairwise_of_forall (R := fun _ _ => True)
      (fun _ _ => trivial))
    intro a b ha hb _
    rw [(CSSLine.mem_labB ha).1, (CSSLine.mem_labB hb).1]
  · rw [(CSSLine.mem_labB ha).1, (CSSLine.mem_labB hb).1]
    exact hxy

/-- The program of the line level is sorted by the rank of the owners. -/
theorem pairwise_lineProg (C : Circuit Out) (e : C.Q ≃ Fin N) (f : Site C.prog → ℕ)
    (hs : (ftProg C.prog).Pairwise fun x y => f x.1 ≤ f y.1) :
    (lineR C e).prog.Pairwise fun x y => f x.1.val.1 ≤ f y.1.val.1 := by
  have hs' : (BS5Line.ftC false C).prog.Pairwise fun x y => f x.1 ≤ f y.1 := by
    exact List.Pairwise.map _ (fun _ _ h => h) hs
  exact List.Pairwise.pmap (pairwise_rawProg _ _ f hs') _ fun _ _ _ _ h => h

variable {A : UCirc Out}

namespace ULevel

/-- **The next level on the line**: the line conversion of the compact `FT` of the level, the
block `q` on the sites `26 e(q), …, 26 e(q) + 25`, its input encoded once more. -/
noncomputable def lnext (lv : ULevel A) (e : lv.B.Q ≃ Fin N) : ULevel A where
  B := lineR (lv.slice 0) e
  basK κ := (lineR (lv.slice κ) e).basis
  roK κ := (lineR (lv.slice κ) e).readout
  own y := lv.own (owner lv.B.prog y.val.1)
  inp := encWc (Q := lv.B.Q) false * lv.inp * (encWc (Q := lv.B.Q) false)ᴴ

theorem slice_lnext (lv : ULevel A) (e : lv.B.Q ≃ Fin N) (κ : A.C.L → Bool) :
    (lv.lnext e).slice κ = lineR (lv.slice κ) e := rfl

end ULevel

theorem UGood.lnext {lv : ULevel A} (hg : UGood A lv) (e : lv.B.Q ≃ Fin N) :
    UGood A (lv.lnext e) where
  bas κ κ' y h := by
    change CSSLine.bas _ false y.val = CSSLine.bas _ false y.val
    unfold CSSLine.bas
    split_ifs
    · rfl
    · exact hg.ft_bas κ κ' y.val.1 h
  sorted := pairwise_lineProg (lv.slice 0) e (fun s => A.rk (lv.own (owner lv.B.prog s)))
    (pairwise_ftProg (f := fun l => A.rk (lv.own l)) hg.sorted)
  ro κ κ' ρ ρ' i hκ hρ := by
    change (ft false (lv.slice κ)).readout _ i = (ft false (lv.slice κ')).readout _ i
    exact hg.ft_ro κ κ' _ _ i hκ fun t ht => hρ _ ht
  inp := isDensity_encodeC (lv.slice 0) e hg.inp

variable (A) in
/-- A level of the line tower with its placement on the line. -/
structure ULine where
  /-- The level. -/
  lv : ULevel A
  /-- The number of sites. -/
  N : ℕ
  /-- The site of every qubit. -/
  e : lv.B.Q ≃ Fin N

/-- **One step of the line tower.** -/
noncomputable def ULine.step (X : ULine A) : ULine A where
  lv := X.lv.lnext X.e
  N := X.N * 26
  e := BS5Line.e26 X.e

variable (A) in
/-- **The universal `[[25, 1, 5]]` tower on a single line**: the logical circuit, placed on the
line by `e₀`, at level `0`; at level `k + 1` the line conversion of the compact `FT` of the
level `k`, with its bases chosen on the logical record and its input encoded once more. -/
noncomputable def ultower {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) : ℕ → ULine A
  | 0 => ⟨ulevel0 A, N₀, e₀⟩
  | k + 1 => (ultower e₀ k).step

theorem ugood_ultower {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) :
    ∀ k, UGood A (ultower A e₀ k).lv
  | 0 => ugood_level0 A
  | k + 1 => (ugood_ultower e₀ k).lnext _

/-- **Every level of the line tower acts on neighbours of the line.** -/
theorem lineNN_ultower {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : CSSLine.LineNN e₀ A.C.prog) :
    ∀ k, CSSLine.LineNN (ultower A e₀ k).e (ultower A e₀ k).lv.B.prog
  | 0 => h0
  | k + 1 => CSSLine.isNN_lineConv (BS5Line.ftC false ((ultower A e₀ k).lv.slice 0))
      (BS5Line.e26 (ultower A e₀ k).e)

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction on the line for universal circuits** (Gottesman, Section 15.2.2, `t = 2`):
the next level of the line tower and a level form a `LevelReduction`, with the bad locations and
malignant sets of `BS5Line.lineLevelReduction` (a SWAP fault is charged to at most two parents in
one cell). On every logical record, `BS5Tower.bornLawI_line` applies to the slice. -/
noncomputable def ulineReduction (X : ULine A) (hg : UGood A X.lv)
    (hNN : CSSLine.LineNN X.e X.lv.B.prog) :
    LevelReduction (unoisy X.step.lv (hg.lnext X.e)) (unoisy X.lv hg) where
  bad Φ := (BS5Line.lineLevelReduction (X.lv.slice 0) X.e hNN).bad Φ
  malignant := (BS5Line.lineLevelReduction (X.lv.slice 0) X.e hNN).malignant
  sim {Φ} G := by
    have hS : ∀ κ, ∃ G' : X.lv.B.L → Fault,
        (∀ l, l ∉ (BS5Line.lineLevelReduction (X.lv.slice 0) X.e hNN).bad Φ → G' l = 0) ∧
        bornLawI (X.lv.slice κ) X.lv.inp G' =
          bornLawI (X.step.lv.slice κ) X.step.lv.inp (G.val κ) := by
      intro κ
      obtain ⟨G', hG', h⟩ := bornLawI_line (X.lv.slice κ) X.e hNN (Φ := Φ) (G.property.1 κ)
      exact ⟨G', hG', (h X.lv.inp).symm⟩
    choose G' hG' hlaw using hS
    have he : X.lv.lawG G' = X.step.lv.lawG G.val := by
      funext x
      simp only [ULevel.lawG, hlaw]
    refine ⟨⟨G', fun κ => hG' κ, he ▸ G.property.2⟩, ?_⟩
    change X.lv.lawG G' = X.step.lv.lawG G.val
    exact he
  exists_disjoint_witness :=
    (BS5Line.lineLevelReduction (X.lv.slice 0) X.e hNN).exists_disjoint_witness

variable {I : Type} [Fintype I]

theorem ultower_levelReduces {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : CSSLine.LineNN e₀ A.C.prog)
    (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    LevelReduces I (unoisy (ultower A e₀ (k + 1)).lv (ugood_ultower e₀ (k + 1)))
      (unoisy (ultower A e₀ k).lv (ugood_ultower e₀ k)) q (BS5Line.lineConstQ * q ^ 2) :=
  (ulineReduction (ultower A e₀ k) (ugood_ultower e₀ k) (lineNN_ultower e₀ h0 k)).levelReduces
    fun j => BS5Line.enumerator_lineLevelReduction_le ((ultower A e₀ k).lv.slice 0)
      (ultower A e₀ k).e (lineNN_ultower e₀ h0 k) hq0 hq1 j

theorem unoisy_ultower_zero_ideal {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) :
    (unoisy (ultower A e₀ 0).lv (ugood_ultower e₀ 0)).ideal = A.bornLaw :=
  unoisy_level_zero_ideal

/-- **The threshold theorem for universal circuits on a single line** (Gottesman,
Section 15.2.2, `[[25, 1, 5]]` Bacon–Shor code, `t = 2`; adversarial form). Let `A` be a CSS
circuit with causal adaptive bases on an input density matrix (magic states and `|Y⟩` states
allowed), whose `CNOT`s act on neighbours of a line. In the line tower (every level the SWAP
conversion of the compact `FT` of the level below, input encoded once more per level), under
every adversarial local stochastic Pauli noise of rate at most `p ≤ 1 / c`,
`c = C(5785, 3) · (1440 · 151)³`, with fault patterns that may depend on the logical record, the
outcome distribution of the level `l` is within `T (c p)^(2^l) / c` of the ideal adaptive Born
law of `A`. -/
theorem uline_statDist_le_of_advNoise {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
    (h0 : CSSLine.LineNN e₀ A.C.prog) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / BS5Line.lineConstQ)
    (l : ℕ) (ν : AdvNoise (unoisy (ultower A e₀ l).lv (ugood_ultower e₀ l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.bornLaw ≤
      Fintype.card A.C.L * ((BS5Line.lineConstQ * p) ^ (2 ^ l) / BS5Line.lineConstQ) := by
  have hc : 0 < BS5Line.lineConstQ := zero_lt_one.trans_le BS5Line.one_le_lineConstQ
  have hp1 : p ≤ 1 := hp.trans ((div_le_one hc).mpr BS5Line.one_le_lineConstQ)
  rw [← unoisy_ultower_zero_ideal e₀]
  exact totalVariationDistance_out_ideal_le_of_levelReduces_sq (Loc := fun k => (ultower A e₀
      k).lv.B.L)
    (fun k => unoisy (ultower A e₀ k).lv (ugood_ultower e₀ k)) hc hp0 hp
    (fun k q hq hqp => ultower_levelReduces e₀ h0 k hq (hqp.trans hp1)) l ν hν

/-- **The threshold theorem for universal circuits on a single line, physical form**: the
Pauli faults on the level `l` are fixed in advance (local stochastic of rate at most
`p ≤ 1 / c`), and the controller decodes in time order and chooses the transversal measurement
bases on the decoded record. -/
theorem uline_statDist_le {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : CSSLine.LineNN e₀ A.C.prog)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / BS5Line.lineConstQ) (l : ℕ)
    (ν : AdvNoise (pnoisy (ultower A e₀ l).lv (ugood_ultower e₀ l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (ultower A e₀ l).lv.physLaw (ν.real i).val x)
        A.bornLaw ≤
      Fintype.card A.C.L * ((BS5Line.lineConstQ * p) ^ (2 ^ l) / BS5Line.lineConstQ) := by
  have hg := ugood_ultower e₀ l
  let ν' : AdvNoise (unoisy (ultower A e₀ l).lv hg) I :=
    { w := ν.w
      w_nonneg := ν.w_nonneg
      w_sum := ν.w_sum
      path := ν.path
      real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property, by
        rw [ULevel.lawG_const hg]; exact ULevel.isProbDist_physLaw hg _⟩
      rate := ν.rate
      sum_superset_le := ν.sum_superset_le }
  have h := uline_statDist_le_of_advNoise e₀ h0 hp0 hp l ν' hν
  convert h using 2
  funext x
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = ν.w i * (ultower A e₀ l).lv.lawG (fun _ => (ν.real i).val) x
  rw [ULevel.lawG_const hg]

/-- **Every rate `p` with `c p < 1` is tolerated by the universal line tower**,
`c = C(5785, 3) · (1440 · 151)³`; in particular every `p ≤ 10⁻²⁷`. -/
theorem uline_toleratesRate {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : CSSLine.LineNN e₀ A.C.prog)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 10 ^ 27) :
    ToleratesRate (Loc := fun k => (ultower A e₀ k).lv.B.L) I
      (fun k => unoisy (ultower A e₀ k).lv (ugood_ultower e₀ k)) p := by
  have hp1 : p ≤ 1 := hp.trans (by norm_num)
  have hθ : BS5Line.lineConstQ * p < 1 := by
    rw [BS5Line.lineConstQ_eq]
    have : (32250287420 * 217440 ^ 3 : ℝ) * p ≤ 32250287420 * 217440 ^ 3 * (1 / 10 ^ 27) :=
      mul_le_mul_of_nonneg_left hp (by norm_num)
    refine this.trans_lt ?_
    norm_num
  refine toleratesRate_of_levelReduces (Loc := fun k => (ultower A e₀ k).lv.B.L)
    (fun k => unoisy (ultower A e₀ k).lv (ugood_ultower e₀ k)) (c := BS5Line.lineConstQ) (t := 1)
    (zero_le_one.trans BS5Line.one_le_lineConstQ) hp0 (by rwa [pow_one]) fun k q hq hqp => ?_
  exact ultower_levelReduces e₀ h0 k hq (hqp.trans hp1)

end ULineTower

/-! ### Universal circuits laid out on the line by SWAP gates -/

section Localize

variable {Out : Type}

/-- The SWAP conversion `CSSLine.conv` as a reducible definition. -/
noncomputable abbrev convR (D : Circuit Out) (path : D.Q → D.Q → List D.Q) : Circuit Out where
  Q := D.Q
  L := CSSLine.Lab D path
  prog := (CSSLine.conv D path).prog
  nodup := (CSSLine.conv D path).nodup
  complete := (CSSLine.conv D path).complete
  basis := (CSSLine.conv D path).basis
  readout := (CSSLine.conv D path).readout

/-- **The SWAP conversion keeps the Born law of the records on every input**: the records of the
converted circuit at the main locations have the Born law of the records of `D`. -/
theorem convR_record_law (D : Circuit Out) {path : D.Q → D.Q → List D.Q}
    (hpath : CSSLine.PathOK path D.prog) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (κ : D.L → Bool) :
    ∑ r', (if (fun l => r' (CSSLine.main D path l)) = κ then recDistI (convR D path) ρ 0 r'
      else 0) = recDistI D ρ 0 κ := by
  obtain ⟨G, hG, hsim⟩ := conv_simE (recC D) hpath (CSSLine.attOK_true path D.prog)
    (Φ := ∅) (F := 0) fun _ _ => rfl
  have hG0 : G = 0 := funext fun l => hG l (by simp)
  subst hG0
  have hL : ∑ r', (if (fun l => r' (CSSLine.main D path l)) = κ then
      recDistI (convR D path) ρ 0 r' else 0) =
      bornLawI (reb (convR D path) (convR D path).basis
        fun r l => r (CSSLine.main D path l)) ρ 0 κ := rfl
  have hR : recDistI D ρ 0 κ = bornLawI (recC D) ρ 0 κ := by
    unfold bornLawI
    rw [Finset.sum_eq_single κ (fun r _ hr => by simp [hr]) (by simp)]
    simp
    rfl
  rw [hL, hR, bornLawI_eq_wtr, bornLawI_eq_wtr]
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  conv_rhs => rw [← sum_ppCoef_smul ρ]
  congr 1
  rw [wtr_finsum, wtr_finsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wtr_sum, wtr_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [wtr_ppoB, wtr_ppoB]
  have e1 := lawOf_eq_avg (fun ω => (fun l => grecord (reb (convR D path) (convR D path).basis
    fun r l => r (CSSLine.main D path l)) x z 0 ω (CSSLine.main D path l))) κ
  have e2 := lawOf_eq_avg (fun τ => grecord (recC D) x z 0 τ) κ
  simp only [reb, recC, id] at e1 e2 ⊢
  rw [← e1, ← e2]
  refine congrArg Complex.ofReal ?_
  have e3 : (fun ω => (fun l => grecord (reb (convR D path) (convR D path).basis
      fun r l => r (CSSLine.main D path l)) x z 0 ω (CSSLine.main D path l))) =
      fun ω => grecord (recC D) x z 0 (CSSLine.tapeHom (recC D) path ω + 0) := by
    funext ω
    rw [add_zero]
    exact hsim x z ω
  simp only [reb, recC] at e3
  rw [e3]
  exact congrFun (lawOf_comp_add (CSSLine.tapeHom (recC D) path)
    (CSSLine.tapeHom_surjective _ _) 0 fun τ => grecord (recC D) x z 0 τ) κ

variable {N : ℕ}

/-- **A universal circuit laid out on the line** (`e` an enumeration of its qubits): every `CNOT`
is routed by SWAP gates along the line, the bases of the converted locations are those chosen
on the record of the main locations. -/
noncomputable def UCirc.loc (A : UCirc Out) (e : A.C.Q ≃ Fin N) : UCirc Out where
  C := convR A.C (LineBitTower.linePath e)
  bas r y := CSSLine.bas (A.bas fun l => r (CSSLine.main A.C (LineBitTower.linePath e) l))
    false y.val
  rk y := A.rk y.val.1
  causal :=
    { sorted := List.Pairwise.pmap (pairwise_rawProg _ _ A.rk A.causal.sorted) _
        fun _ _ _ _ h => h
      bas := fun r r' y h => by
        unfold CSSLine.bas
        split_ifs
        · rfl
        · exact A.causal.bas _ _ _ fun j hj => h _ hj }
  ρ := A.ρ
  hρ := A.hρ

/-- **The layout keeps the ideal adaptive Born law.** -/
theorem UCirc.loc_bornLaw [DecidableEq Out] (A : UCirc Out) (e : A.C.Q ≃ Fin N) :
    (A.loc e).bornLaw = A.bornLaw := by
  funext x
  set path := LineBitTower.linePath e
  have hpath : CSSLine.PathOK path A.C.prog := CSSLine.pathOK_linePath e _
  unfold UCirc.bornLaw
  have e1 : ∀ r' : (A.loc e).C.L → Bool,
      (if (A.loc e).C.readout r' = x then
        recDistI (rebase (A.loc e).C ((A.loc e).bas r')) (A.loc e).ρ 0 r' else 0) =
      ∑ κ : A.C.L → Bool, if (fun l => r' (CSSLine.main A.C path l)) = κ then
        (if A.C.readout κ = x then
          recDistI (convR (rebase A.C (A.bas κ)) path) A.ρ 0 r' else 0) else 0 := by
    intro r'
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun κ _ => ?_
  split_ifs with hx
  · rw [← convR_record_law (rebase A.C (A.bas κ)) hpath A.ρ κ]
    exact Finset.sum_congr rfl fun r' _ => rfl
  · simp

variable [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **Fault tolerance on a single line for every universal circuit** (Gottesman, Section 15.2.2,
`[[25, 1, 5]]` Bacon–Shor code): lay the universal circuit `A` out on a line (any enumeration `e`
of its qubits, `CNOT`s routed by SWAP gates), and build the universal line tower on it. Every
rate `p ≤ 10⁻²⁷` is tolerated: for every `ε > 0`, all high enough levels, under every adversarial
local stochastic Pauli noise of rate at most `p`, have an outcome distribution within `ε` of the
ideal adaptive Born law of `A`. Every `CNOT` of every level acts on neighbours of the line
(`BS5Tower.lineNN_ultower`). -/
theorem uline_localize_toleratesRate (A : UCirc Out) (e : A.C.Q ≃ Fin N) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 10 ^ 27) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l →
      ∀ ν : AdvNoise (unoisy (ultower (A.loc e) e l).lv (ugood_ultower (A := A.loc e) e l)) I,
        (∀ L, ν.rate L ≤ p) → totalVariationDistance ν.out A.bornLaw ≤ ε := by
  have h := uline_toleratesRate (I := I) (A := A.loc e) e
    (CSSLine.isNN_lineConv A.C e) hp0 hp
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := h ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  have h0 := unoisy_ultower_zero_ideal (A := A.loc e) e
  rw [UCirc.loc_bornLaw] at h0
  rw [← h0]
  exact hl₀ l hl ν hν

end Localize

/-! ### A magic state through the line tower -/

section Example

/-- **A magic state measured in the `X` basis**: the qubit `1` carries the input
`|A⟩ = T |+⟩` (`MTower.rhoA`, the qubit `0` in `|0⟩`), and the location `0` measures it in the
`X` basis. -/
abbrev mxC : Circuit Bool where
  Q := Fin 2
  L := Fin 1
  prog := [(0, .meas 1)]
  nodup := by decide
  complete := by decide
  basis _ := true
  readout r := r 0

/-- The magic-state circuit as a universal circuit (constant bases). -/
noncomputable abbrev mxU : UCirc Bool where
  C := mxC
  bas _ _ := true
  rk _ := 0
  causal := { sorted := by simp, bas := fun _ _ _ _ => rfl }
  ρ := MTower.rhoA
  hρ := MTower.isDensity_rhoA

theorem trace_rhoA_X :
    trace (MTower.rhoA * pmat (Pi.single (1 : Fin 2) 1) 0) = ((Real.sqrt 2)⁻¹ : ℝ) := by
  rw [MTower.trace_rhoA_pmat]
  have e0 : MTower.s00 + Pi.single (1 : Fin 2) 1 = MTower.s01 := by decide
  have e1' : MTower.s01 + Pi.single (1 : Fin 2) 1 = MTower.s00 := by decide
  simp only [e0, e1', zero_dotProduct, sg_zero, mul_one, MTower.psiA,
    show MTower.s01 ≠ MTower.s00 by decide, ↓reduceIte]
  push_cast
  simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, map_div₀, map_add, map_one,
    Complex.conj_I, map_ofNat]
  ring

theorem measProjX_mul_self (b : F2) :
    Pauli.measProj (Pauli.X (1 : Fin 2)) b * Pauli.measProj (Pauli.X (1 : Fin 2)) b =
      Pauli.measProj (Pauli.X (1 : Fin 2)) b := by
  rw [measProj_X]
  have hX : pmat (Pi.single (1 : Fin 2) (1 : F2)) 0 * pmat (Pi.single (1 : Fin 2) 1) 0 = 1 :=
    pmatX_mul_self 1
  have hs : sg b * sg b = 1 := sg_mul_self b
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, hX, smul_smul, smul_add]
  match_scalars <;> first | linear_combination (1 / 4 : ℂ) * hs | ring

/-- **The ideal law of the magic-state circuit**: the outcome `0` has probability
`(2 + √2) / 4`, which no stabilizer input and Clifford circuit produces. -/
theorem mxU_bornLaw (x : Bool) :
    mxU.bornLaw x = (1 + (if x then -1 else 1) * (Real.sqrt 2)⁻¹) / 2 := by
  have hq : ∀ m : Fin 1 → Bool, (rebase mxC fun _ => true).qrecord 0 m = m := fun m => by
    funext l
    fin_cases l
    simp [Circuit.qrecord, qrec, qupd, flipOf]
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div_self', one_div]
  unfold UCirc.bornLaw
  rw [Finset.sum_eq_single (fun _ : Fin 1 => x) (fun r _ hr => ?_) (by simp)]
  · simp only [mxU, ↓reduceIte, recDistI, hq]
    rw [Finset.sum_eq_single (fun _ : Fin 1 => x) (fun m _ hm => ?_) (by simp)]
    · rw [ite_eq_left rfl]
      have h0 : toF (Pi.single (1 : Fin 2) false) = (0 : Fin 2 → F2) := by decide
      have hK : (rebase mxC fun _ => true).krausOf 0 (fun _ => x) =
          Pauli.measProj (Pauli.X (1 : Fin 2)) (bf x) := by
        simp only [Circuit.krausOf, kprod, kraus, baseKraus, faultX, faultZ, List.foldl_cons,
          List.foldl_nil, Matrix.mul_one, ↓reduceIte]
        rw [show ((0 : Fin 1 → Fault) 0).1.1.1 = false from rfl,
          show ((0 : Fin 1 → Fault) 0).2.1.1 = false from rfl, h0,
          show pmat (0 : Fin 2 → F2) 0 = 1 from map_one _, Matrix.one_mul]
      rw [hK, Matrix.trace_mul_comm, ← Matrix.mul_assoc, measProj_X_conjTranspose,
        measProjX_mul_self, Matrix.trace_mul_comm, measProj_X, Matrix.mul_smul,
        Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add,
        Matrix.trace_smul, trace_rhoA_X, MTower.isDensity_rhoA.trace_eq]
      cases x <;> simp [sg, show (1 : ZMod 2).val = 1 from rfl, hs] <;> ring
    · rw [ite_eq_right]
      intro h
      exact hm h
  · simp only [mxU]
    rw [ite_eq_right]
    intro h
    exact hr (funext fun l => by fin_cases l; exact h)

variable {I : Type} [Fintype I]

/-- **The magic state through the universal line tower** (non-vacuity): at every level `l`, under
every adversarial local stochastic noise of rate at most `p ≤ 1 / c` (`c = C(5785, 3) ·
(1440 · 151)³`), the outcome `0` of the magic state encoded `l` times, measured through the
single-line tower, has probability within `(c p)^(2^l) / c` of `(2 + √2) / 4`. -/
theorem mx_uline_statDist_le {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / BS5Line.lineConstQ) (l : ℕ)
    (ν : AdvNoise (unoisy (ultower mxU (Equiv.refl (Fin 2)) l).lv
      (ugood_ultower (A := mxU) (Equiv.refl (Fin 2)) l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (fun x : Bool => (1 + (if x then -1 else 1) * (Real.sqrt 2)⁻¹) / 2)
        ≤
      (BS5Line.lineConstQ * p) ^ (2 ^ l) / BS5Line.lineConstQ := by
  have h := uline_statDist_le_of_advNoise (A := mxU) (Equiv.refl (Fin 2))
    (fun x hx a b h hc => by simp only [List.mem_singleton] at hx; subst hx; cases hc) hp0 hp l ν hν
  rw [show mxU.bornLaw = fun x : Bool => (1 + (if x then -1 else 1) * (Real.sqrt 2)⁻¹) / 2 from
    funext mxU_bornLaw] at h
  simpa [mxU] using h

end Example

end BS5Tower
