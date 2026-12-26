/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP5.Threshold
import FTQCLean.FT.Tower.CoherentCliffordGramRecord

/-!
# The record decoder of the `[[25, 1, 5]]` tower on a single line

Gottesman, Section 15.2.2 (p. 284) with Lemma 14.5 and Theorem 14.6. The statistical distance
of Theorem 15.5 for circuits with random outcomes needs the simulation at the level of the
*records* of the logical circuit, not only of its outcomes. This file defines the decoder of
the records of every level of the line tower (`BS5Line.decLine`), through which the readout
factors, proves its equivariance under the record flips of bare logical operators, and states
Lemma 14.5 on the decoded records.

## Main definitions

* `BS5Line.recC`: a CSS circuit with its record as outcome.
* `BS5Line.decFT`: the decoder of the records of the compact `FT(C)` (both pictures of
  `BS5Tower.track`); `BS5Line.decStep`: the decoder of one level of the line tower;
  `BS5Line.decLine`: the decoder of the level `m`.
* `BS5Line.BareFlip`: a record flip of `FT(C)` of the shape left by bare logical operators: no
  flip in the EC gadgets, and in the transversal measurement of `l` a flip of every line parity
  by the logical flip `τ l`.

## Main statements

* `BS5Line.readout_lineTower`: the readout of the level `m` is the readout of the logical
  circuit after the decoder.
* `BS5Line.decFT_add`: the decoder of `FT(C)` is equivariant under bare flips.
* `BS5Line.push_recDist_step`, `BS5Line.push_recDist_line` (**Lemma 14.5 and Theorem 14.6 on
  the records of the line tower**): Pauli faults confined to a fault path whose level-`0`
  fault path is empty give, after the decoder, the ideal record distribution of the logical
  circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Lemma 14.5, Theorem 14.6, Section 15.8.3 (Lemma 15.7).
-/

open Finset QCoh BS5Tower BS5Inj CSSLine
open CSSTower hiding Input Inv Site TrRel ValidBlock ValidEC ValidGad bell_tower blockProg

namespace BS5Line

section Decoder

variable {Out : Type}

/-- **A CSS circuit with its record as outcome**: the same locations, the identity readout. -/
def recC (C : Circuit Out) : Circuit (C.L → Bool) :=
  { C with readout := id }

/-- **The decoder of the records of `FT(C)`** (orientation `false`): the decoded record of a
`Z` measurement from the X picture, of an `X` measurement from the Z picture. -/
def decFT (C : Circuit Out) (r : Site C.prog → Bool) : C.L → Bool := fun l =>
  if C.basis l then (track C.prog (fun l => !C.basis l) true r).reg l
  else (track C.prog C.basis false r).reg l

theorem readout_ftC (C : Circuit Out) (r : Site C.prog → Bool) :
    (ftC false C).readout r = C.readout (decFT C r) := rfl

variable {N : ℕ}

/-- **The decoder of one level of the line tower**: the decoder of `FT(C)` on the records of
the main locations of the line conversion. -/
noncomputable def decStep (C : Circuit Out) (e : C.Q ≃ Fin N)
    (r : (lineConv (ftC false C) (e26 e)).L → Bool) : C.L → Bool :=
  decFT C fun s => r (main (ftC false C) (LineBitTower.linePath (e26 e)) s)

theorem readout_step (C : Circuit Out) (e : C.Q ≃ Fin N)
    (r : (lineConv (ftC false C) (e26 e)).L → Bool) :
    (lineConv (ftC false C) (e26 e)).readout r = C.readout (decStep C e r) := rfl

/-- **The decoder of the records of the level `m`** of the line tower to records of the
logical circuit: the composite of the decoders of the levels. -/
noncomputable def decLine (X : LinePlaced Out) :
    (m : ℕ) → ((lineTower X m).C.L → Bool) → X.C.L → Bool
  | 0 => fun r => r
  | m + 1 => fun r => decLine X m (decStep (lineTower X m).C (lineTower X m).e r)

/-- The readout of the level `m` is the readout of the logical circuit after the decoder. -/
theorem readout_lineTower (X : LinePlaced Out) :
    ∀ (m : ℕ) (r : (lineTower X m).C.L → Bool),
      (lineTower X m).C.readout r = X.C.readout (decLine X m r)
  | 0, _ => rfl
  | m + 1, _ => readout_lineTower X m _

end Decoder

/-! ### Bare flips -/

section Bare

variable {Out : Type}

/-- **A record flip of `FT(C)` of bare shape over the flip `τ` of the records of `C`**: no
record of an EC gadget is flipped, and in the gadget of a location `l` the flip moves every
line parity of the direction of the basis of `l` by `τ l` (for a `Z` measurement the flips of a
column, for an `X` measurement those of a row, if `τ l` holds). These are the record flips of
the bare logical operators of the Bacon–Shor code, which commute with every gauge check. -/
def BareFlip (C : Circuit Out) (δ : Site C.prog → Bool) (τ : C.L → Bool) : Prop :=
  (∀ k e, δ (es C.prog k e) = false) ∧
    ∀ l, lp (C.basis l) (fun p => δ (gs C.prog l p)) = fun _ => τ l

section Track

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))

/-- **The syndromes of the EC gadgets do not see a record flip outside the EC gadgets.** -/
theorem eSyn_add_of_ec {δ : Site P → Bool} (hE : ∀ k e, δ (es P k e) = false) (o : Bool)
    (k : Lnk P) (i : ℕ) (r : Site P → Bool) : eSyn P o k i (r + δ) = eSyn P o k i r := by
  simp [eSyn, hE]

/-- **The decoder through the EC gadgets does not see a record flip outside the EC gadgets.** -/
theorem trEcs_add_of_ec {δ : Site P → Bool} (hE : ∀ k e, δ (es P k e) = false)
    (anch o : Bool) (l : L) (r : Site P → Bool) :
    BS5Tower.trEcs P anch o l (r + δ) = BS5Tower.trEcs P anch o l r := by
  have h : ∀ k, BS5Tower.trEC P anch o k (r + δ) = BS5Tower.trEC P anch o k r := fun k => by
    funext tr
    simp only [BS5Tower.trEC, eSyn_add_of_ec P hE]
  funext tr qs
  simp only [BS5Tower.trEcs, h]

/-- **The decoder through the EC gadgets keeps the decoded record**, and the frames it computes
depend on the frames alone. -/
theorem trEcs_est_reg (anch o : Bool) (l : L) (r : Site P → Bool) :
    ∀ (qs : List Q) (tr tr' : Tr5 Q L), tr'.est = tr.est →
      (BS5Tower.trEcs P anch o l r tr' qs).est = (BS5Tower.trEcs P anch o l r tr qs).est ∧
        (BS5Tower.trEcs P anch o l r tr' qs).reg = tr'.reg
  | [], _, _, h => ⟨h, rfl⟩
  | q :: qs, tr, tr', h => by
    have step : ∀ t : Tr5 Q L, BS5Tower.trEcs P anch o l r t (q :: qs) =
        BS5Tower.trEcs P anch o l r (if hq : BitTower.IsLink (skel P) (l, q) then
          BS5Tower.trEC P anch o ⟨(l, q), hq⟩ r t else t) qs := fun _ => rfl
    rw [step, step]
    split_ifs with hq
    · exact trEcs_est_reg anch o l r qs _ _ (by simp only [BS5Tower.trEC, h])
    · exact trEcs_est_reg anch o l r qs tr tr' h

/-- The logical word recorded by a measurement is additive in the record. -/
theorem mRec_add (o : Bool) (l : L) (r δ : Site P → Bool) :
    mRec P o l (r + δ) = mRec P o l r + mRec P o l δ :=
  lp_add o (fun p => r (gs P l p)) fun p => δ (gs P l p)

/-- **The decoder of one picture under a bare record flip.** If the flip `δ` vanishes on the EC
gadgets and moves the logical word of the measurement of every location `l` of basis `0` by the
constant word of `τ l`, with `τ` vanishing off the measurements, then along a program the frames
are unchanged and the decoded record of every location of basis `0` is moved by `τ`, from states
related in the same way (the locations still to come being unmoved). -/
theorem foldl_trStep_add (β : L → Bool) (o : Bool) {δ : Site P → Bool} {τ : L → Bool}
    (hE : ∀ k e, δ (es P k e) = false) (hM : ∀ l, β l = false → mRec P o l δ = cst5 (τ l))
    (r : Site P → Bool) :
    ∀ (xs : List (L × Op Q)), (xs.map Prod.fst).Nodup →
      (∀ x ∈ xs, (∀ q, x.2 ≠ .meas q) → τ x.1 = false) →
      ∀ tr tr' : Tr5 Q L, tr'.est = tr.est →
        (∀ l, β l = false → l ∈ xs.map Prod.fst → tr'.reg l = tr.reg l) →
        (∀ l, β l = false → l ∉ xs.map Prod.fst → tr'.reg l = tr.reg l + τ l) →
        ∀ l, β l = false →
          (xs.foldl (BS5Tower.trStep P β o (r + δ)) tr').reg l =
            (xs.foldl (BS5Tower.trStep P β o r) tr).reg l + τ l
  | [], _, _, _, _, _, _, hB, l, hl => hB l hl List.not_mem_nil
  | (l₀, op) :: xs, hnd, hτ, tr, tr', hest, hA, hB, l, hl => by
    rw [List.map_cons, List.nodup_cons] at hnd
    have hτ₀ : (∀ q, op ≠ .meas q) → τ l₀ = false := hτ (l₀, op) List.mem_cons_self
    have hmem : ∀ l, l ∈ xs.map Prod.fst → l ∈ ((l₀, op) :: xs).map Prod.fst := fun l h =>
      List.mem_cons_of_mem _ h
    have hnmem : ∀ l, l ≠ l₀ → l ∉ xs.map Prod.fst → l ∉ ((l₀, op) :: xs).map Prod.fst :=
      fun l h1 h2 h => by
        rcases List.mem_cons.mp h with h | h
        · exact h1 h
        · exact h2 h
    have hkeep : ∀ s s' : Tr5 Q L, s'.reg = tr'.reg → s.reg = tr.reg →
        (β l₀ = false → τ l₀ = false) →
        (∀ l, β l = false → l ∈ xs.map Prod.fst → s'.reg l = s.reg l) ∧
          (∀ l, β l = false → l ∉ xs.map Prod.fst → s'.reg l = s.reg l + τ l) := by
      intro s s' h' h hb
      rw [h', h]
      refine ⟨fun l hl hx => hA l hl (hmem l hx), fun l hl hx => ?_⟩
      by_cases hl₀ : l = l₀
      · subst hl₀
        rw [hb hl, hA l hl List.mem_cons_self]
        exact (Bool.xor_false _).symm
      · exact hB l hl (hnmem l hl₀ hx)
    set s := BS5Tower.trGad P (β l₀) o l₀ r tr op with hs
    set s' := BS5Tower.trGad P (β l₀) o l₀ (r + δ) tr' op with hs'
    have hss : s'.est = s.est ∧
        (∀ l, β l = false → l ∈ xs.map Prod.fst → s'.reg l = s.reg l) ∧
        (∀ l, β l = false → l ∉ xs.map Prod.fst → s'.reg l = s.reg l + τ l) := by
      cases op with
      | prep q =>
        exact ⟨by simp only [hs, hs', BS5Tower.trGad, hest],
          hkeep s s' rfl rfl fun _ => hτ₀ fun _ h => by cases h⟩
      | cnot a c hac =>
        cases hb : β l₀
        · exact ⟨by
              simp only [hs, hs', BS5Tower.trGad, hb, hest, Bool.false_eq_true, ↓reduceIte],
            hkeep s s' (by simp only [hs', BS5Tower.trGad, hb, Bool.false_eq_true, ↓reduceIte])
              (by simp only [hs, BS5Tower.trGad, hb, Bool.false_eq_true, ↓reduceIte])
              fun _ => hτ₀ fun _ h => by cases h⟩
        · exact ⟨by simp only [hs, hs', BS5Tower.trGad, hb, hest, ↓reduceIte],
            hkeep s s' (by simp only [hs', BS5Tower.trGad, hb, ↓reduceIte])
              (by simp only [hs, BS5Tower.trGad, hb, ↓reduceIte]) fun h => by simp [hb] at h⟩
      | meas q =>
        cases hb : β l₀
        · have hv : maj5 (mRec P o l₀ (r + δ) + tr'.est q) =
              maj5 (mRec P o l₀ r + tr.est q) + τ l₀ := by
            rw [mRec_add, hM l₀ hb, hest, add_right_comm, maj5_add_cst5]
          have e1 : s.reg = Function.update tr.reg l₀ (maj5 (mRec P o l₀ r + tr.est q)) := by
            simp only [hs, BS5Tower.trGad, hb, Bool.false_eq_true, ↓reduceIte]
          have e2 : s'.reg =
              Function.update tr'.reg l₀ (maj5 (mRec P o l₀ (r + δ) + tr'.est q)) := by
            simp only [hs', BS5Tower.trGad, hb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨by
              simp only [hs, hs', BS5Tower.trGad, hb, hest, Bool.false_eq_true, ↓reduceIte],
            fun l hl hx => ?_, fun l hl hx => ?_⟩
          · have hne : l ≠ l₀ := fun h => hnd.1 (h ▸ hx)
            rw [e1, e2, Function.update_of_ne hne, Function.update_of_ne hne]
            exact hA l hl (hmem l hx)
          · rw [e1, e2]
            by_cases hl₀ : l = l₀
            · subst hl₀
              rw [Function.update_self, Function.update_self, hv]
            · rw [Function.update_of_ne hl₀, Function.update_of_ne hl₀]
              exact hB l hl (hnmem l hl₀ hx)
        · exact ⟨by simp only [hs, hs', BS5Tower.trGad, hb, hest, ↓reduceIte],
            hkeep s s' (by simp only [hs', BS5Tower.trGad, hb, ↓reduceIte])
              (by simp only [hs, BS5Tower.trGad, hb, ↓reduceIte]) fun h => by simp [hb] at h⟩
      | wait q =>
        exact ⟨by simp only [hs, hs', BS5Tower.trGad, hest],
          hkeep s s' rfl rfl fun _ => hτ₀ fun _ h => by cases h⟩
    have e1 := trEcs_est_reg P (fresh (β l₀) op) o l₀ r op.supp s s' hss.1
    have e2 := trEcs_est_reg P (fresh (β l₀) op) o l₀ r op.supp s s rfl
    have step1 : BS5Tower.trStep P β o r tr (l₀, op) =
        BS5Tower.trEcs P (fresh (β l₀) op) o l₀ r s op.supp := rfl
    have step2 : BS5Tower.trStep P β o (r + δ) tr' (l₀, op) =
        BS5Tower.trEcs P (fresh (β l₀) op) o l₀ r s' op.supp := by
      change BS5Tower.trEcs P _ o l₀ (r + δ) s' op.supp = _
      rw [trEcs_add_of_ec P hE]
    rw [List.foldl_cons, List.foldl_cons, step1, step2]
    refine foldl_trStep_add β o hE hM r xs hnd.2 (fun x hx => hτ x (List.mem_cons_of_mem _ hx))
      _ _ e1.1 (fun l hl hx => ?_) (fun l hl hx => ?_) l hl
    · rw [e1.2, e2.2]
      exact hss.2.1 l hl hx
    · rw [e1.2, e2.2]
      exact hss.2.2 l hl hx

end Track

/-- **The decoder of `FT(C)` is equivariant under bare flips**: a record flip of bare shape
over `τ`, with `τ` supported on the measurements of `C`, shifts the decoded record by `τ`. -/
theorem decFT_add (C : Circuit Out) {δ : Site C.prog → Bool} {τ : C.L → Bool}
    (h : BareFlip C δ τ) (hτ : ∀ x ∈ C.prog, (∀ q, x.2 ≠ .meas q) → τ x.1 = false)
    (r : Site C.prog → Bool) : decFT C (r + δ) = decFT C r + τ := by
  have key : ∀ (β : C.L → Bool) (o : Bool), (∀ l, β l = false → C.basis l = o) → ∀ l,
      β l = false → (track C.prog β o (r + δ)).reg l = (track C.prog β o r).reg l + τ l := by
    intro β o hβ l hl
    refine foldl_trStep_add C.prog β o h.1 (fun l hl => ?_) r C.prog C.nodup hτ _ _ rfl
      (fun _ _ _ => rfl) (fun l _ hl => absurd (C.complete l) hl) l hl
    have e := h.2 l
    rw [hβ l hl] at e
    exact e
  funext l
  simp only [decFT, Pi.add_apply]
  cases hb : C.basis l
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact key C.basis false (fun _ h => h) l hb
  · simp only [↓reduceIte]
    exact key (fun l => !C.basis l) true (fun _ h => by simpa using h) l (by simp [hb])

end Bare

/-! ### Lemma 14.5 on the decoded records -/

section Push

variable {Out : Type} [Fintype Out] [DecidableEq Out] {N : ℕ}

set_option maxRecDepth 4000 in -- the parents of the refinement unfold through `refineW`
/-- The bad locations of one level of the line tower do not depend on the readout. -/
theorem bad_recC (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (Φ : Finset (lineConv (ftC false C) (e26 e)).L) :
    (lineLevelReduction (recC C) e hNN).bad Φ = (lineLevelReduction C e hNN).bad Φ := rfl

omit [Fintype Out] [DecidableEq Out] in
/-- The outcome of the line circuit of `FT` of the circuit with its record as outcome is the
decoded record. -/
theorem outcome_recC (C : Circuit Out) (e : C.Q ≃ Fin N)
    (F : (lineConv (ftC false C) (e26 e)).L → Fault)
    (ω : (lineConv (ftC false C) (e26 e)).L → Bool) :
    (lineConv (ftC false (recC C)) (e26 e)).outcome F ω =
      decStep C e ((lineConv (ftC false C) (e26 e)).record F ω) := rfl

omit [Fintype Out] [DecidableEq Out] in
/-- **The record distribution of a CSS circuit whose qubits are prepared before use** is the law
of its record in the two-bit model. -/
theorem recDist_toS_eq_lawOf (C : Circuit Out) (hC : PrepFirst ∅ C.prog) (F : C.L → Fault)
    (r : C.L → Bool) : (toS C).recDist F r = lawOf (C.record F) r := by
  have e : (toS (recC C)).bornLaw F r = (toS C).recDist F r := by
    unfold STower.Circuit.bornLaw
    exact Fintype.sum_ite_eq' r fun r' => (toS C).recDist F r'
  exact e.symm.trans (congrFun ((bornLaw_toS (recC C) F).trans
    (Circuit.bornLaw_eq_lawOf (recC C) hC F)) r)

omit [Fintype Out] [DecidableEq Out] in
/-- **The law of a function of a uniform tape, pushed forward**: summing the law of `g` over the
fibre of `d` above `x` gives the law of `d ∘ g` at `x`. -/
theorem sum_ite_lawOf {α B C₀ : Type} [Fintype α] [DecidableEq α] [Fintype B] [DecidableEq B]
    [DecidableEq C₀] (g : (α → Bool) → B) (d : B → C₀) (x : C₀) :
    ∑ ρ, (if d ρ = x then lawOf g ρ else 0) = lawOf (fun ω => d (g ω)) x := by
  have h : ∀ {B' : Type} [DecidableEq B'] (f : (α → Bool) → B') (y : B'), lawOf f y =
      ∑ ω, if f ω = y then ((2 : ℝ) ^ Fintype.card α)⁻¹ else 0 := by
    intro B' _ f y
    rw [lawOf, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, div_eq_mul_inv]
  simp only [h g]
  rw [h (fun ω => d (g ω)) x]
  exact sum_ite_comp g d (fun _ => ((2 : ℝ) ^ Fintype.card α)⁻¹) x

/-- **Lemma 14.5 on the records, one level of the line tower.** For a circuit `C` whose qubits
are prepared first and whose `CNOT`s act on neighbours of the line, Pauli faults of the line
circuit of `FT(C)` confined to `Φ` give, after the decoder, the record distribution of `C`
under Pauli faults confined to the bad locations of `Φ`. -/
theorem push_recDist_step (C : Circuit Out) (e : C.Q ≃ Fin N) (hNN : LineNN e C.prog)
    (hC : ∀ q, FirstPrep C.prog q) (Φ : Finset (lineConv (ftC false C) (e26 e)).L)
    (F : (lineConv (ftC false C) (e26 e)).L → Fault) (hF : ∀ l, l ∉ Φ → F l = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ (lineLevelReduction C e hNN).bad Φ → G l = 0) ∧
      ∀ x : C.L → Bool, ∑ ρ, (if decStep C e ρ = x then
        (toS (lineConv (ftC false C) (e26 e))).recDist F ρ else 0) = (toS C).recDist G x := by
  obtain ⟨⟨G, hG⟩, hout⟩ := (lineLevelReduction (recC C) e hNN).sim (Φ := Φ) ⟨F, hF⟩
  refine ⟨G, fun l hl => hG l (by rwa [bad_recC]), fun x => ?_⟩
  have h1 := recDist_toS_eq_lawOf _ (prepFirst_of_firstPrep (firstPrep_step C e hNN hC)) F
  have h2 := recDist_toS_eq_lawOf _ (prepFirst_of_firstPrep hC) G x
  refine (sum_congr rfl fun ρ _ => by rw [h1 ρ]).trans ?_
  rw [sum_ite_lawOf, h2]
  exact (congrFun hout x).symm

/-- **Lemma 14.5 and Theorem 14.6 on the records of the line tower.** For a logical circuit
whose qubits are prepared first, Pauli faults of the level `m` confined to a fault path whose
level-`0` fault path is empty give, after the decoder, the ideal record distribution of the
logical circuit. -/
theorem push_recDist_line (X : LinePlaced Out) (h0 : LineNN X.e X.C.prog)
    (hP : ∀ q, FirstPrep X.C.prog q) :
    ∀ (m : ℕ) (Φ : Finset (lineTower X m).C.L) (F : (lineTower X m).C.L → Fault),
      (∀ l, l ∉ Φ → F l = 0) → cbadLine X h0 m Φ = ∅ → ∀ r : X.C.L → Bool,
        ∑ ρ, (if decLine X m ρ = r then (toS (lineTower X m).C).recDist F ρ else 0) =
          (toS X.C).recDist 0 r
  | 0, Φ, F, hF, h, r => by
    have hF0 : F = 0 := funext fun l => hF l (by
      change Φ = ∅ at h
      rw [h]
      exact notMem_empty l)
    subst hF0
    exact Fintype.sum_ite_eq' r fun r' => (toS X.C).recDist 0 r'
  | m + 1, Φ, F, hF, h, r => by
    obtain ⟨G, hG, hx⟩ := push_recDist_step (lineTower X m).C (lineTower X m).e
      (lineNN_lineTower X h0 m) (firstPrep_lineTower X h0 hP m) Φ F hF
    refine (sum_ite_comp (decStep (lineTower X m).C (lineTower X m).e) (decLine X m)
      (fun ρ => (toS (lineTower X (m + 1)).C).recDist F ρ) r).symm.trans ?_
    rw [← push_recDist_line X h0 hP m _ G hG h r]
    exact sum_congr rfl fun x _ => congrArg (fun s => if decLine X m x = r then s else 0) (hx x)

end Push

end BS5Line
