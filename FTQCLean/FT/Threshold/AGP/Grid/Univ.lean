/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Arrive
import FTQCLean.FT.Threshold.AGP.Grid.FreeRate
import FTQCLean.FT.Tower.Codes.BaconShor.BaconShor5Universal
import FTQCLean.FT.Tower.CSS.Inputs.Lift

/-!
# The concatenated simulation of a universal circuit on the grid and on two lines

A universal circuit is a CSS circuit whose measurement bases are chosen on earlier outcomes, on an
input that contains the states `S|+⟩` and `T|+⟩` (`BS5Tower.UCirc`): with these states the gates
`S`, `T` and `H` are `CNOT`s, preparations and measurements. In a placed circuit the input states
arrive one after the other (`AGP.Grid.PlacedA`).

The level `k` of its simulation (`AGP.Grid.gl`) is a placed circuit with neighbour interactions. A
state that arrives in the circuit is encoded by one encoder per level around one raw state, so the
input of the level is the *same* input state on the raw qubits, and `|0⟩` elsewhere
(`CSSInput.loadM`). The bases of the measurements are chosen on the decoded outcomes. The outcome
distribution is given by the Born rule (`BS5Tower.ULevel.physLaw`).

## Main definitions

* `AGP.Grid.univ`: the universal circuit of a scheduled circuit with arriving states.
* `AGP.Grid.frL`, `AGP.Grid.ownL`, `AGP.Grid.bitL`, `AGP.Grid.rawL`, `AGP.Grid.trL`: the free
  locations of a level, the locations of the circuit to which they belong, the bits of the raw
  states, the qubits of the raw states, and the decoder.
* `AGP.Grid.gl`: **the levels of the simulation.**

## Main statements

* `AGP.Grid.ugood_gl`: the bases and the decoder of a level are causal, and its input is a density
  matrix.
* `AGP.Grid.bornLawI_gl`: the Born rule of a level through the runs of the two pictures.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2 (magic states, injection, classically controlled corrections) and
13.4, Definition 10.6, Section 15.2.2; K. M. Svore, D. P. DiVincenzo and B. M. Terhal,
arXiv:quant-ph/0604090; A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg,
arXiv:quant-ph/0702201.
-/

open Finset Matrix

namespace AGP

namespace Grid

open CSSTower (Sch QSt Walk)

variable {Out : Type}

/-! ### The levels -/

section Level

variable (tw : Bool) (x : (C : CSSTower.Circuit Out) × (C.L → Sch)) (fr : x.1.L → Bool)

/-- **The free locations of a level.** -/
def frL : ∀ k, (lev tw x k).1.L → Bool
  | 0 => fr
  | k + 1 => frS (P := (lev tw x k).1.prog) (β := (lev tw x k).1.basis)
      (g := tags (lev tw x k).2) (tw := tw) (frL k)

/-- The location of the circuit to which a location of a level belongs. -/
def ownL : ∀ k, (lev tw x k).1.L → x.1.L
  | 0 => id
  | k + 1 => fun s => ownL k (ownS (P := (lev tw x k).1.prog) (β := (lev tw x k).1.basis)
      (g := tags (lev tw x k).2) (tw := tw) s)

/-- **The bits of the raw states** of a level, for the bits `b` of the arriving states. -/
def bitL (b : x.1.L → Bool) : ∀ k, (lev tw x k).1.L → Bool
  | 0 => b
  | k + 1 => upB (P := (lev tw x k).1.prog) (β := (lev tw x k).1.basis)
      (g := tags (lev tw x k).2) (tw := tw) (bitL b k)

/-- The qubit of the raw state of a level for a qubit of the circuit. -/
def rawL : ∀ k, x.1.Q → (lev tw x k).1.Q
  | 0 => id
  | k + 1 => fun q => (Sum.inl (rawL k q), 5)

/-- **The decoder of a picture**, from the records of a level to those of the circuit. -/
def trL (p : Pic) : ∀ k, ((lev tw x k).1.L → Bool) → x.1.L → Bool
  | 0 => id
  | k + 1 => fun r => trL p k (track (lev tw x k).1.prog p
      (r ∘ (recast (P := (lev tw x k).1.prog) (g := tags (lev tw x k).2) (tw := tw)
        (lev tw x k).1.basis (bpc (lev tw x k).1.basis (frL tw x fr k) p)).symm))

/-- **The bits of the arriving states** for the bits `v` of the input qubits. -/
def bt (v : x.1.Q → Bool) (l : x.1.L) : Bool :=
  match x.1.prog.lookup l with
  | some (.prep q) => (x.2 l).1.isSome && v q
  | _ => false

variable {tw x fr}

theorem PlacedA.lev (h : PlacedA tw x.1 x.2) : ∀ k, PlacedA tw (lev tw x k).1 (lev tw x k).2
  | 0 => h
  | k + 1 => (PlacedA.lev h k).ft

theorem Free.lev (hf : Free x.1.prog x.1.basis (tags x.2) fr) :
    ∀ k, Free (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) (frL tw x fr k)
  | 0 => hf
  | k + 1 => (Free.lev hf k).ft

theorem sorted_lev {rk : x.1.L → ℕ} (hs : x.1.prog.Pairwise fun y z => rk y.1 ≤ rk z.1) :
    ∀ k, (lev tw x k).1.prog.Pairwise fun y z => rk (ownL tw x k y.1) ≤ rk (ownL tw x k z.1)
  | 0 => hs
  | k + 1 => pairwise_ftProg (f := fun l => rk (ownL tw x k l)) (sorted_lev hs k)

theorem bt_prep {l : x.1.L} {q : x.1.Q} (hx : (l, CSSTower.Op.prep q) ∈ x.1.prog)
    (v : x.1.Q → Bool) : bt x v l = ((x.2 l).1.isSome && v q) := by
  simp only [bt, Compile.lookup_eq_of_mem x.1.nodup hx]

theorem bt_onArr (v : x.1.Q → Bool) : OnArr x.1.prog (tags x.2) (bt x v) := fun l op hx h => by
  simp only [bt, Compile.lookup_eq_of_mem x.1.nodup hx] at h
  cases op with
  | prep q => exact (Bool.and_eq_true_iff.mp h).1
  | _ => simp at h

/-- The bits of the raw states are bits of arriving states. -/
theorem onArr_bitL {b : x.1.L → Bool} (hb : OnArr x.1.prog (tags x.2) b) :
    ∀ k, OnArr (lev tw x k).1.prog (tags (lev tw x k).2) (bitL tw x b k)
  | 0 => hb
  | _ + 1 => fun _ _ hs h => (arrives_ft hs).1.trans (Bool.and_eq_true_iff.mp h).1

theorem rawL_injective : ∀ k, Function.Injective (rawL tw x k)
  | 0 => Function.injective_id
  | k + 1 => fun _ _ h => rawL_injective k (Sum.inl_injective (congrArg Prod.fst h))

theorem raw_check : ∀ tw b : Bool, ∀ d : Option (Fin 4), d ≠ none →
    (prepG tw b d).all (fun e => !arrE e || fst e.1 == 5) = true := by
  decide +kernel

/-- **The raw states of a level**: they arrive on the qubits `rawL`, with the bits of the input. -/
theorem raw_spec : ∀ (k : ℕ) (s : (lev tw x k).1.L) (q' : (lev tw x k).1.Q),
    (s, CSSTower.Op.prep q') ∈ (lev tw x k).1.prog → ((lev tw x k).2 s).1.isSome = true →
      ∃ q, q' = rawL tw x k q ∧ ∀ v, bitL tw x (bt x v) k s = v q
  | 0, s, q', hs, ha => ⟨q', rfl, fun v => by
      refine (bt_prep (x := x) hs v).trans ?_
      rw [show (x.2 s).1.isSome = true from ha, Bool.true_and]⟩
  | k + 1, s, q', hs, ha => by
    have h1 := (arrives_ft hs).1
    have h2 : arrE (siteEnt (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) tw s) =
        true := h1.symm.trans ha
    have h3 := eq_siteLoc hs
    rcases s with ⟨k', e⟩ | ⟨j, i⟩
    · rw [arrE_eq] at h2
      have h4 := List.all_eq_true.mp (inPlace_check.1 tw) _ (List.get_mem (ecL tw) e)
      exact absurd h2 (by
        rw [show inPlace (siteEnt (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) tw
          (Sum.inl (k', e))) = true from h4]
        simp)
    · obtain ⟨⟨l, op⟩, hj, rfl⟩ := List.mem_map.mp ((lev tw x k).1.complete j)
      have hm : (gadAt (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) tw l).get i ∈
          gadE tw ((lev tw x k).1.basis l) (tags (lev tw x k).2 l) op := by
        rw [← gadAt_eq (lev tw x k).1.nodup hj]
        exact List.get_mem _ i
      have ha' : arrives (tags (lev tw x k).2 l).1 op = true := by
        by_contra hn
        have h5 := List.all_eq_true.mp (all_inPlace tw ((lev tw x k).1.basis l)
          (by simpa using hn)) _ hm
        rw [arrE_eq] at h2
        exact absurd h2 (by
          rw [show inPlace (siteEnt (lev tw x k).1.prog (lev tw x k).1.basis
            (tags (lev tw x k).2) tw (Sum.inr ⟨l, i⟩)) = true from h5]
          simp)
      cases op with
      | prep q₁ =>
        obtain ⟨q, rfl, hv⟩ := raw_spec k l q₁ hj ha'
        refine ⟨q, ?_, fun v => ?_⟩
        · have hd : (tags (lev tw x k).2 l).1 ≠ none := by
            simpa [arrives, Option.isSome_iff_ne_none] using ha'
          have h6 := List.all_eq_true.mp (raw_check tw ((lev tw x k).1.basis l) _ hd) _ hm
          have h7 : siteBlk (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) tw
              (Sum.inr ⟨l, i⟩) = gadBlk (.prep (rawL tw x k q)) :=
            gadBlkAt_eq (lev tw x k).1.nodup hj
          rw [siteLoc, h7] at h3
          change arrE ((gadAt (lev tw x k).1.prog (lev tw x k).1.basis (tags (lev tw x k).2) tw
            l).get i) = true at h2
          change CSSTower.Op.prep q' = ((gadAt (lev tw x k).1.prog (lev tw x k).1.basis
            (tags (lev tw x k).2) tw l).get i).1.place _ at h3
          revert h2 h3 h6
          generalize (gadAt (lev tw x k).1.prog (lev tw x k).1.basis
            (tags (lev tw x k).2) tw l).get i = e
          obtain ⟨o, r⟩ := e
          intro h6 h2 h3
          rw [h2] at h6
          cases o with
          | prep0 m | prepP m =>
            obtain rfl : m = 5 := by simpa [fst] using h6
            exact CSSTower.Op.prep.inj h3
          | _ => simp [arrE] at h2
        · change (arrE _ && bitL tw x (bt x v) k l) = v q
          rw [hv v, h2, Bool.true_and]
      | _ => simp [arrives] at ha'

/-- The bases of a level read in a picture are those of the recast simulation. -/
theorem bas_recast (hf : Free x.1.prog x.1.basis (tags x.2) fr) (p : Pic) (k : ℕ)
    (s : (lev tw x (k + 1)).1.L) :
    bas (lev tw x k).1.prog (bpc (lev tw x k).1.basis (frL tw x fr k) p) (tags (lev tw x k).2) tw
        p (recast (lev tw x k).1.basis (bpc (lev tw x k).1.basis (frL tw x fr k) p) s) =
      p.basis (bpc (lev tw x (k + 1)).1.basis (frL tw x fr (k + 1)) p s) := by
  cases p with
  | X =>
    change Pic.X.basis (siteEnt _ _ _ _
      (recast (lev tw x k).1.basis (lev tw x k).1.basis s)).1.basis = _
    rw [recast_self]
    rfl
  | Z =>
    exact congrArg Pic.Z.basis
      (basis_recast (lev tw x k).1.nodup (lev tw x k).1.complete (hf.lev k) s).1

/-- **The records that the decoded outcome of `l` depends on**: those of the picture up to the
location `l`, and of the free locations only those of `l`. -/
theorem trL_congr (hf : Free x.1.prog x.1.basis (tags x.2) fr) {rk : x.1.L → ℕ}
    (hs : x.1.prog.Pairwise fun y z => rk y.1 ≤ rk z.1) {p : Pic} {l : x.1.L}
    (hl : p.basis (bpc x.1.basis fr p l) = false) : ∀ (k : ℕ) {r r' : (lev tw x k).1.L → Bool},
    (∀ s, p.basis (bpc (lev tw x k).1.basis (frL tw x fr k) p s) = false →
      (ownL tw x k s = l ∨ frL tw x fr k s = false) → rk (ownL tw x k s) ≤ rk l → r s = r' s) →
    trL tw x fr p k r l = trL tw x fr p k r' l
  | 0, _, _, h => h l hl (Or.inl rfl) le_rfl
  | k + 1, r, r', h => by
    refine trL_congr hf hs hl k fun s hs1 hs2 hs3 => ?_
    refine track_congr_at (fun l => rk (ownL tw x k l)) (sorted_lev hs k) s (fun i hi => ?_)
      fun k' e hk hi => ?_
    · obtain ⟨t, ht⟩ := (recast (P := (lev tw x k).1.prog) (g := tags (lev tw x k).2) (tw := tw)
        (lev tw x k).1.basis (bpc (lev tw x k).1.basis (frL tw x fr k) p)).surjective
          (DagExRec.Site.gad s i)
      have hot : ownS t = s := by
        have h1 := congrArg ownS ht
        rcases t with ⟨k'', e⟩ | ⟨j, i'⟩
        · cases ht
        · exact h1
      have key : ∀ r : (lev tw x (k + 1)).1.L → Bool, (r ∘ (recast (P := (lev tw x k).1.prog)
          (g := tags (lev tw x k).2) (tw := tw) (lev tw x k).1.basis
          (bpc (lev tw x k).1.basis (frL tw x fr k) p)).symm) (DagExRec.Site.gad s i) = r t :=
        fun r => congrArg r (by rw [← ht, Equiv.symm_apply_apply])
      refine (key r).trans (Eq.trans ?_ (key r').symm)
      rw [← ht] at hi
      refine h t ((bas_recast hf p k t).symm.trans hi) ?_ ?_
      · refine hs2.imp (fun h1 => (congrArg (ownL tw x k) hot).trans h1) fun h1 => ?_
        rcases t with ⟨k'', e⟩ | ⟨j, i'⟩
        · rfl
        · obtain rfl : j = s := hot
          change (frL tw x fr k j && _) = false
          rw [h1, Bool.false_and]
      · exact (congrArg (fun l => rk (ownL tw x k l)) hot).le.trans hs3
    · refine h (DagExRec.Site.ec k' e) ((bas_recast hf p k (DagExRec.Site.ec k' e)).symm.trans hi)
        (Or.inr rfl) (hk.trans hs3)

end Level

/-! ### The universal tower -/

section Tower

variable {tw : Bool} {x : (C : CSSTower.Circuit Out) × (C.L → Sch)}
  {bas : (x.1.L → Bool) → x.1.L → Bool} {rk : x.1.L → ℕ}

/-- **The universal circuit of a scheduled circuit with arriving states**, for bases chosen on
earlier outcomes and the input `ρ`. -/
abbrev univ (hc : CSSInput.CausalB (arrC x.1 x.2) bas rk) {ρ : Matrix (x.1.Q → F2) (x.1.Q → F2) ℂ}
    (hρ : MTower.IsDensity ρ) : BS5Tower.UCirc Out where
  C := arrC x.1 x.2
  bas := bas
  rk := rk
  causal := hc
  ρ := ρ
  hρ := hρ

variable (tw) (fr : x.1.L → Bool) (hc : CSSInput.CausalB (arrC x.1 x.2) bas rk)
  {ρ : Matrix (x.1.Q → F2) (x.1.Q → F2) ℂ} (hρ : MTower.IsDensity ρ)

/-- **The levels of the simulation of a universal circuit** on the grid or on two lines. -/
def gl (k : ℕ) : BS5Tower.ULevel (univ hc hρ) where
  B := BS5Tower.reb (arrC (lev tw x k).1 (lev tw x k).2) (lev tw x k).1.basis (trL tw x fr .X k)
  basK κ s := if bas κ (ownL tw x k s) then freeB (lev tw x k).1.basis (frL tw x fr k) s
    else (lev tw x k).1.basis s
  roK κ r l := if bas κ l then trL tw x fr .Z k r l else trL tw x fr .X k r l
  own := ownL tw x k
  inp := CSSInput.loadM (rawL tw x k) ρ

variable {tw fr hc hρ} (hp : PlacedA tw x.1 x.2) (hf : Free x.1.prog x.1.basis (tags x.2) fr)
  (hb : ∀ κ l, fr l = false → bas κ l = x.1.basis l)

include hf hb in
/-- The picture that reads the outcome of `l` on the logical record `κ`. -/
theorem basis_bpc (p : Pic) {κ : x.1.L → Bool} {l : x.1.L} (h : p.basis (bas κ l) = false) :
    p.basis (bpc x.1.basis fr p l) = false := by
  cases hfr : fr l with
  | false =>
    rw [hb κ l hfr] at h
    cases p <;> simpa [bpc, freeB, hfr] using h
  | true =>
    obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (x.1.complete l)
    have h1 := ((hf l op hx).1 hfr).1
    cases p <;> simp [bpc, freeB, Pic.basis, hfr, h1]

theorem sorted_prog (h : CSSInput.CausalB (arrC x.1 x.2) bas rk) :
    x.1.prog.Pairwise fun y z => rk y.1 ≤ rk z.1 := by
  have h1 : (x.1.prog.map fun y => (y.1, unp (x.2 y.1).1 y.2)).Pairwise
    fun y z => rk y.1 ≤ rk z.1 := h.sorted
  exact List.Pairwise.of_map (fun y : x.1.L × CSSTower.Op x.1.Q => (y.1, unp (x.2 y.1).1 y.2))
    (fun _ _ h => h) h1

include hf hb in
/-- **The bases and the decoder of a level are causal**, and its input is a density matrix. -/
theorem ugood_gl (k : ℕ) : BS5Tower.UGood (univ hc hρ) (gl tw fr hc hρ k) where
  bas κ κ' s h := by
    change (if bas κ (ownL tw x k s) then _ else _) = if bas κ' (ownL tw x k s) then _ else _
    rw [hc.bas κ κ' (ownL tw x k s) h]
  sorted := List.pairwise_map.mpr (sorted_lev (sorted_prog hc) k)
  ro κ κ' r r' l h1 h2 := by
    change (if bas κ l then _ else _) = if bas κ' l then _ else _
    have h3 : bas κ l = bas κ' l := hc.bas κ κ' l h1
    rw [← h3]
    split_ifs with h
    · exact (trL_congr hf (sorted_prog hc)
        (basis_bpc hf hb .Z (κ := κ) (by simp [Pic.basis, h])) k fun s _ _ hs => h2 s hs)
    · exact (trL_congr hf (sorted_prog hc)
        (basis_bpc hf hb .X (κ := κ) (by simpa [Pic.basis] using h)) k fun s _ _ hs => h2 s hs)
  inp := CSSInput.isDensity_loadM (rawL_injective k) hρ

variable (tw x fr) in
/-- **The decoded record of a level in a picture**, for the faults `F`, the bits `b` of the arriving
states and the tape `ω`. -/
def recL (p : Pic) (k : ℕ) (F : (lev tw x k).1.L → CSSTower.Fault) (b : x.1.L → Bool)
    (ω : (lev tw x k).1.L → Bool) : x.1.L → Bool :=
  trL tw x fr p k (CSSTower.run (fun s => p.basis (bpc (lev tw x k).1.basis (frL tw x fr k) p s))
    (lev tw x k).1.prog (fun s => p.part (F s) + bitF (bitL tw x b k) s) ω 0).r

include hp hf hb in
/-- **The records of the physical circuit of a level**, decoded, are those of the runs in the two
pictures from preparations of `|0⟩` with the bits of the input at the arrivals. -/
theorem trL_grecord (p : Pic) (k : ℕ) {κ : x.1.L → Bool} {l : x.1.L}
    (h : p.basis (bas κ l) = false) (F : (lev tw x k).1.L → CSSTower.Fault)
    (v : Pic → (lev tw x k).1.Q → Bool) (ω : (lev tw x k).1.L → Bool) :
    trL tw x fr p k (CSSInput.grecord ((gl tw fr hc hρ k).slice κ) (v .X) (v .Z) F ω) l =
      recL tw x fr p k F (bt x (v p ∘ rawL tw x k)) ω l := by
  refine trL_congr hf (sorted_prog hc) (basis_bpc hf hb p h) k fun s hs1 hs2 _ => ?_
  have hbs : p.basis ((gl tw fr hc hρ k).basK κ s) = false := by
    change p.basis (if bas κ (ownL tw x k s) then _ else _) = false
    rcases hs2 with hs2 | hs2
    · rw [hs2]
      cases p with
      | X =>
        rw [show bas κ l = false from h]
        exact hs1
      | Z =>
        rw [show bas κ l = true by simpa [Pic.basis] using h]
        exact hs1
    · have h1 : freeB (lev tw x k).1.basis (frL tw x fr k) s = (lev tw x k).1.basis s := by
        simp [freeB, hs2]
      rw [h1, ite_self]
      cases p with
      | X => exact hs1
      | Z => exact h1 ▸ hs1
  have hrec : CSSInput.grecord ((gl tw fr hc hρ k).slice κ) (v .X) (v .Z) F ω s =
      (CSSTower.run (fun s => p.basis ((gl tw fr hc hρ k).basK κ s))
        ((lev tw x k).1.prog.map fun y => (y.1, unp ((lev tw x k).2 y.1).1 y.2))
        (fun s => p.part (F s)) ω ⟨v p, 0⟩).r s := by
    change (if (gl tw fr hc hρ k).basK κ s then _ else _) = _
    cases p with
    | X =>
      rw [show (gl tw fr hc hρ k).basK κ s = false from hbs]
      rfl
    | Z =>
      rw [show (gl tw fr hc hρ k).basK κ s = true by simpa [Pic.basis] using hbs]
      rfl
  refine hrec.trans (run_arr (v₀ := v p) (lev tw x k).1.prog (fun _ => none) _ _
    (PlacedA.lev hp k).2.1 (fun s op hs => ⟨fun q hq ha => ?_, fun ha => ⟨?_, fun hm => ?_⟩⟩)
    (fun q => ⟨fun _ => rfl, fun h => absurd rfl h⟩) s (hbs.trans hs1.symm) rfl)
  · subst hq
    have h1 := (hf.lev k s _ hs).2 ha
    have h2 := ((hf.lev k s _ hs).1 h1).1
    refine ⟨by cases p <;> simp [bpc, freeB, Pic.basis, h1, h2], ?_⟩
    obtain ⟨q', rfl, h3⟩ := raw_spec k s q hs ha
    exact h3 _
  · by_contra hn
    exact absurd (onArr_bitL (bt_onArr _) k s op hs (by simpa using hn)) (by
      rw [show arrives (tags (lev tw x k).2 s).1 op = false from ha]
      simp)
  · have h1 : frL tw x fr k s = false := by
      by_contra hn
      rcases ((hf.lev k s op hs).1 (by simpa using hn)).2 with ⟨q, h2⟩ | h2
      · exact hm q h2
      · exact absurd h2 (by
          rw [show arrives (tags (lev tw x k).2 s).1 op = false from ha]
          simp)
    have h2 : freeB (lev tw x k).1.basis (frL tw x fr k) s = (lev tw x k).1.basis s := by
      simp [freeB, h1]
    change p.basis (if bas κ (ownL tw x k s) then _ else _) = _
    rw [h2, ite_self]
    cases p with
    | X => rfl
    | Z => exact congrArg Pic.Z.basis h2.symm

/-- The record with the outcomes of the two pictures that the logical record `κ` reads. -/
def mixR (bas : (x.1.L → Bool) → x.1.L → Bool) (κ rX rZ : x.1.L → Bool) (l : x.1.L) : Bool :=
  if bas κ l then rZ l else rX l

include hp hf hb in
/-- **The Born rule of a level** through the runs of the two pictures: the probability of the
logical record `κ` is the combination, with the phase-point coefficients of the input `ρ` of the
circuit, of the probabilities that the runs with the bits `u`, `v` of the arriving states have the
decoded record `κ`. -/
theorem bornLawI_gl (k : ℕ) (κ : x.1.L → Bool) (F : (lev tw x k).1.L → CSSTower.Fault) :
    CSSInput.bornLawI ((gl tw fr hc hρ k).slice κ) (gl tw fr hc hρ k).inp F κ =
      (∑ u : x.1.Q → Bool, ∑ v : x.1.Q → Bool, CSSInput.ppCoef ρ u v *
        ((CSSTower.lawOf (fun ω => mixR bas κ (recL tw x fr .X k F (bt x u) ω)
          (recL tw x fr .Z k F (bt x v) ω)) κ : ℝ) : ℂ)).re := by
  refine (CSSInput.bornLawI_eq_wtr _ _ _ _).trans
    (congrArg Complex.re (CSSInput.wtr_loadM ((gl tw fr hc hρ k).slice κ) (rawL_injective k) ρ F _
      (fun u v => ((CSSTower.lawOf (fun ω => mixR bas κ (recL tw x fr .X k F (bt x u) ω)
        (recL tw x fr .Z k F (bt x v) ω)) κ : ℝ) : ℂ))
    fun u v => ?_))
  refine (BS5Tower.lawOf_eq_avg _ _).symm.trans ?_
  refine congrArg (fun f => ((CSSTower.lawOf f κ : ℝ) : ℂ)) (funext fun ω => funext fun l => ?_)
  change (if bas κ l then _ else _) = if bas κ l then _ else _
  split_ifs with h
  · exact trL_grecord (hc := hc) (hρ := hρ) hp hf hb .Z k (by simp [Pic.basis, h]) F
      (fun p => match p with | .X => u | .Z => v) ω
  · exact trL_grecord (hc := hc) (hρ := hρ) hp hf hb .X k (by simpa [Pic.basis] using h) F
      (fun p => match p with | .X => u | .Z => v) ω

end Tower

end Grid

end AGP
