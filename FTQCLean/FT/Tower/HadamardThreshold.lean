/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.HadamardIdeal

/-!
# An unconditional threshold theorem with Born-rule statistics for circuits with Hadamard gates

This file extends the unconditional concatenated threshold theorem of
`FTQCLean.FT.Tower.QuantumTower` (`CSSTower.towerQ_born_statDist_le`) from CSS circuits to circuits
with Hadamard gates (`FTQCLean.FT.Tower.HadamardCircuit`): preparations of `|0⟩` and `|+⟩`,
`CNOT`s, Hadamard gates, waits and `Z`/`X` measurements, with the Born-rule statistics of the
quantum circuit. The Hadamard gates are simulated by the transversal `H̄ = H^⊗7` of the Steane code
(`HTower.ft`, `FTQCLean.FT.Tower.HadamardIdeal`), and the theorem holds for every level of the
tower, with no hypothesis on the levels.

## The proof

1. **Lemma 14.5 on the Pauli frames** (`HTower.exists_run_xz`, `HTower.frame_sim`). The Pauli
   frame of `FT(C)` with faults `F` confined to `Φ` (`HTower.frun`, two pictures exchanged by every
   Hadamard gate) is decoded by `HTower.decRec` into the record of the Pauli frame of `C` with
   faults `G` that are trivial (`HTower.gaugeF`) at the good locations (outside
   `CSSTower.badX Φ`). The invariants of the CSS proof of `FTQCLean.FT.Tower.QuantumThreshold`
   (`CSSTower.Inv`, one per picture) are kept through the CSS gadgets by `CSSTower.inv_step`, and
   through the transversal Hadamard gadget, which exchanges the two pictures, by
   `HTower.inv_step_had`.
2. **The ideal records of `FT(C)` are valid** (`HTower.good_of_support`): every syndrome and
   comparison of a record of positive ideal Born probability vanishes. Each check is a parity
   `c ⬝ r` with an admissible character `c` of decoded character `0`, so its Fourier coefficient is
   that of `C` at `0`, which is `1` (`HTower.fhat_ft`, `HTower.dot_eq_false_of_fhat`).
3. **The decoder is additive along valid records** (`HTower.decRec_add`) and decodes a valid
   record to the parities of its logical measurements (`HTower.decRec_good`).
4. **The decoded ideal records of `FT(C)` have the ideal record distribution of `C`**
   (`HTower.push_ft`), by Fourier inversion from `HTower.fhat_ft`.
5. **The simulation theorem** (`HTower.bornLaw_ft`): by the frame lemma
   (`HTower.Circuit.recDist_shift`) for `FT(C)` and `C`, and 1–4, the Born-rule outcome
   distribution of `FT(C)` with faults `F` confined to `Φ` is that of `C` with faults confined to
   `CSSTower.badX Φ` (`HTower.exists_confined` removes the trivial faults by
   `HTower.Circuit.recDist_gauge`).
6. **The tower** (`HTower.towerH`): `C_{k+1} = FT(C_k')`, `C_k'` being `C_k` with its waits on
   unprepared qubits turned into preparations, which changes no probability when the Hadamard gates
   act on prepared qubits (`HTower.Circuit.recDist_fixC`); every level satisfies this
   (`HTower.prepFirstH_towerH`). The malignant sets are those of `CSSTower.levelReduction`.

## Main statements

* `HTower.bornLaw_ft`: the simulation theorem for one level (Lemma 14.5, Theorem 14.6).
* `HTower.levelReductionH`: `FT(D')` and `D` form a `LevelReduction`, for every circuit `D`
  whose locations other than waits act on prepared qubits.
* `HTower.towerH_born_statDist_le` (**Theorem 14.7, unconditional**): for `0 ≤ p ≤ p_th =
  1 / 327645`, under every adversarial local stochastic Pauli noise of rate at most `p` on the
  level `l` of the tower of `C` (`T` locations), the Born-rule outcome distribution is within
  `T * p_th * (p / p_th) ^ (2 ^ l)` of the ideal Born-rule outcome distribution of `C`.
* `HTower.towerH_born_toleratesRate` (Theorem 10.4): every rate below `p_th` is tolerated.
* `HTower.card_towerH_le`: the level `l` has at most `450 ^ l` times the locations of `C`.
* `HTower.hadPlus_towerH_born`: the example `|0⟩`, `H`, `X` measurement, whose ideal outcome is
  `0` (`HTower.hadPlus_ideal`).

## The model

* Pauli faults (Definition 14.1) fixed in advance by an adversarial local stochastic noise of the
  locations of the circuit (`HTower.hnoisy`); every location, Hadamard gates included, can fail.
* All qubits start in `|0⟩`; the statistics are those of the Born rule (`HTower.Circuit.bornLaw`).

## Restrictions

* No `S` gate (phase gate). The transversal `S̄ = (S†)^⊗7` of the Steane code maps a fault
  `X_i Z_j` (`i ≠ j`), which one fault in a verified ancilla of the Steane error correction can
  leave, to an error of `Z` weight `2`. The invariants used here bound the `X` and `Z` parts of
  the errors separately, one per picture, and do not survive the transversal `S̄`.
* Every location of `C` other than a wait acts on prepared qubits, and so does every Hadamard
  gate (`HTower.PrepFirstH`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Definitions 10.6, 14.1, 14.9, Lemma 14.5, Theorems 14.6 and 14.7,
Section 13.1.2 (transversal gates of the Steane code).
-/

open Finset

namespace HTower

open CSSTower

/-! ### The Pauli frame of `FT(C)` on its CSS pieces -/

section FrameRuns

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **On locations without Hadamard flag the Pauli frame is the pair of the runs of the two
pictures** of `FTQCLean.FT.Tower.PauliCircuit`, with the tape `0`. -/
theorem frun_css (β had : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    (h : ∀ y ∈ P, had y.1 = false) (s : PSt Q L × PSt Q L) :
    frun β had F P s = (run β P (fun l => (F l).1) 0 s.1,
      run (fun l => !β l) P (fun l => (F l).2) 0 s.2) := by
  induction P generalizing s with
  | nil => rfl
  | cons y P ih =>
    rw [frun, List.foldl_cons, ← frun, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    have hy := h y List.mem_cons_self
    have e : fstep (β y.1) (had y.1) y.1 y.2 (F y.1) s = pstep (β y.1) y.1 y.2 (F y.1) false s := by
      obtain ⟨l, op⟩ := y
      cases op
      · rfl
      · rfl
      · rfl
      · simp only [fstep]; rw [hy]; rfl
    rw [e]
    rfl

/-- **The transversal Hadamard on the frame**: it exchanges the bits of the two pictures on the
block `x`, with the faults of its locations. -/
theorem frun_thad {B L' : Type} [DecidableEq B] [DecidableEq L'] (β had : L' → Bool)
    (F : L' → Fault) (x : B) (lab : Fin 7 → L') (hh : ∀ i, had (lab i) = true) :
    ∀ (is : List (Fin 7)), is.Nodup → ∀ (s : PSt (B × Fin 7) L' × PSt (B × Fin 7) L'),
      let s' := frun β had F (is.map fun i => (lab i, .wait (x, i))) s
      (∀ p, s'.1.v p = if p.1 = x ∧ p.2 ∈ is then s.2.v p + (F (lab p.2)).1.1.1 else s.1.v p) ∧
      (∀ p, s'.2.v p = if p.1 = x ∧ p.2 ∈ is then s.1.v p + (F (lab p.2)).2.1.1 else s.2.v p) ∧
      s'.1.r = s.1.r ∧ s'.2.r = s.2.r
  | [], _, s => by simp [frun]
  | i :: is, hnd, s => by
    intro s'
    rw [List.nodup_cons] at hnd
    have hf : fstep (β (lab i)) (had (lab i)) (lab i) (.wait (x, i)) (F (lab i)) s =
        (⟨Function.update s.1.v (x, i) (s.2.v (x, i) + (F (lab i)).1.1.1), s.1.r⟩,
          ⟨Function.update s.2.v (x, i) (s.1.v (x, i) + (F (lab i)).2.1.1), s.2.r⟩) := by
      simp [fstep, hh]
    obtain ⟨h1, h2, h3, h4⟩ := frun_thad β had F x lab hh is hnd.2
      (⟨Function.update s.1.v (x, i) (s.2.v (x, i) + (F (lab i)).1.1.1), s.1.r⟩,
          ⟨Function.update s.2.v (x, i) (s.1.v (x, i) + (F (lab i)).2.1.1), s.2.r⟩)
    have hs' : s' = frun β had F (is.map fun i => (lab i, .wait (x, i)))
        (fstep (β (lab i)) (had (lab i)) (lab i) (.wait (x, i)) (F (lab i)) s) := rfl
    rw [hs', hf]
    refine ⟨fun p => ?_, fun p => ?_, h3, h4⟩
    · rw [h1]
      obtain ⟨p1, p2⟩ := p
      simp only [Function.update_apply, Prod.mk.injEq, List.mem_cons]
      by_cases ha : p1 = x <;> by_cases hb : p2 = i <;> simp_all
    · rw [h2]
      obtain ⟨p1, p2⟩ := p
      simp only [Function.update_apply, Prod.mk.injEq, List.mem_cons]
      by_cases ha : p1 = x <;> by_cases hb : p2 = i <;> simp_all

end FrameRuns

/-! ### The Hadamard gadget on the frame -/

section HGad

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem ftHad_ec (had : L → Bool) (k : Lnk P) (a : Bool × HLoc) :
    ftHad P had (DagExRec.Site.ec k a) = false := rfl

theorem frun_ecs (β had : L → Bool) (F : Site P → Fault) (l : L) (qs : List Q)
    (s : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) :
    frun (ftBasis P β false) (ftHad P had) F (ecsOf P l qs) s =
      (run (ftBasis P β false) (ecsOf P l qs) (fun t => (F t).1) 0 s.1,
        run (ftBasis P (fun l => !β l) true) (ecsOf P l qs) (fun t => (F t).2) 0 s.2) := by
  have hf : ∀ y ∈ ecsOf P l qs, ftHad P had y.1 = false := by
    intro y hy
    obtain ⟨k, a, -, -, he⟩ := mem_ecsOf (List.mem_map_of_mem (f := Prod.fst) hy)
    rw [he]
    rfl
  rw [frun_css _ _ _ _ hf]
  congr 2
  funext t
  exact (ftBasis_dual P β false t).symm

/-- **The Hadamard gadget on the frame**: on its block, the words of the two pictures are
exchanged, with the faults of the transversal locations (`fD`); nothing else changes. -/
theorem frun_gadH (β had : L → Bool) (F : Site P → Fault) (l : L) (q : Q)
    (hH : isHAt P had l = true) (s : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) :
    let s' := frun (ftBasis P β false) (ftHad P had) F (gadProg P l (.wait q)) s
    (∀ q', q' ≠ q → bw s'.1 q' = bw s.1 q' ∧ bw s'.2 q' = bw s.2 q') ∧
    bw s'.1 q = bw s.2 q + fD (gs P l) (fun t => (F t).1) ∧
    bw s'.2 q = bw s.1 q + fD (gs P l) (fun t => (F t).2) ∧ s'.1.r = s.1.r ∧ s'.2.r = s.2.r := by
  intro s'
  have hs' : s' = frun (ftBasis P β false) (ftHad P had) F (idleW l true)
      (frun (ftBasis P β false) (ftHad P had) F ((List.finRange 7).map fun i =>
        (gs P l (Sum.inr (false, i)), Op.wait ((Sum.inl q : BN Q L (Lnk P)), i)))
        (frun (ftBasis P β false) (ftHad P had) F
          (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l))) s)) := by
    simp only [s', gadProg_wait, frun, List.foldl_append]
  have hidle : ∀ (Pw : List (Site P × Op (FQ P))), (∀ y ∈ Pw, y.2 = .wait (idle l)) →
      (∀ y ∈ Pw, ftHad P had y.1 = false) → ∀ t,
      (∀ q', bw (frun (ftBasis P β false) (ftHad P had) F Pw t).1 q' = bw t.1 q' ∧
        bw (frun (ftBasis P β false) (ftHad P had) F Pw t).2 q' = bw t.2 q') ∧
      (frun (ftBasis P β false) (ftHad P had) F Pw t).1.r = t.1.r ∧
      (frun (ftBasis P β false) (ftHad P had) F Pw t).2.r = t.2.r := by
    intro Pw hw hf t
    rw [frun_css _ _ _ _ hf]
    have hns : ∀ y ∈ Pw, ∀ q' i, ((Sum.inl q' : BN Q L (Lnk P)), i) ∉ y.2.supp := by
      intro y hy q' i
      rw [hw y hy]
      simpa [Op.supp] using inl_ne_idle (P := P) q' i l
    have hnm : ∀ y ∈ Pw, ∀ u, y.2 ≠ .meas u := fun y hy u h => by rw [hw y hy] at h; cases h
    exact ⟨fun q' => ⟨funext fun i => run_v_of_notMem (fun y hy => hns y hy q' i) _,
      funext fun i => run_v_of_notMem (fun y hy => hns y hy q' i) _⟩,
      run_r_of_noMeas _ _ _ _ hnm _, run_r_of_noMeas _ _ _ _ hnm _⟩
  obtain ⟨a1, a2, a3⟩ := hidle (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l)))
    (fun y hy => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; rfl)
    (fun y hy => by obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; rfl) s
  set s₁ := frun (ftBasis P β false) (ftHad P had) F
    (pLabels.map fun p => (gs P l (Sum.inl p), .wait (idle l))) s
  set s₂ := frun (ftBasis P β false) (ftHad P had) F ((List.finRange 7).map fun i =>
    (gs P l (Sum.inr (false, i)), Op.wait ((Sum.inl q : BN Q L (Lnk P)), i))) s₁
  obtain ⟨c1, c2, c3⟩ := hidle (idleW l true)
    (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; rfl)
    (fun y hy => by obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy; rfl) s₂
  obtain ⟨b1, b2, b3, b4⟩ := frun_thad (ftBasis P β false) (ftHad P had) F (Sum.inl q)
    (fun i => gs P l (Sum.inr (false, i))) (fun i => hH) _ (List.nodup_finRange 7) s₁
  rw [hs']
  refine ⟨fun q' hq => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [(c1 q').1, ← (a1 q').1]
    funext i
    simp only [bw]
    rw [b1]
    simp [hq]
  · rw [(c1 q').2, ← (a1 q').2]
    funext i
    simp only [bw]
    rw [b2]
    simp [hq]
  · rw [(c1 q).1, ← (a1 q).2]
    funext i
    simp only [bw, Pi.add_apply]
    rw [b1]
    simp [fD]
  · rw [(c1 q).2, ← (a1 q).1]
    funext i
    simp only [bw, Pi.add_apply]
    rw [b2]
    simp [fD]
  · rw [c2, b3, a2]
  · rw [c3, b4, a3]

end HGad

/-! ### Lemma 14.5 at a Hadamard gate -/

section HStep

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β : L → Bool} {o : Bool} {Φ : Finset (Site P)}
  {F : Site P → PF} {ω : Site P → Bool}

/-- **The end of one step of Lemma 14.5 at a good location, in one picture**, when what the
gadget does is known only under cleanliness in both pictures (`Gf` is nonzero where the full fault
is): `CSSTower.finish_good` with the stronger hypothesis. -/
theorem finish_goodH (hF : ∀ s, s ∉ Φ → F s = 0) {Gf : Site P → PF}
    (hG : ∀ s, s ∉ Φ → Gf s = 0) (hFG : ∀ s, Gf s = 0 → F s = 0) {pre rest : List (L × Op Q)}
    {l : L} {op : Op Q} (hpre : pre ++ (l, op) :: rest = P) (hl : l ∉ badX hP Φ)
    {sC sC' : PSt Q L} {sF sG : PSt (FQ P) (Site P)} {tr trG : TrSt Q L} {r' : Site P → Bool}
    (hinv : Inv hP β Φ F ((l, op) :: rest) sC sF tr)
    (hloc : ∀ q, q ∉ op.supp → bw sG q = bw sF q ∧ trG.est q = tr.est q ∧ sC'.v q = sC.v q)
    (hreg : ∀ l', β l' = false → sC'.r l' = trG.reg l')
    (hword : ∀ q ∈ op.supp, Near (bw sG q + trG.est q) (sC'.v q) ∧
      (Clean Gf (gs P l) → (∀ q', LeadClean Gf l q') →
        Exact (bw sG q + trG.est q) (sC'.v q)))
    (hideal : Φ = ∅ → ∀ q ∈ op.supp, trG.est q = 0)
    (hr : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ op.supp → r' (DagExRec.Site.ec k a) =
      (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG).r (DagExRec.Site.ec k a)) :
    Inv hP β Φ F rest sC' (run (ftBasis P β o) (ecsOf P l op.supp) F ω sG)
        (trEcs P o l r' trG op.supp) := by
  obtain ⟨E1, E2, -, E4⟩ := ecs_x (β := β) (o := o) (F := F) (ω := ω) l op.supp op.supp_nodup
    sG trG r' hr
  have hclean : Φ = ∅ → ∀ s, Gf s = 0 := fun hΦ s => hG s (by simp [hΦ])
  have hgood : Φ = ∅ → ∀ q ∈ op.supp, Exact (bw sG q) (sC'.v q) := fun hΦ q hq => by
    have := (hword q hq).2 (fun g => hclean hΦ _) fun q' k _ _ a => hclean hΦ _
    rwa [hideal hΦ q hq, add_zero] at this
  refine ⟨fun l' hl' => by rw [E2, hreg l' hl'], fun q j hj hjg => ?_, fun hΦ q => ?_⟩
  · by_cases hq : q ∈ op.supp
    · obtain ⟨hk, hkc⟩ := link_of hP hpre hq hj
      obtain ⟨c1, c2⟩ := E4 q hq hk
      obtain ⟨n1, n2⟩ := hword q hq
      have hlc : LeadClean F j q ↔ ECClean F ⟨(l, q), hk⟩ := by
        rw [← hkc]
        exact leadClean_iff hP
      by_cases hec : ECClean F ⟨(l, q), hk⟩
      · have hx := (c1 hec).1
        rw [n1] at hx
        exact ⟨hx.near, fun _ => hx⟩
      · have hec' : ¬ECClean Gf ⟨(l, q), hk⟩ := fun h => hec fun a => hFG _ (h a)
        obtain ⟨hgc, hlc'⟩ := trail_faulty hG hl rfl (hkc ▸ hjg) hec'
        exact ⟨c2 (trail_single hF hl rfl (hkc ▸ hjg)) _ (n2 hgc hlc'),
          fun h => absurd (hlc.mp h) hec⟩
    · obtain ⟨g1, g2, g3⟩ := hloc q hq
      obtain ⟨e1, e2⟩ := E1 q (Or.inl hq)
      rw [e1, e2, g1, g2, g3]
      have hfu : BitTower.firstUse (skel ((l, op) :: rest)) q = some j := by
        simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, hq, hj]
      exact hinv.2.1 q j hfu hjg
  · by_cases hq : q ∈ op.supp
    · by_cases hk : BitTower.IsLink (skel P) (l, q)
      · exact (((E4 q hq hk).1 fun a => hFG _ (hclean hΦ _)).2 (hideal hΦ q hq)
          ⟨_, hgood hΦ q hq⟩).1
      · rw [(E1 q (Or.inr hk)).2, hideal hΦ q hq]
    · rw [(E1 q (Or.inl hq)).2, (hloc q hq).2.1, hinv.2.2 hΦ q]

omit [Fintype L] in
theorem leadClean_mono {Gf Fo : Site P → PF} (h : ∀ s, Gf s = 0 → Fo s = 0) {l : L} {q : Q}
    (hl : LeadClean Gf l q) : LeadClean Fo l q :=
  fun k hk hq a => h _ (hl k hk hq a)

/-- **The word of a picture after the Hadamard gadget** (at a good location): the word of the
other picture before it, with the faults of the transversal locations, decodes as it did. -/
theorem hword_had {Gf Fp Fo : Site P → PF} (hG : ∀ s, s ∉ Φ → Gf s = 0)
    (hp : ∀ s, Gf s = 0 → Fp s = 0) (ho : ∀ s, Gf s = 0 → Fo s = 0) {l : L}
    (hl : l ∉ badX hP Φ) (q : Q) {w e : W7} {b : Bool}
    (hin : Near (w + e) b ∧ (LeadClean Fo l q → Exact (w + e) b)) :
    Near (w + fD (gs P l) Fp + e) b ∧
      (Clean Gf (gs P l) → (∀ q', LeadClean Gf l q') → Exact (w + fD (gs P l) Fp + e) b) := by
  rw [add_right_comm]
  by_cases hc : Clean Gf (gs P l)
  · have h0 : fD (gs P l) Fp = 0 := funext fun i => by
      simp only [fD, hp _ (hc _)]
      rfl
    rw [h0, add_zero]
    exact ⟨hin.1, fun _ hlc => hin.2 (leadClean_mono ho (hlc q))⟩
  · obtain ⟨g₀, hg₀⟩ := gad_single (hP := hP) hG hl
    obtain ⟨i, x, -, hD, -⟩ := single_coup (F := Fp) (lab := gs P l)
      ⟨g₀, fun g hg => hp _ (hg₀ g hg)⟩
    rw [hD]
    exact ⟨(hin.2 (leadClean_mono ho (lead_of_gad hG hl hc q))).near_add_sing i x,
      fun h => absurd h hc⟩

end HStep

section HStep2

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β had : L → Bool} {Φ : Finset (Site P)} {F : Site P → Fault}

/-- The indicator of the faulty locations, as a fault of one picture. -/
def indF (F : Site P → Fault) (s : Site P) : PF :=
  if F s = 0 then 0 else ((true, false), false)

omit [Fintype L] in
theorem indF_zero {s : Site P} (h : indF F s = 0) : F s = 0 := by
  unfold indF at h
  split_ifs at h with hs
  · exact hs
  · exact absurd (congrArg (fun x : PF => x.1.1) h) (by decide)

omit [Fintype L] in
theorem frun_append (β' had' : L → Bool) (F' : L → Fault) (A B : List (L × Op Q))
    (s : PSt Q L × PSt Q L) :
    frun β' had' F' (A ++ B) s = frun β' had' F' B (frun β' had' F' A s) := by
  simp [frun, List.foldl_append]

/-- **One step of Lemma 14.5 at a Hadamard gate**, in both pictures: the invariants of the two
pictures are kept through the transversal Hadamard (which exchanges them) and the EC gadgets of
the outgoing link; a good Hadamard gate is ideal in `C`, a bad one gets the decoded outputs as its
fault. -/
theorem inv_step_had (hF : ∀ s, s ∉ Φ → F s = 0) {pre rest : List (L × Op Q)} {l : L} {q : Q}
    (hpre : pre ++ (l, .wait q) :: rest = P) (hh : had l = true) (hH : isHAt P had l = true)
    {sCx sCz : PSt Q L} {sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)} {trx trz : TrSt Q L}
    {rX rZ : Site P → Bool}
    (hix : Inv hP β Φ (fun s => (F s).1) ((l, .wait q) :: rest) sCx sF.1 trx)
    (hiz : Inv hP (fun l => !β l) Φ (fun s => (F s).2) ((l, .wait q) :: rest) sCz sF.2 trz)
    (hrX : ∀ s ∈ (blockProg P (l, .wait q)).map Prod.fst, rX s =
      (frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, .wait q)) sF).1.r s)
    (hrZ : ∀ s ∈ (blockProg P (l, .wait q)).map Prod.fst, rZ s =
      (frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, .wait q)) sF).2.r s) :
    ∃ g : Fault, (l ∉ badX hP Φ → g = 0) ∧
      Inv hP β Φ (fun s => (F s).1) rest (fstep (β l) (had l) l (.wait q) g (sCx, sCz)).1
        (frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, .wait q)) sF).1
        (trStepH P had β false rX rZ (trx, trz) (l, .wait q)).1 ∧
      Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest
        (fstep (β l) (had l) l (.wait q) g (sCx, sCz)).2
        (frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, .wait q)) sF).2
        (trStepH P had β false rX rZ (trx, trz) (l, .wait q)).2 := by
  set FX : Site P → PF := fun s => (F s).1
  set FZ : Site P → PF := fun s => (F s).2
  set sG := frun (ftBasis P β false) (ftHad P had) F (gadProg P l (.wait q)) sF
  have hblock : frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, .wait q)) sF =
      (run (ftBasis P β false) (ecsOf P l [q]) FX 0 sG.1,
        run (ftBasis P (fun l => !β l) true) (ecsOf P l [q]) FZ 0 sG.2) := by
    rw [blockProg, frun_append, frun_ecs]
    rfl
  obtain ⟨g1, g2, g3, g4, g5⟩ := frun_gadH β had F l q hH sF
  have hmemE : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ [q] →
      (DagExRec.Site.ec k a : Site P) ∈ (blockProg P (l, .wait q)).map Prod.fst := by
    intro k a hk hq
    rw [blockProg_fst, List.mem_append]
    exact Or.inr (mem_ecsOf_of hk hq a)
  have hrx : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ (Op.wait q).supp →
      rX (DagExRec.Site.ec k a) = (run (ftBasis P β false) (ecsOf P l (Op.wait q).supp) FX 0
        sG.1).r (DagExRec.Site.ec k a) := fun k a hk hq => by
    rw [hrX _ (hmemE k a hk hq), hblock]
    rfl
  have hrz : ∀ (k : Lnk P) a, k.val.1 = l → k.val.2 ∈ (Op.wait q).supp →
      rZ (DagExRec.Site.ec k a) = (run (ftBasis P (fun l => !β l) true)
        (ecsOf P l (Op.wait q).supp) FZ 0 sG.2).r (DagExRec.Site.ec k a) := fun k a hk hq => by
    rw [hrZ _ (hmemE k a hk hq), hblock]
    rfl
  have htr : trStepH P had β false rX rZ (trx, trz) (l, .wait q) =
      (trEcs P false l rX ⟨Function.update trx.est q (trz.est q), trx.reg⟩ [q],
        trEcs P true l rZ ⟨Function.update trz.est q (trx.est q), trz.reg⟩ [q]) := by
    simp [trStepH, hh]
  rw [hblock, htr, hh]
  have hfu : BitTower.firstUse (skel ((l, Op.wait q) :: rest)) q = some l := by
    simp [skel_cons, BitTower.firstUse_cons, Op.supp_toBit, Op.supp]
  have hfs : ∀ g : Fault, fstep (β l) true l (.wait q) g (sCx, sCz) =
      (⟨Function.update sCx.v q (sCz.v q + g.1.1.1), sCx.r⟩,
        ⟨Function.update sCz.v q (sCx.v q + g.2.1.1), sCz.r⟩) := fun g => by simp [fstep]
  have hFX : ∀ s, s ∉ Φ → FX s = 0 := fun s hs => by simp only [FX, hF s hs]; rfl
  have hFZ : ∀ s, s ∉ Φ → FZ s = 0 := fun s hs => by simp only [FZ, hF s hs]; rfl
  have hG : ∀ s, s ∉ Φ → indF F s = 0 := fun s hs => by simp [indF, hF s hs]
  have hGX : ∀ s, indF F s = 0 → FX s = 0 := fun s h => by simp only [FX, indF_zero h]; rfl
  have hGZ : ∀ s, indF F s = 0 → FZ s = 0 := fun s h => by simp only [FZ, indF_zero h]; rfl
  set trGx : TrSt Q L := ⟨Function.update trx.est q (trz.est q), trx.reg⟩
  set trGz : TrSt Q L := ⟨Function.update trz.est q (trx.est q), trz.reg⟩
  by_cases hl : l ∈ badX hP Φ
  · set Dx := dec (bw (run (ftBasis P β false) (ecsOf P l [q]) FX 0 sG.1) q +
      (trEcs P false l rX trGx [q]).est q)
    set Dz := dec (bw (run (ftBasis P (fun l => !β l) true) (ecsOf P l [q]) FZ 0 sG.2) q +
      (trEcs P true l rZ trGz [q]).est q)
    refine ⟨(((Dx + sCz.v q, false), false), ((Dz + sCx.v q, false), false)),
      fun h => absurd hl h, ?_, ?_⟩
    · rw [hfs]
      refine finish_bad (o := false) (ω := 0) hpre hl hix (fun q' hq' => ?_) hix.1
        (fun q₀ hq₀ _ => ?_) hrx
      · have hne : q' ≠ q := by simpa [Op.supp] using hq'
        exact ⟨(g1 q' hne).1, by simp [trGx, hne], by simp [hne]⟩
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        simp only [Function.update_self]
        change sCz.v q₀ + (Dx + sCz.v q₀) = Dx
        cases sCz.v q₀ <;> cases Dx <;> rfl
    · rw [hfs]
      refine finish_bad (o := true) (ω := 0) hpre hl hiz (fun q' hq' => ?_) hiz.1
        (fun q₀ hq₀ _ => ?_) hrz
      · have hne : q' ≠ q := by simpa [Op.supp] using hq'
        exact ⟨(g1 q' hne).2, by simp [trGz, hne], by simp [hne]⟩
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        simp only [Function.update_self]
        change sCx.v q₀ + (Dz + sCx.v q₀) = Dz
        cases sCx.v q₀ <;> cases Dz <;> rfl
  · refine ⟨0, fun _ => rfl, ?_, ?_⟩
    · rw [hfs]
      refine finish_goodH (o := false) (ω := 0) hFX hG hGX hpre hl hix (fun q' hq' => ?_) hix.1
        (fun q₀ hq₀ => ?_) (fun hΦ q₀ hq₀ => ?_) hrx
      · have hne : q' ≠ q := by simpa [Op.supp] using hq'
        exact ⟨(g1 q' hne).1, by simp [trGx, hne], by simp [hne]⟩
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        have e2 : bw sG.1 q₀ = bw sF.2 q₀ + fD (gs P l) FX := g2
        have ev : (⟨Function.update sCx.v q₀ (sCz.v q₀ + (0 : Fault).1.1.1), sCx.r⟩ :
            PSt Q L).v q₀ = sCz.v q₀ := by simp
        have et : trGx.est q₀ = trz.est q₀ := by simp [trGx]
        rw [ev, et, e2]
        exact hword_had (hP := hP) hG hGX hGZ hl q₀ (hiz.2.1 q₀ l hfu hl)
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        simp only [trGx, Function.update_self]
        exact hiz.2.2 hΦ q₀
    · rw [hfs]
      refine finish_goodH (o := true) (ω := 0) hFZ hG hGZ hpre hl hiz (fun q' hq' => ?_) hiz.1
        (fun q₀ hq₀ => ?_) (fun hΦ q₀ hq₀ => ?_) hrz
      · have hne : q' ≠ q := by simpa [Op.supp] using hq'
        exact ⟨(g1 q' hne).2, by simp [trGz, hne], by simp [hne]⟩
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        have e3 : bw sG.2 q₀ = bw sF.1 q₀ + fD (gs P l) FZ := g3
        have ev : (⟨Function.update sCz.v q₀ (sCx.v q₀ + (0 : Fault).2.1.1), sCz.r⟩ :
            PSt Q L).v q₀ = sCx.v q₀ := by simp
        have et : trGz.est q₀ = trx.est q₀ := by simp [trGz]
        rw [ev, et, e3]
        exact hword_had (hP := hP) hG hGZ hGX hl q₀ (hix.2.1 q₀ l hfu hl)
      · simp only [Op.supp, List.mem_singleton] at hq₀
        subst hq₀
        simp only [trGz, Function.update_self]
        exact hix.2.2 hΦ q₀

end HStep2

/-! ### Lemma 14.5 along the circuit, both pictures -/

section Run

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- The fault of one picture that a fresh bit amounts to (at a preparation or measurement whose
picture randomizes). -/
def gw (b : Bool) (op : Op Q) (w : Bool) : PF :=
  (((b && isPM op) && w, false), false)

theorem step_gauge (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) (s : PSt Q L) :
    step b l op (f + gw b op w) false s = step b l op f w s := by
  cases op <;> cases b <;> cases w <;> simp [step, gw, isPM] <;> grind

omit [DecidableEq Q] in
theorem gw_gauge (b : Bool) (op : Op Q) (wx wz : Bool) :
    ∃ x, ((gw b op wx, gw (!b) op wz) : Fault) = gaugeF b op x := by
  cases op <;> cases b
  all_goals first
    | exact ⟨wz, by simp [gw, gaugeF, isPM]; rfl⟩
    | exact ⟨wx, by simp [gw, gaugeF, isPM]; rfl⟩

theorem frun_congr (β had : L → Bool) {F G : L → Fault} {P : List (L × Op Q)}
    (h : ∀ x ∈ P, F x.1 = G x.1) (s : PSt Q L × PSt Q L) : frun β had F P s = frun β had G P s := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [frun, List.foldl_cons]
    rw [h x List.mem_cons_self]
    exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

end Run

section Run2

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] [Fintype L] {P : List (L × Op Q)}
  {hP : (P.map Prod.fst).Nodup} {β had : L → Bool} {Φ : Finset (Site P)} {F : Site P → Fault}

omit [Fintype L] in
theorem ftHad_block {l : L} {op : Op Q} (h : isHAt P had l = false) :
    ∀ y ∈ blockProg P (l, op), ftHad P had y.1 = false := by
  intro y hy
  have hm := List.mem_map_of_mem (f := Prod.fst) hy
  rw [blockProg_fst, List.mem_append] at hm
  rcases hm with hm | hm
  · obtain ⟨g, -, hg⟩ := List.mem_map.mp hm
    rw [← hg]
    rcases g with p | ⟨_ | _, i⟩
    · rfl
    · exact h
    · rfl
  · obtain ⟨k, a, -, -, he⟩ := mem_ecsOf hm
    rw [he]
    rfl

omit [Fintype L] in
/-- The block of a location that is not a Hadamard gate acts on the two pictures separately. -/
theorem frun_css_block (F : Site P → Fault) {l : L} {op : Op Q} (h : isHAt P had l = false)
    (s : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) :
    frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, op)) s =
      (run (ftBasis P β false) (blockProg P (l, op)) (fun s => (F s).1) 0 s.1,
        run (ftBasis P (fun l => !β l) true) (blockProg P (l, op)) (fun s => (F s).2) 0 s.2) := by
  have hdual : (fun s => !ftBasis P β false s) = ftBasis P (fun l => !β l) true :=
    funext fun s => (ftBasis_dual P β false s).symm
  rw [frun_css _ _ F _ (ftHad_block h) s, hdual]

omit [Fintype L] in
/-- The decoder treats a location that is not a Hadamard gate in the two pictures separately. -/
theorem trStepH_of_not (o : Bool) (rX rZ : Site P → Bool) (t : TrSt Q L × TrSt Q L)
    {x : L × Op Q} (h : had x.1 = false ∨ opWait x.2 = false) :
    trStepH P had β o rX rZ t x =
      (trStep P β o rX t.1 x, trStep P (fun l => !β l) (!o) rZ t.2 x) := by
  obtain ⟨l, op⟩ := x
  cases op with
  | wait q =>
    rcases h with h | h
    · simp [trStepH, h]
    · simp [opWait] at h
  | _ => rfl

/-- **One step of Lemma 14.5 on the Pauli frames** of circuits with Hadamard gates, at any location
`(l, op)`: from states satisfying the invariants of the two pictures before `(l, op)`, the block of
`(l, op)` in `FT(C)` leads to states satisfying them before `rest`, for a fault `g` of `C` at `l`
that is trivial (`gaugeF`) when `l` is good. -/
theorem exists_inv_step (hF : ∀ s, s ∉ Φ → F s = 0) {rX rZ : Site P → Bool}
    {rest pre : List (L × Op Q)} {l : L} {op : Op Q} (hpre : pre ++ (l, op) :: rest = P)
    {sCx sCz : PSt Q L} {sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)} {trx trz : TrSt Q L}
    (hix : Inv hP β Φ (fun s => (F s).1) ((l, op) :: rest) sCx sF.1 trx)
    (hiz : Inv hP (fun l => !β l) Φ (fun s => (F s).2) ((l, op) :: rest) sCz sF.2 trz)
    {sB : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)}
    (hsB : sB = frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, op)) sF)
    (hrBX : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rX s = sB.1.r s)
    (hrBZ : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rZ s = sB.2.r s) :
    ∃ g : Fault, (l ∉ badX hP Φ → ∃ b, g = gaugeF (β l) op b) ∧
      Inv hP β Φ (fun s => (F s).1) rest (fstep (β l) (had l) l op g (sCx, sCz)).1 sB.1
        (trStepH P had β false rX rZ (trx, trz) (l, op)).1 ∧
      Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest
        (fstep (β l) (had l) l op g (sCx, sCz)).2 sB.2
        (trStepH P had β false rX rZ (trx, trz) (l, op)).2 := by
  have hFX : ∀ s, s ∉ Φ → (fun s => (F s).1) s = 0 := fun s hs => by
    simp only [hF s hs]; rfl
  have hFZ : ∀ s, s ∉ Φ → (fun s => (F s).2) s = 0 := fun s hs => by
    simp only [hF s hs]; rfl
  by_cases hH : isHAt P had l = true
  · have hmem : (l, op) ∈ P := by rw [← hpre]; simp
    rw [isHAt_of_mem hP had hmem] at hH
    obtain ⟨q, rfl⟩ : ∃ q, op = .wait q := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hH
    have hh : had l = true := by simpa [opWait] using hH
    have hH' : isHAt P had l = true := by rw [isHAt_of_mem hP had hmem, hh]; rfl
    obtain ⟨g, hg0, i1, i2⟩ := inv_step_had (hP := hP) (rX := rX) (rZ := rZ) hF hpre hh hH'
      hix hiz
      (fun s hs => by rw [hrBX s hs, hsB]) (fun s hs => by rw [hrBZ s hs, hsB])
    rw [← hsB] at i1 i2
    exact ⟨g, fun hl => ⟨false, by rw [hg0 hl]; rfl⟩, i1, i2⟩
  · have hH0 : isHAt P had l = false := by simpa using hH
    have hcss := frun_css_block (β := β) (op := op) F hH0 sF
    rw [← hsB] at hcss
    obtain ⟨fx, wx, hfx, -, ix⟩ := inv_step (o := false) (ω := 0) hFX hpre hix
      (r' := rX) (fun s hs => by rw [hrBX s hs, hcss])
    obtain ⟨fz, wz, hfz, -, iz⟩ := inv_step (o := true) (ω := 0) hFZ hpre hiz
      (r' := rZ) (fun s hs => by rw [hrBZ s hs, hcss])
    have hnH : had l = false ∨ opWait op = false := by
      rw [isHAt_of_mem hP had (op := op) (by rw [← hpre]; simp)] at hH0
      exact Bool.and_eq_false_iff.mp hH0
    have hfs : fstep (β l) (had l) l op (fx + gw (β l) op wx, fz + gw (!β l) op wz)
        (sCx, sCz) = (step (β l) l op fx wx sCx, step (!β l) l op fz wz sCz) := by
      have : fstep (β l) (had l) l op (fx + gw (β l) op wx, fz + gw (!β l) op wz)
          (sCx, sCz) = pstep (β l) l op (fx + gw (β l) op wx, fz + gw (!β l) op wz) false
            (sCx, sCz) := by
        cases op with
        | wait q =>
          rcases hnH with h | h
          · simp only [fstep, h]; rfl
          · simp [opWait] at h
        | _ => rfl
      rw [this]
      simp only [pstep, step_gauge]
    have htrs := trStepH_of_not (P := P) (β := β) false rX rZ (trx, trz) (x := (l, op)) hnH
    refine ⟨(fx + gw (β l) op wx, fz + gw (!β l) op wz), fun hl => ?_, ?_, ?_⟩
    · rw [hfx hl, hfz hl, zero_add, zero_add]
      exact gw_gauge _ _ _ _
    · rw [hfs, htrs, hcss]
      exact ix
    · rw [hfs, htrs, hcss]
      exact iz

/-- **Lemma 14.5 for circuits with Hadamard gates, on the Pauli frames** (both pictures): from
states satisfying the invariants of the two pictures before the locations `rest`, the Pauli frame of
`C` with faults `G` that vanish at the good locations up to trivial faults (`gaugeF`) has the
records decoded from the Pauli frame of `FT(C)`. -/
theorem exists_run_xz (hF : ∀ s, s ∉ Φ → F s = 0) (rX rZ : Site P → Bool) :
    ∀ (rest pre : List (L × Op Q)), pre ++ rest = P → ∀ (sCx sCz : PSt Q L)
      (sF : PSt (FQ P) (Site P) × PSt (FQ P) (Site P)) (trx trz : TrSt Q L),
      Inv hP β Φ (fun s => (F s).1) rest sCx sF.1 trx →
      Inv hP (fun l => !β l) Φ (fun s => (F s).2) rest sCz sF.2 trz →
      rX = (frun (ftBasis P β false) (ftHad P had) F (rest.flatMap (blockProg P)) sF).1.r →
      rZ = (frun (ftBasis P β false) (ftHad P had) F (rest.flatMap (blockProg P)) sF).2.r →
      ∃ G : L → Fault, (∀ x ∈ rest, x.1 ∉ badX hP Φ → ∃ b, G x.1 = gaugeF (β x.1) x.2 b) ∧
        (∀ l, β l = false → (frun β had G rest (sCx, sCz)).1.r l =
          (trackH P had β false rX rZ rest (trx, trz)).1.reg l) ∧
        (∀ l, β l = true → (frun β had G rest (sCx, sCz)).2.r l =
          (trackH P had β false rX rZ rest (trx, trz)).2.reg l)
  | [], _, _, sCx, sCz, sF, trx, trz, hix, hiz, _, _ =>
    ⟨0, fun _ h _ => absurd h List.not_mem_nil, fun l hl => hix.1 l hl,
      fun l hl => hiz.1 l (by simp [hl])⟩
  | (l, op) :: rest, pre, hpre, sCx, sCz, sF, trx, trz, hix, hiz, hrX, hrZ => by
    have hlrest := (link_facts hP hpre).2.2
    have hpre' : (pre ++ [(l, op)]) ++ rest = P := by simpa using hpre
    obtain ⟨sB, hsB⟩ : ∃ x, x = frun (ftBasis P β false) (ftHad P had) F (blockProg P (l, op)) sF :=
      ⟨_, rfl⟩
    have hsplit : frun (ftBasis P β false) (ftHad P had) F (((l, op) :: rest).flatMap
        (blockProg P)) sF = frun (ftBasis P β false) (ftHad P had) F (rest.flatMap (blockProg P))
          sB := by
      rw [List.flatMap_cons, frun_append, hsB]
    have hnot : ∀ s ∈ (blockProg P (l, op)).map Prod.fst,
        s ∉ (rest.flatMap (blockProg P)).map Prod.fst := by
      intro s hs hm
      rw [List.map_flatMap, List.mem_flatMap] at hm
      obtain ⟨y, hy, hsy⟩ := hm
      have h1 : owner P s = l := owner_of_mem_block hs
      have h2 : owner P s = y.1 := owner_of_mem_block hsy
      exact hlrest (List.mem_map.mpr ⟨y, hy, h2.symm.trans h1⟩)
    have hrBX : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rX s = sB.1.r s := by
      intro s hs
      rw [hrX, hsplit]
      exact (frun_r_notMem _ _ _ (hnot s hs) sB).1
    have hrBZ : ∀ s ∈ (blockProg P (l, op)).map Prod.fst, rZ s = sB.2.r s := by
      intro s hs
      rw [hrZ, hsplit]
      exact (frun_r_notMem _ _ _ (hnot s hs) sB).2
    obtain ⟨g, hg, hix', hiz'⟩ := exists_inv_step (had := had) hF hpre hix hiz hsB hrBX hrBZ
    obtain ⟨G, hG, hrx, hrz⟩ := exists_run_xz hF rX rZ rest (pre ++ [(l, op)]) hpre' _ _ sB _ _
      hix' hiz' (by rw [hrX, hsplit]) (by rw [hrZ, hsplit])
    have hcong : frun β had (Function.update G l g) rest
        (fstep (β l) (had l) l op g (sCx, sCz)) =
        frun β had G rest (fstep (β l) (had l) l op g (sCx, sCz)) :=
      frun_congr β had (fun x hx => by
        have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        simp [this]) _
    refine ⟨Function.update G l g, fun x hx hxb => ?_, fun l' hl' => ?_, fun l' hl' => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · simpa using hg hxb
      · have : x.1 ≠ l := fun he => hlrest (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
        rw [Function.update_of_ne this]
        exact hG x hx hxb
    · simp only [frun, List.foldl_cons, Function.update_self]
      rw [← frun, hcong]
      exact hrx l' hl'
    · simp only [frun, List.foldl_cons, Function.update_self]
      rw [← frun, hcong]
      exact hrz l' hl'

end Run2

/-! ### The decoder reads each picture on its own measurements -/

section Congr

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem trEcs_congr (β : L → Bool) (o : Bool) {r r' : Site P → Bool}
    (h : ∀ s, ftBasis P β o s = false → r s = r' s) (l : L) (qs : List Q) (tr : TrSt Q L) :
    trEcs P o l r tr qs = trEcs P o l r' tr qs := by
  have he : ∀ (k : Lnk P) (hh : Bool) (g : HLoc), hBasis (o + hh + 1) (o + hh) g = false →
      r (es P k hh g) = r' (es P k hh g) := fun k hh g hb => h _ hb
  have hhalf : ∀ (t : Bool) (k : Lnk P) (hh : Bool), o + hh = t → ∀ tr' : TrSt Q L,
      trHalf P t k hh r tr' = trHalf P t k hh r' tr' := by
    intro t k hh ht tr'
    cases t
    · have : hRec (es P k hh) r = hRec (es P k hh) r' := funext fun i =>
        he k hh _ (by simp only [hBasis, ht])
      simp only [trHalf, Bool.false_eq_true, ↓reduceIte, this]
    · have : pRec (es P k hh) r = pRec (es P k hh) r' := funext fun j => funext fun i =>
        he k hh _ (by simp only [hBasis, ht]; rfl)
      simp only [trHalf, ↓reduceIte, this]
  have hec : ∀ k tr', trEC P o k r tr' = trEC P o k r' tr' := by
    intro k tr'
    unfold trEC
    rw [hhalf o k false (by cases o <;> rfl), hhalf (o + 1) k true rfl]
  unfold trEcs
  suffices H : ∀ (qs : List Q) (t0 : TrSt Q L),
      qs.foldl (fun tr q => if h : BitTower.IsLink (skel P) (l, q) then
        trEC P o ⟨(l, q), h⟩ r tr else tr) t0 =
      qs.foldl (fun tr q => if h : BitTower.IsLink (skel P) (l, q) then
        trEC P o ⟨(l, q), h⟩ r' tr else tr) t0 from H _ _
  intro qs
  induction qs with
  | nil => exact fun _ => by simp only [List.foldl_nil]
  | cons q qs ih =>
    intro t0
    simp only [List.foldl_cons]
    by_cases hk : BitTower.IsLink (skel P) (l, q)
    · rw [dite_eq_left hk, dite_eq_left hk, hec]
      exact ih _
    · rw [dite_eq_right hk, dite_eq_right hk]
      exact ih _

theorem trStep_congr (β : L → Bool) (o : Bool) {r r' : Site P → Bool}
    (h : ∀ s, ftBasis P β o s = false → r s = r' s) (tr : TrSt Q L) (x : L × Op Q) :
    trStep P β o r tr x = trStep P β o r' tr x := by
  obtain ⟨l, op⟩ := x
  have hg : ∀ (g : HLoc), hBasis (β l) (β l) g = false → r (gs P l g) = r' (gs P l g) :=
    fun g hb => h _ hb
  have hgad : trGad P (β l) l r tr op = trGad P (β l) l r' tr op := by
    cases op with
    | prep q =>
      cases hb : β l
      · have : pRec (gs P l) r = pRec (gs P l) r' := funext fun j => funext fun i =>
          hg _ (by rw [hb]; rfl)
        simp only [trGad, Bool.false_eq_true, ↓reduceIte, this]
      · simp only [trGad, ↓reduceIte]
    | meas q =>
      cases hb : β l
      · have h1 : pRec (gs P l) r = pRec (gs P l) r' := funext fun j => funext fun i =>
          hg _ (by rw [hb]; rfl)
        have h2 : hRec (gs P l) r = hRec (gs P l) r' := funext fun i => hg _ (by rw [hb]; rfl)
        simp only [trGad, Bool.false_eq_true, ↓reduceIte, h1, h2]
      · simp only [trGad, ↓reduceIte]
    | cnot a c hac => simp only [trGad]
    | wait q => simp only [trGad]
  unfold trStep
  rw [hgad]
  exact trEcs_congr β o h l _ _

/-- **The decoder of `FT(C)` reads the X picture on the `Z` measurements and the Z picture on the
`X` measurements**. -/
theorem trackH_congr (had β : L → Bool) {rX rZ r : Site P → Bool}
    (hX : ∀ s, ftBasis P β false s = false → rX s = r s)
    (hZ : ∀ s, ftBasis P β false s = true → rZ s = r s) :
    ∀ (xs : List (L × Op Q)) (t : TrSt Q L × TrSt Q L),
      trackH P had β false rX rZ xs t = trackH P had β false r r xs t := by
  have hZ' : ∀ s, ftBasis P (fun l => !β l) true s = false → rZ s = r s := fun s hs =>
    hZ s (by rw [← Bool.not_eq_false', ← ftBasis_dual]; exact hs)
  intro xs
  induction xs with
  | nil => exact fun _ => by simp only [trackH, List.foldl_nil]
  | cons x xs ih =>
    intro t
    have e1 : trackH P had β false rX rZ (x :: xs) t =
        trackH P had β false rX rZ xs (trStepH P had β false rX rZ t x) := rfl
    have e2 : trackH P had β false r r (x :: xs) t =
        trackH P had β false r r xs (trStepH P had β false r r t x) := rfl
    have e3 : trStepH P had β false rX rZ t x = trStepH P had β false r r t x := by
      obtain ⟨l, op⟩ := x
      cases op with
      | wait q =>
        simp only [trStepH, Bool.not_false]
        split_ifs
        · rw [trEcs_congr β false hX, trEcs_congr _ true hZ']
        · rw [trStep_congr β false hX, trStep_congr _ true hZ']
      | _ =>
        simp only [trStepH, Bool.not_false]
        rw [trStep_congr β false hX, trStep_congr _ true hZ']
    rw [e1, e2, ih, e3]

end Congr

/-! ### The ideal records of `FT(C)` are valid -/

section Support

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem dot_group {S I : Type} [Fintype S] [Fintype I] (grp : I → S)
    (hg : Function.Injective grp) (c r : S → Bool) (w : I → Bool) (h1 : ∀ i, c (grp i) = w i)
    (h2 : ∀ s, (∀ i, s ≠ grp i) → c s = false) : c ⬝ᵥ r = w ⬝ᵥ fun i => r (grp i) := by
  classical
  unfold dotProduct
  have hsub : ∑ s ∈ Finset.univ.image grp, c s * r s = ∑ s, c s * r s := by
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    have : ∀ i, s ≠ grp i := fun i he => hs (by
      rw [he]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
    rw [h2 s this]
    rfl
  rw [← hsub, Finset.sum_image (fun i _ j _ he => hg he)]
  exact Finset.sum_congr rfl fun i _ => by rw [h1]

/-- The check of the word `w` on the transversal measurement of the gadget of `l₀`. -/
def chkG (l₀ : L) (w : W7) : Site P → Bool
  | Sum.inr ⟨l, Sum.inr (true, i)⟩ => decide (l = l₀) && w i
  | _ => false

/-- The check of the word `w` on the comparison `j₀` of the ancilla of the gadget of `l₀`. -/
def chkGP (l₀ : L) (j₀ : Fin 2) (w : W7) : Site P → Bool
  | Sum.inr ⟨l, Sum.inl (Sum.inr (j, true, i))⟩ => decide (l = l₀) && decide (j = j₀) && w i
  | _ => false

/-- The check of the word `w` on the transversal measurement of the half `h₀` of the EC gadget
of `k₀`. -/
def chkE (k₀ : Lnk P) (h₀ : Bool) (w : W7) : Site P → Bool
  | Sum.inl (k, (h, Sum.inr (true, i))) => decide (k = k₀) && decide (h = h₀) && w i
  | _ => false

/-- The check of the word `w` on the comparison `j₀` of the ancilla of the half `h₀` of the EC
gadget of `k₀`. -/
def chkEP (k₀ : Lnk P) (h₀ : Bool) (j₀ : Fin 2) (w : W7) : Site P → Bool
  | Sum.inl (k, (h, Sum.inl (Sum.inr (j, true, i)))) =>
    decide (k = k₀) && decide (h = h₀) && decide (j = j₀) && w i
  | _ => false

variable [Fintype Q] [Fintype L]

theorem chkG_dot (l₀ : L) (w : W7) (r : Site P → Bool) :
    chkG l₀ w ⬝ᵥ r = w ⬝ᵥ hRec (gs P l₀) r := by
  refine dot_group (fun i => gs P l₀ (Sum.inr (true, i)))
    (fun i j h => by simpa using (gs_injective l₀) h) _ r w (fun i => by simp [chkG, gs,
      DagExRec.Site.gad]) fun s hs => ?_
  rcases s with ⟨k, h, g⟩ | ⟨l, g⟩
  · rfl
  · rcases g with p | ⟨_ | _, i⟩
    · rfl
    · rfl
    · by_cases hl : l = l₀
      · subst hl; exact absurd rfl (hs i)
      · simp [chkG, hl]

theorem chkGP_dot (l₀ : L) (j₀ : Fin 2) (w : W7) (r : Site P → Bool) :
    chkGP l₀ j₀ w ⬝ᵥ r = w ⬝ᵥ pRec (gs P l₀) r j₀ := by
  refine dot_group (fun i => gs P l₀ (Sum.inl (Sum.inr (j₀, true, i))))
    (fun i j h => by simpa using (gs_injective l₀) h) _ r w (fun i => by simp [chkGP, gs,
      DagExRec.Site.gad]) fun s hs => ?_
  rcases s with ⟨k, h, g⟩ | ⟨l, g⟩
  · rfl
  · rcases g with (p | ⟨j, _ | _, i⟩) | x
    · rfl
    · rfl
    · by_cases hl : l = l₀
      · subst hl
        by_cases hj : j = j₀
        · subst hj; exact absurd rfl (hs i)
        · simp [chkGP, hj]
      · simp [chkGP, hl]
    · rfl

theorem chkE_dot (k₀ : Lnk P) (h₀ : Bool) (w : W7) (r : Site P → Bool) :
    chkE k₀ h₀ w ⬝ᵥ r = w ⬝ᵥ hRec (es P k₀ h₀) r := by
  refine dot_group (fun i => es P k₀ h₀ (Sum.inr (true, i)))
    (fun i j h => by simpa using (es_injective k₀ h₀) h) _ r w (fun i => by simp [chkE, es,
      DagExRec.Site.ec]) fun s hs => ?_
  rcases s with ⟨k, h, g⟩ | ⟨l, g⟩
  · rcases g with p | ⟨_ | _, i⟩
    · rfl
    · rfl
    · by_cases hk : k = k₀
      · subst hk
        by_cases hh : h = h₀
        · subst hh; exact absurd rfl (hs i)
        · simp [chkE, hh]
      · simp [chkE, hk]
  · rfl

theorem chkEP_dot (k₀ : Lnk P) (h₀ : Bool) (j₀ : Fin 2) (w : W7) (r : Site P → Bool) :
    chkEP k₀ h₀ j₀ w ⬝ᵥ r = w ⬝ᵥ pRec (es P k₀ h₀) r j₀ := by
  refine dot_group (fun i => es P k₀ h₀ (Sum.inl (Sum.inr (j₀, true, i))))
    (fun i j h => by simpa using (es_injective k₀ h₀) h) _ r w (fun i => by simp [chkEP, es,
      DagExRec.Site.ec]) fun s hs => ?_
  rcases s with ⟨k, h, g⟩ | ⟨l, g⟩
  · rcases g with (p | ⟨j, _ | _, i⟩) | x
    · rfl
    · rfl
    · by_cases hk : k = k₀
      · subst hk
        by_cases hh : h = h₀
        · subst hh
          by_cases hj : j = j₀
          · subst hj; exact absurd rfl (hs i)
          · simp [chkEP, hj]
        · simp [chkEP, hh]
      · simp [chkEP, hk]
    · rfl
  · rfl

end Support

section Support2

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem hRec_gs_chkG (l l₀ : L) (w : W7) :
    hRec (gs P l) (chkG l₀ w) = if l = l₀ then w else 0 := by
  funext i
  by_cases h : l = l₀ <;> simp [hRec, chkG, gs, DagExRec.Site.gad, h, bool_zero_eq_false]

theorem pRec_gs_chkGP (l l₀ : L) (j j₀ : Fin 2) (w : W7) :
    pRec (gs P l) (chkGP l₀ j₀ w) j = if l = l₀ ∧ j = j₀ then w else 0 := by
  funext i
  by_cases h : l = l₀ <;> by_cases h' : j = j₀ <;>
    simp [pRec, chkGP, gs, DagExRec.Site.gad, h, h', bool_zero_eq_false]

theorem hRec_es_chkE (k k₀ : Lnk P) (h h₀ : Bool) (w : W7) :
    hRec (es P k h) (chkE k₀ h₀ w) = if k = k₀ ∧ h = h₀ then w else 0 := by
  funext i
  by_cases e : k = k₀ <;> by_cases e' : h = h₀ <;>
    simp [hRec, chkE, es, DagExRec.Site.ec, e, e', bool_zero_eq_false]

theorem pRec_es_chkEP (k k₀ : Lnk P) (h h₀ : Bool) (j j₀ : Fin 2) (w : W7) :
    pRec (es P k h) (chkEP k₀ h₀ j₀ w) j = if k = k₀ ∧ h = h₀ ∧ j = j₀ then w else 0 := by
  funext i
  by_cases e : k = k₀ <;> by_cases e' : h = h₀ <;> by_cases e'' : j = j₀ <;>
    simp [pRec, chkEP, es, DagExRec.Site.ec, e, e', e'', bool_zero_eq_false]

theorem syn_ite {c : Prop} [Decidable c] {w : W7} (hw : syn w = 0) :
    syn (if c then w else 0) = 0 := by
  split_ifs
  · exact hw
  · exact syn_zero

theorem exact_ite {c : Prop} [Decidable c] {w : W7} (hw : Exact w 0) :
    Exact (if c then w else 0) 0 := by
  split_ifs
  · exact hw
  · exact exact_zero

/-- The checks are admissible characters with decoded character `0`. -/
theorem adm_chkG (l₀ : L) {w : W7} (hw : syn w = 0) (hp : par w = false) :
    Adm P (chkG l₀ w) ∧ aOf P (chkG l₀ w) = fun _ => false := by
  refine ⟨⟨fun l => ⟨by rw [hRec_gs_chkG]; exact syn_ite hw, fun j => ?_⟩, fun k => ⟨?_, ?_, ?_⟩⟩,
    funext fun l => ?_⟩
  · exact (show pRec (gs P l) (chkG l₀ w) j = 0 from rfl) ▸ syn_zero
  · exact (show hRec (es P k false) (chkG l₀ w) = 0 from rfl) ▸ exact_zero
  · exact (show hRec (es P k true) (chkG l₀ w) = 0 from rfl) ▸ exact_zero
  · exact fun h j => (show pRec (es P k h) (chkG l₀ w) j = 0 from rfl) ▸ syn_zero
  · rw [aOf, hRec_gs_chkG]
    split_ifs
    · exact hp
    · rfl

theorem adm_chkGP (l₀ : L) (j₀ : Fin 2) {w : W7} (hw : syn w = 0) :
    Adm P (chkGP l₀ j₀ w) ∧ aOf P (chkGP l₀ j₀ w) = fun _ => false := by
  refine ⟨⟨fun l => ⟨?_, fun j => by rw [pRec_gs_chkGP]; exact syn_ite hw⟩,
    fun k => ⟨?_, ?_, ?_⟩⟩, funext fun l => rfl⟩
  · exact (show hRec (gs P l) (chkGP l₀ j₀ w) = 0 from rfl) ▸ syn_zero
  · exact (show hRec (es P k false) (chkGP l₀ j₀ w) = 0 from rfl) ▸ exact_zero
  · exact (show hRec (es P k true) (chkGP l₀ j₀ w) = 0 from rfl) ▸ exact_zero
  · exact fun h j => (show pRec (es P k h) (chkGP l₀ j₀ w) j = 0 from rfl) ▸ syn_zero

theorem adm_chkE (k₀ : Lnk P) (h₀ : Bool) {w : W7} (hw : Exact w 0) :
    Adm P (chkE k₀ h₀ w) ∧ aOf P (chkE k₀ h₀ w) = fun _ => false := by
  refine ⟨⟨fun l => ⟨?_, fun j => ?_⟩, fun k => ⟨?_, ?_, ?_⟩⟩, funext fun l => rfl⟩
  · exact (show hRec (gs P l) (chkE k₀ h₀ w) = 0 from rfl) ▸ syn_zero
  · exact (show pRec (gs P l) (chkE k₀ h₀ w) j = 0 from rfl) ▸ syn_zero
  · rw [hRec_es_chkE]; exact exact_ite hw
  · rw [hRec_es_chkE]; exact exact_ite hw
  · exact fun h j => (show pRec (es P k h) (chkE k₀ h₀ w) j = 0 from rfl) ▸ syn_zero

theorem adm_chkEP (k₀ : Lnk P) (h₀ : Bool) (j₀ : Fin 2) {w : W7} (hw : syn w = 0) :
    Adm P (chkEP k₀ h₀ j₀ w) ∧ aOf P (chkEP k₀ h₀ j₀ w) = fun _ => false := by
  refine ⟨⟨fun l => ⟨?_, fun j => ?_⟩, fun k => ⟨?_, ?_, fun h j => ?_⟩⟩, funext fun l => rfl⟩
  · exact (show hRec (gs P l) (chkEP k₀ h₀ j₀ w) = 0 from rfl) ▸ syn_zero
  · exact (show pRec (gs P l) (chkEP k₀ h₀ j₀ w) j = 0 from rfl) ▸ syn_zero
  · exact (show hRec (es P k false) (chkEP k₀ h₀ j₀ w) = 0 from rfl) ▸ exact_zero
  · exact (show hRec (es P k true) (chkEP k₀ h₀ j₀ w) = 0 from rfl) ▸ exact_zero
  · rw [pRec_es_chkEP]; exact syn_ite hw

end Support2

section Valid

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

variable (P) in
/-- **The valid records of `FT(C)`**: on every transversal measurement the syndrome vanishes, and
the comparisons of every verified ancilla agree. -/
def GoodRec (r : Site P → Bool) : Prop :=
  (∀ l, syn (hRec (gs P l) r) = 0 ∧ ∀ j, Exact (pRec (gs P l) r j) 0) ∧
    ∀ k h, syn (hRec (es P k h) r) = 0 ∧ ∀ j, Exact (pRec (es P k h) r j) 0

/-- The row `k` of the check matrix. -/
def rowW (k : Fin 3) : W7 := fun i => col i k

theorem syn_rowW (k : Fin 3) : syn (rowW k) = 0 := by revert k; decide

theorem par_rowW (k : Fin 3) : par (rowW k) = false := by revert k; decide

theorem syn_ones : syn (fun _ => true) = 0 := by decide

theorem syn_iff_rows (v : W7) : syn v = 0 ↔ ∀ k, rowW k ⬝ᵥ v = false := by
  revert v; decide +kernel

theorem par_eq_ones (v : W7) : par v = (fun _ => true) ⬝ᵥ v := by
  revert v; decide +kernel

theorem chiR_eq_one_iff {L : Type} [Fintype L] (c r : L → Bool) :
    chiR c r = 1 ↔ c ⬝ᵥ r = false := by
  have e := chiR_eq_sg c r
  constructor
  · intro h
    rw [h] at e
    cases hb : c ⬝ᵥ r
    · rfl
    · rw [hb] at e; norm_num at e
  · intro h
    rw [h] at e
    exact_mod_cast (by simpa using e : ((chiR c r : ℝ) : ℂ) = 1)

theorem chiR_pm {L : Type} [Fintype L] (c r : L → Bool) : chiR c r = 1 ∨ chiR c r = -1 := by
  have e := chiR_eq_sg c r
  cases hb : c ⬝ᵥ r
  · exact Or.inl ((chiR_eq_one_iff c r).mpr hb)
  · rw [hb] at e
    right
    exact_mod_cast (by simpa using e : ((chiR c r : ℝ) : ℂ) = -1)

end Valid

/-! ### Records with a decoder, from the Fourier transform

`p` is a law of the records of a simulation, `p'` a law of the records of the simulated circuit. -/

section FourierRecords

variable {S L : Type} [Fintype S] [Fintype L] {p : (S → Bool) → ℝ} {p' : (L → Bool) → ℝ}

/-- **A character whose Fourier coefficient is the total mass is a deterministic parity**: it
vanishes on every record of positive probability. -/
theorem dot_eq_false_of_fhat [DecidableEq S] [DecidableEq L] (h0 : ∀ r, 0 ≤ p r)
    (h1 : ∑ r, p r = 1) (h1' : ∑ m, p' m = 1) {c : S → Bool}
    (hc : fhat p c = fhat p' fun _ => false) {r : S → Bool} (hr : p r ≠ 0) :
    c ⬝ᵥ r = false := by
  have h2 : fhat p' (fun _ => false) = 1 := by
    rw [← h1']
    simp [fhat, chiR]
  have hsum : ∑ r', p r' * (1 - chiR c r') = 0 := by
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
    rw [h1, ← fhat, hc, h2, sub_self]
  have hnn : ∀ r', 0 ≤ p r' * (1 - chiR c r') := by
    intro r'
    refine mul_nonneg (h0 r') ?_
    rcases chiR_pm c r' with h | h <;> rw [h] <;> norm_num
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun r' _ => hnn r').mp hsum r (Finset.mem_univ r)
  have hchi : chiR c r = 1 := by linarith [(mul_eq_zero.mp hz).resolve_left hr]
  exact (chiR_eq_one_iff c r).mp hchi

variable [DecidableEq S] [DecidableEq L] {T : (S → Bool) → L → Bool}

/-- **The law of the decoded records**, by Fourier inversion: if `lift a` is the character `a` of
the decoded record and `p` has at `lift a` the Fourier coefficient of `p'` at `a`, the decoded
record of `p` has the law `p'`. -/
theorem push_eq_of_fhat {lift : (L → Bool) → S → Bool}
    (hT : ∀ a r, chiR a (T r) = chiR (lift a) r) (h : ∀ a, fhat p (lift a) = fhat p' a) :
    (fun m => ∑ r, if T r = m then p r else 0) = p' := by
  refine eq_of_fhat_eq fun a => ?_
  rw [← h]
  simp only [fhat, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp [ite_mul, hT]

/-- **The law of a readout through the decoder**: if the decoded record of `p` has the law `p'`,
and on the support of `p` the readout `f` of the shifted record is the readout `g` of the shifted
decoded record, the two readouts have the same law. -/
theorem sum_readout_eq {Out : Type} [DecidableEq Out]
    (hpush : (fun m => ∑ r, if T r = m then p r else 0) = p') {φ : S → Bool} {ψ : L → Bool}
    {f : (S → Bool) → Out} {g : (L → Bool) → Out}
    (h : ∀ r, p r ≠ 0 → f (r + φ) = g (T r + ψ)) (x : Out) :
    (∑ m, if g m = x then p' (m + ψ) else 0) = ∑ r, if f r = x then p (r + φ) else 0 := by
  rw [← Equiv.sum_comp (Equiv.addRight ψ), ← Equiv.sum_comp (Equiv.addRight φ)]
  simp only [Equiv.coe_addRight, add_assoc, bvec_add_self, add_zero, ← hpush]
  trans ∑ m, ∑ r, if T r = m then (if g (T r + ψ) = x then p r else 0) else 0
  · refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs with hm
    · refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> simp_all
    · refine (Finset.sum_eq_zero fun r _ => ?_).symm
      split_ifs <;> simp_all
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    by_cases h0 : p r = 0
    · simp [h0]
    · rw [h r h0]

end FourierRecords

section Confine

variable {Q L : Type} [DecidableEq L] {P : List (L × Op Q)}

theorem gaugeF_false {Q : Type} (β : Bool) (op : Op Q) : gaugeF β op false = 0 := by
  unfold gaugeF
  split_ifs <;> rfl

/-- **Trivial faults at the good locations can be removed**: a function `f` of the faults that does
not see the trivial faults (`gaugeF`) is the same on faults `G` that are trivial off `B` and on
their restriction to `B`. -/
theorem confine_eq_of_gauge {α : Type*} (hP : (P.map Prod.fst).Nodup)
    (hc : ∀ l, l ∈ P.map Prod.fst) {β : L → Bool} {f : (L → Fault) → α}
    (hf : ∀ (F : L → Fault) (x : L → Bool) (op : L → Op Q), (∀ y ∈ P, op y.1 = y.2) →
      f (fun l => F l + gaugeF (β l) (op l) (x l)) = f F) (B : Finset L) (G : L → Fault)
    (hG : ∀ x ∈ P, x.1 ∉ B → ∃ b, G x.1 = gaugeF (β x.1) x.2 b) :
    f (fun l => if l ∈ B then G l else 0) = f G := by
  have hx : ∀ l, ∃ op, (l, op) ∈ P := fun l => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hc l)
    exact ⟨x.2, hx⟩
  choose op hop using hx
  have hb : ∀ l, l ∉ B → ∃ b, G l = gaugeF (β l) (op l) b := fun l hl => hG (l, op l) (hop l) hl
  choose! b hb using hb
  rw [← hf (fun l => if l ∈ B then G l else 0) (fun l => if l ∈ B then false else b l) op
    fun y hy => congrArg Prod.snd (List.inj_on_of_nodup_map hP (hop y.1) hy rfl)]
  refine congrArg f (funext fun l => ?_)
  by_cases hl : l ∈ B
  · simp [hl, gaugeF_false]
  · simp [hl, ← hb l hl]

end Confine

section Support3

variable {Q L : Type} [Fintype Q] [Fintype L] [DecidableEq Q] [DecidableEq L]
  {P : List (L × Op Q)}

/-- **The records of `FT(C)` are valid** if, at the admissible characters, their law has the
Fourier coefficients of a law of the records of `C` at the decoded characters. -/
theorem goodRec_of_fhat {p : (Site P → Bool) → ℝ} {p' : (L → Bool) → ℝ} (h0 : ∀ r, 0 ≤ p r)
    (h1 : ∑ r, p r = 1) (h1' : ∑ m, p' m = 1) (hf : ∀ c, Adm P c → fhat p c = fhat p' (aOf P c))
    {r : Site P → Bool} (hr : p r ≠ 0) : GoodRec P r := by
  have d : ∀ c, Adm P c ∧ aOf P c = (fun _ => false) → c ⬝ᵥ r = false := fun c hc =>
    dot_eq_false_of_fhat h0 h1 h1' ((hf c hc.1).trans (congrArg _ hc.2)) hr
  refine ⟨fun l => ⟨?_, fun j => ⟨?_, ?_⟩⟩, fun k h => ⟨?_, fun j => ⟨?_, ?_⟩⟩⟩
  · exact (syn_iff_rows _).mpr fun k =>
      (chkG_dot _ _ _).symm.trans (d _ (adm_chkG l (syn_rowW k) (par_rowW k)))
  · exact (syn_iff_rows _).mpr fun k =>
      (chkGP_dot _ _ _ _).symm.trans (d _ (adm_chkGP l j (syn_rowW k)))
  · exact (par_eq_ones _).trans ((chkGP_dot _ _ _ _).symm.trans (d _ (adm_chkGP l j syn_ones)))
  · exact (syn_iff_rows _).mpr fun k' =>
      (chkE_dot _ _ _ _).symm.trans (d _ (adm_chkE k h ⟨syn_rowW k', par_rowW k'⟩))
  · exact (syn_iff_rows _).mpr fun k' =>
      (chkEP_dot _ _ _ _ _).symm.trans (d _ (adm_chkEP k h j (syn_rowW k')))
  · exact (par_eq_ones _).trans
      ((chkEP_dot _ _ _ _ _).symm.trans (d _ (adm_chkEP k h j syn_ones)))

/-- **The ideal records of `FT(C)` are valid.** -/
theorem good_of_support {Out : Type} (C : Circuit Out) (hC : PrepFirstS ∅ C.prog)
    (r : (ft C).L → Bool) (hr : (ft C).recDist 0 r ≠ 0) : GoodRec C.prog r :=
  goodRec_of_fhat ((ft C).recDist_nonneg 0) ((ft C).sum_recDist 0) (C.sum_recDist 0)
    (fhat_ft C hC) hr

end Support3

/-! ### The decoder on valid records -/

section Additive

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem validGad_of_good {ρ : Site P → Bool} (hρ : GoodRec P ρ) (b : Bool) (l : L) (op : Op Q) :
    ValidGad P b l ρ op := by
  obtain ⟨h1, -⟩ := hρ
  cases op with
  | prep q => exact fun _ => ⟨(h1 l).2 0, (h1 l).2 1⟩
  | meas q => exact fun _ => ⟨(h1 l).1, (h1 l).2 0, (h1 l).2 1⟩
  | _ => trivial

theorem validEC_of_good {ρ : Site P → Bool} (hρ : GoodRec P ρ) (o : Bool) (k : Lnk P) :
    ValidEC o k ρ := by
  obtain ⟨-, h2⟩ := hρ
  refine ⟨?_, ?_⟩ <;> unfold ValidHalf <;> split_ifs
  · exact ⟨(h2 k false).2 0, (h2 k false).2 1⟩
  · exact (h2 k false).1
  · exact ⟨(h2 k true).2 0, (h2 k true).2 1⟩
  · exact (h2 k true).1

theorem trStep_rel (β : L → Bool) (o : Bool) {φ ρ : Site P → Bool} (hρ : GoodRec P ρ)
    (x : L × Op Q) {A B C : TrSt Q L} (h : TrRel A B C) :
    TrRel (trStep P β o (φ + ρ) A x) (trStep P β o φ B x) (trStep P β o ρ C x) :=
  trEcs_rel x.1 φ ρ x.2.supp (fun _ _ _ => validEC_of_good hρ o _)
    (trGad_rel _ _ _ φ ρ (validGad_of_good hρ _ _ _) h)

omit [DecidableEq L] in
theorem update_zero_w7 (q : Q) : Function.update (0 : Q → W7) q 0 = 0 := by
  funext x
  by_cases h : x = q
  · subst h; simp
  · simp [h]

theorem trStepH_rel (had β : L → Bool) {φ ρ : Site P → Bool} (hρ : GoodRec P ρ) (x : L × Op Q)
    {A B C : TrSt Q L × TrSt Q L} (h1 : TrRel A.1 B.1 C.1) (h2 : TrRel A.2 B.2 C.2) :
    TrRel (trStepH P had β false (φ + ρ) (φ + ρ) A x).1 (trStepH P had β false φ φ B x).1
        (trStepH P had β false ρ ρ C x).1 ∧
      TrRel (trStepH P had β false (φ + ρ) (φ + ρ) A x).2 (trStepH P had β false φ φ B x).2
        (trStepH P had β false ρ ρ C x).2 := by
  obtain ⟨l, op⟩ := x
  have hsw : ∀ (q : Q), TrRel ⟨Function.update A.1.est q (A.2.est q), A.1.reg⟩
      ⟨Function.update B.1.est q (B.2.est q), B.1.reg⟩
      ⟨Function.update C.1.est q (C.2.est q), C.1.reg⟩ ∧
      TrRel ⟨Function.update A.2.est q (A.1.est q), A.2.reg⟩
      ⟨Function.update B.2.est q (B.1.est q), B.2.reg⟩
      ⟨Function.update C.2.est q (C.1.est q), C.2.reg⟩ := by
    intro q
    obtain ⟨a1, a2, a3⟩ := h1
    obtain ⟨b1, b2, b3⟩ := h2
    refine ⟨⟨by simp only [a1, b1], by simp only [a2, b2, Pi.zero_apply, update_zero_w7], a3⟩,
      ⟨by simp only [a1, b1], by simp only [a2, b2, Pi.zero_apply, update_zero_w7], b3⟩⟩
  cases op with
  | wait q =>
    simp only [trStepH]
    split_ifs
    · exact ⟨trEcs_rel l φ ρ [q] (fun _ _ _ => validEC_of_good hρ _ _) (hsw q).1,
        trEcs_rel l φ ρ [q] (fun _ _ _ => validEC_of_good hρ _ _) (hsw q).2⟩
    · exact ⟨trStep_rel β false hρ _ h1, trStep_rel (fun l => !β l) true hρ _ h2⟩
  | _ => exact ⟨trStep_rel β false hρ _ h1, trStep_rel (fun l => !β l) true hρ _ h2⟩

theorem trackH_rel (had β : L → Bool) {φ ρ : Site P → Bool} (hρ : GoodRec P ρ) :
    ∀ (xs : List (L × Op Q)) {A B C : TrSt Q L × TrSt Q L}, TrRel A.1 B.1 C.1 →
      TrRel A.2 B.2 C.2 →
      TrRel (trackH P had β false (φ + ρ) (φ + ρ) xs A).1 (trackH P had β false φ φ xs B).1
        (trackH P had β false ρ ρ xs C).1 ∧
      TrRel (trackH P had β false (φ + ρ) (φ + ρ) xs A).2 (trackH P had β false φ φ xs B).2
        (trackH P had β false ρ ρ xs C).2
  | [], _, _, _, h1, h2 => ⟨h1, h2⟩
  | x :: xs, _, _, _, h1, h2 => by
    obtain ⟨k1, k2⟩ := trStepH_rel had β hρ x h1 h2
    exact trackH_rel had β hρ xs k1 k2

/-- **The decoder is additive along valid records**: on `φ + ρ`, with `ρ` valid, it decodes the
sum of the decoded records. -/
theorem decRec_add (had β : L → Bool) (φ ρ : Site P → Bool) (hρ : GoodRec P ρ) :
    decRec P had β false (φ + ρ) = decRec P had β false φ + decRec P had β false ρ := by
  have h0 : TrRel (⟨0, 0⟩ : TrSt Q L) ⟨0, 0⟩ ⟨0, 0⟩ := ⟨rfl, rfl, by funext l; rfl⟩
  obtain ⟨k1, k2⟩ := trackH_rel (φ := φ) had β hρ P (A := (⟨0, 0⟩, ⟨0, 0⟩)) (B := (⟨0, 0⟩, ⟨0, 0⟩))
    (C := (⟨0, 0⟩, ⟨0, 0⟩)) h0 h0
  funext l
  simp only [decRec, Pi.add_apply, k1.2.2, k2.2.2]
  split_ifs <;> rfl

end Additive

section Formula

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The location `l` of the program is a measurement. -/
def isMeasAt (P : List (L × Op Q)) (l : L) : Bool :=
  P.any fun x => decide (x.1 = l) && isMeas x.2

omit [DecidableEq Q] in
theorem isMeasAt_of_mem (hP : (P.map Prod.fst).Nodup) {l : L} {op : Op Q} (hx : (l, op) ∈ P) :
    isMeasAt P l = isMeas op := by
  unfold isMeasAt
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, hyl, hm⟩
    have : y = (l, op) := List.inj_on_of_nodup_map hP hy hx hyl
    rw [this] at hm
    exact hm
  · intro hm
    exact ⟨(l, op), hx, rfl, hm⟩

theorem trEcs_reg (o : Bool) (l : L) (r : Site P → Bool) (tr : TrSt Q L) (qs : List Q) :
    (trEcs P o l r tr qs).reg = tr.reg := by
  unfold trEcs
  induction qs generalizing tr with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    split_ifs
    · simp only [trEC, trHalf]; split_ifs <;> rfl
    · rfl

/-- The record decoded at `l` by a pair of trackers: from the X picture for a `Z` measurement,
from the Z picture for an `X` measurement. -/
def comb (β : L → Bool) (t : TrSt Q L × TrSt Q L) (l : L) : Bool :=
  if β l then t.2.reg l else t.1.reg l

theorem trStepH_good (had β : L → Bool) {ρ : Site P → Bool} (hρ : GoodRec P ρ) (x : L × Op Q)
    (t : TrSt Q L × TrSt Q L) (h1 : t.1.est = 0) (h2 : t.2.est = 0) :
    (trStepH P had β false ρ ρ t x).1.est = 0 ∧ (trStepH P had β false ρ ρ t x).2.est = 0 ∧
      ∀ l', comb β (trStepH P had β false ρ ρ t x) l' =
        if l' = x.1 ∧ isMeas x.2 = true then par (hRec (gs P x.1) ρ) else comb β t l' := by
  have hrel : TrRel t.1 ⟨t.1.est, 0⟩ t.1 := ⟨rfl, h1, by funext l; simp⟩
  have hrel2 : TrRel t.2 ⟨t.2.est, 0⟩ t.2 := ⟨rfl, h2, by funext l; simp⟩
  obtain ⟨k1, k2⟩ := trStepH_rel (φ := 0) had β hρ x (A := t) (B := (⟨t.1.est, 0⟩,
    ⟨t.2.est, 0⟩)) (C := t) hrel hrel2
  refine ⟨k1.2.1, k2.2.1, fun l' => ?_⟩
  obtain ⟨l, op⟩ := x
  have hgad : ∀ (b : Bool) (tr : TrSt Q L), tr.est = 0 → (trGad P b l ρ tr op).reg l' =
      if l' = l ∧ isMeas op = true ∧ b = false then par (hRec (gs P l) ρ) else tr.reg l' := by
    intro b tr he
    cases op with
    | meas q =>
      cases b
      · by_cases hl : l' = l
        · subst hl
          have hv := validGad_of_good hρ false l' (.meas q) rfl
          simp only [trGad, Bool.false_eq_true, ↓reduceIte, Function.update_self, isMeas,
            and_self, he, Pi.zero_apply, add_zero, p0est_of_exact' hv.2.1]
          exact dec_of_syn hv.1
        · simp [trGad, hl]
      · simp [trGad]
    | _ => cases b <;> simp [trGad, isMeas]
  have hstep : ∀ (γ : L → Bool) (o : Bool) (tr : TrSt Q L), tr.est = 0 →
      (trStep P γ o ρ tr (l, op)).reg l' =
        if l' = l ∧ isMeas op = true ∧ γ l = false then par (hRec (gs P l) ρ) else tr.reg l' :=
    fun γ o tr he => by simp only [trStep]; rw [trEcs_reg]; exact hgad _ _ he
  have hgen : comb β (trStep P β false ρ t.1 (l, op), trStep P (fun l => !β l) true ρ t.2 (l, op))
      l' = if l' = l ∧ isMeas op = true then par (hRec (gs P l) ρ) else comb β t l' := by
    simp only [comb, hstep _ _ _ h1, hstep _ _ _ h2]
    by_cases hl : l' = l
    · subst hl
      cases β l' <;> cases isMeas op <;> simp
    · simp [hl]
  cases op with
  | wait q =>
    have e : (if l' = l ∧ isMeas (Op.wait q) = true then par (hRec (gs P l) ρ) else comb β t l') =
        comb β t l' := by simp [isMeas]
    rw [e]
    by_cases hh : had l
    · simp only [trStepH, hh, ↓reduceIte, comb, trEcs_reg]
    · simp only [trStepH, hh, Bool.false_eq_true, ↓reduceIte]
      rw [e] at hgen
      exact hgen
  | _ => exact hgen

theorem trackH_good (hP : (P.map Prod.fst).Nodup) (had β : L → Bool) {ρ : Site P → Bool}
    (hρ : GoodRec P ρ) : ∀ (xs : List (L × Op Q)), (xs.map Prod.fst).Nodup →
      (∀ x ∈ xs, x ∈ P) → ∀ (t : TrSt Q L × TrSt Q L), t.1.est = 0 → t.2.est = 0 →
      ∀ l, comb β (trackH P had β false ρ ρ xs t) l =
        if l ∈ xs.map Prod.fst ∧ isMeasAt P l = true then par (hRec (gs P l) ρ) else comb β t l
  | [], _, _, t, _, _, l => by simp [trackH]
  | x :: xs, hnd, hsub, t, h1, h2, l => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨e1, e2, e3⟩ := trStepH_good had β hρ x t h1 h2
    have ih := trackH_good hP had β hρ xs hnd.2 (fun y hy => hsub y (List.mem_cons_of_mem _ hy))
      _ e1 e2 l
    have hx : x ∈ P := hsub x List.mem_cons_self
    change comb β (trackH P had β false ρ ρ xs (trStepH P had β false ρ ρ t x)) l = _
    rw [ih, e3]
    by_cases hl : l = x.1
    · subst hl
      simp only [hnd.1, List.map_cons, List.mem_cons, true_or, true_and, isMeasAt_of_mem hP hx]
      cases isMeas x.2 <;> simp
    · simp only [hl, false_and, ↓reduceIte, List.map_cons, List.mem_cons, false_or]

end Formula

/-! ### The simulation -/

section Mask

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

omit [DecidableEq L] in
theorem hstep_mask (β h c c' : Bool) (op : Op Q) (f : Fault) (w : HV Q)
    (hm : isMeas op = false) : hstep β h c op f w = hstep β h c' op f w := by
  cases op <;> simp_all [hstep, fsgn, measFlip, hbase, isMeas]

omit [DecidableEq L] in
theorem hback_mask (β had : L → Bool) {a a' : L → Bool} (F : L → Fault) {P : List (L × Op Q)}
    (h : ∀ x ∈ P, isMeas x.2 = true → a x.1 = a' x.1) (W : HW Q) :
    hback β had a F P W = hback β had a' F P W := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [hback_cons, hback_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rcases hback β had a' F P W with _ | w
    · rfl
    · cases hm : isMeas x.2
      · exact hstep_mask _ _ _ _ _ _ _ hm
      · rw [h x List.mem_cons_self hm]

end Mask

/-- **The record distribution of a circuit sees the characters on its measurements only.** -/
theorem fhat_mask {Out : Type} (C : Circuit Out) (F : C.L → Fault) {a a' : C.L → Bool}
    (h : ∀ x ∈ C.prog, isMeas x.2 = true → a x.1 = a' x.1) :
    fhat (C.recDist F) a = fhat (C.recDist F) a' := by
  apply Complex.ofReal_injective
  rw [C.fourier_recDist, C.fourier_recDist, Circuit.heis, Circuit.heis, hback_mask _ _ _ h]

section Push

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The decoded record of a valid record of `FT(C)`: the parity of the transversal measurement of
every measurement gadget. -/
def tm (P : List (L × Op Q)) (r : Site P → Bool) : L → Bool :=
  fun l => isMeasAt P l && par (hRec (gs P l) r)

variable (P) in
/-- The character of `FT(C)` lifting the character `a` of the records of `C`: `a l` on every
qubit of the transversal measurement of the gadget of every measurement `l`. -/
def cOf (a : L → Bool) : Site P → Bool
  | Sum.inr ⟨l, Sum.inr (true, _)⟩ => a l && isMeasAt P l
  | _ => false

theorem hRec_cOf (a : L → Bool) (l : L) :
    hRec (gs P l) (cOf P a) = fun _ => a l && isMeasAt P l := rfl

theorem syn_const (b : Bool) : syn (fun _ => b) = 0 := by cases b <;> decide

theorem adm_cOf (a : L → Bool) :
    Adm P (cOf P a) ∧ aOf P (cOf P a) = fun l => a l && isMeasAt P l := by
  refine ⟨⟨fun l => ⟨by rw [hRec_cOf]; exact syn_const _, fun j => ?_⟩, fun k => ⟨?_, ?_, ?_⟩⟩,
    funext fun l => by rw [aOf, hRec_cOf, par_const]⟩
  · exact (show pRec (gs P l) (cOf P a) j = 0 from rfl) ▸ syn_zero
  · exact (show hRec (es P k false) (cOf P a) = 0 from rfl) ▸ exact_zero
  · exact (show hRec (es P k true) (cOf P a) = 0 from rfl) ▸ exact_zero
  · exact fun h j => (show pRec (es P k h) (cOf P a) j = 0 from rfl) ▸ syn_zero

variable [Fintype Q] [Fintype L]

theorem par_sum (v : W7) : par v = ∑ i, v i := by
  rw [par_eq_ones]
  simp [dotProduct]

theorem cOf_dot (a : L → Bool) (r : Site P → Bool) : cOf P a ⬝ᵥ r = a ⬝ᵥ tm P r := by
  rw [dot_group (fun x : L × Fin 7 => gs P x.1 (Sum.inr (true, x.2)))
    (fun x y h => by
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      simp only [gs, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.injEq] at h
      obtain ⟨rfl, h⟩ := h
      simpa using h) _ r (fun x => a x.1 && isMeasAt P x.1) (fun x => rfl) fun s hs => ?_]
  · simp only [dotProduct, tm, Fintype.sum_prod_type, par_sum, hRec, Finset.mul_sum,
      bool_and_eq_mul]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  · rcases s with ⟨k, h, g⟩ | ⟨l, g⟩
    · rfl
    · rcases g with p | ⟨_ | _, i⟩
      · rfl
      · rfl
      · exact absurd rfl (hs (l, i))

end Push

section Main

variable {Out : Type}

theorem decRec_good {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
    (hP : (P.map Prod.fst).Nodup) (had β : L → Bool) {ρ : Site P → Bool} (hρ : GoodRec P ρ) :
    decRec P had β false ρ = tm P ρ := by
  funext l
  have h := trackH_good hP had β hρ P hP (fun _ h => h) (⟨0, 0⟩, ⟨0, 0⟩) rfl rfl l
  change comb β _ l = _
  rw [h, tm]
  by_cases hm : isMeasAt P l = true
  · have hl : l ∈ P.map Prod.fst := by
      unfold isMeasAt at hm
      simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hm
      obtain ⟨x, hx, hxl, -⟩ := hm
      exact List.mem_map.mpr ⟨x, hx, hxl⟩
    simp [hl, hm]
  · simp only [Bool.not_eq_true] at hm
    simp only [hm, Bool.false_eq_true, and_false, ↓reduceIte, Bool.false_and, comb]
    split_ifs <;> rfl

/-- **The frame of `FT(C)` decodes to a frame of `C`** (Lemma 14.5 for the Pauli frames): the
decoded record of the Pauli frame of `FT(C)` with the faults `F` confined to `Φ` is the record of
the Pauli frame of `C` with faults `G` that are trivial (`gaugeF`) at the good locations. -/
theorem frame_sim (C : Circuit Out) {Φ : Finset (ft C).L} {F : (ft C).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ x ∈ C.prog, x.1 ∉ badX C.nodup Φ →
      ∃ b, G x.1 = gaugeF (C.basis x.1) x.2 b) ∧
      C.frec G = decRec C.prog C.had C.basis false ((ft C).frec F) := by
  have hfr : (ft C).frec F = crec (ftBasis C.prog C.basis false) (frun (ftBasis C.prog C.basis
      false) (ftHad C.prog C.had) F (C.prog.flatMap (blockProg C.prog)) 0) := rfl
  rw [hfr]
  generalize hS : frun (ftBasis C.prog C.basis false) (ftHad C.prog C.had) F
    (C.prog.flatMap (blockProg C.prog)) 0 = S
  obtain ⟨G, hG, h1, h2⟩ := exists_run_xz (hP := C.nodup) (β := C.basis) (had := C.had)
    (Φ := Φ) (F := F) hF S.1.r S.2.r C.prog [] rfl 0 0 0 ⟨0, 0⟩ ⟨0, 0⟩
    (inv_init C.nodup C.basis Φ _) (inv_init C.nodup _ Φ _) (by rw [← hS]) (by rw [← hS])
  refine ⟨G, hG, ?_⟩
  have hc := trackH_congr (P := C.prog) C.had C.basis (rX := S.1.r) (rZ := S.2.r)
    (r := crec (ftBasis C.prog C.basis false) S) (fun s hs => by simp [crec, hs])
    (fun s hs => by simp [crec, hs]) C.prog (⟨0, 0⟩, ⟨0, 0⟩)
  funext l
  have e : decRec C.prog C.had C.basis false (crec (ftBasis C.prog C.basis false) S) l =
      if C.basis l then (trackH C.prog C.had C.basis false S.1.r S.2.r C.prog
        (⟨0, 0⟩, ⟨0, 0⟩)).2.reg l
      else (trackH C.prog C.had C.basis false S.1.r S.2.r C.prog (⟨0, 0⟩, ⟨0, 0⟩)).1.reg l := by
    rw [decRec, hc]
  rw [e, Circuit.frec, crec]
  split_ifs with hb
  · exact h2 l hb
  · exact h1 l (by simpa using hb)

/-- A character and its restriction to the measurements agree on the measurements. -/
theorem and_isMeasAt {Q L : Type} [DecidableEq L] {P : List (L × Op Q)}
    (hP : (P.map Prod.fst).Nodup) (a : L → Bool) (x : L × Op Q) (hx : x ∈ P)
    (hm : isMeas x.2 = true) : (a x.1 && isMeasAt P x.1) = a x.1 := by
  classical rw [isMeasAt_of_mem hP (op := x.2) hx, hm, Bool.and_true]

theorem chiR_tm {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]
    {P : List (L × Op Q)} (a : L → Bool) (ρ : Site P → Bool) :
    chiR a (tm P ρ) = chiR (cOf P a) ρ := by
  apply Complex.ofReal_injective
  rw [chiR_eq_sg, chiR_eq_sg, cOf_dot]

/-- **The decoded ideal records of `FT(C)` have the ideal record distribution of `C`.** -/
theorem push_ft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) :
    (fun m => ∑ ρ, if tm C.prog ρ = m then (ft C).recDist 0 ρ else 0) = C.recDist 0 :=
  push_eq_of_fhat chiR_tm fun a =>
    (fhat_ft C hC _ (adm_cOf a).1).trans <| (congrArg _ (adm_cOf a).2).trans <|
      fhat_mask C 0 (and_isMeasAt C.nodup a)

/-- **Trivial faults at the good locations can be removed.** -/
theorem exists_confined (C : Circuit Out) (B : Finset C.L) (G : C.L → Fault)
    (hG : ∀ x ∈ C.prog, x.1 ∉ B → ∃ b, G x.1 = gaugeF (C.basis x.1) x.2 b) :
    ∃ G' : C.L → Fault, (∀ l, l ∉ B → G' l = 0) ∧ C.recDist G' = C.recDist G :=
  ⟨_, fun _ hl => ite_eq_right hl, confine_eq_of_gauge C.nodup C.complete C.recDist_gauge B G hG⟩

variable [DecidableEq Out]

/-- **The simulation theorem for circuits with Hadamard gates** (Lemma 14.5 and Theorem 14.6 for
the Born rule): with Pauli faults `F` confined to `Φ`, the Born-rule outcome distribution of
`FT(C)` is that of `C` with Pauli faults confined to the bad locations of `Φ`. -/
theorem bornLaw_ft (C : Circuit Out) (hC : PrepFirstS ∅ C.prog) {Φ : Finset (ft C).L}
    {F : (ft C).L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badX C.nodup Φ → G l = 0) ∧
      C.bornLaw G = (ft C).bornLaw F := by
  obtain ⟨G, hG, hfr⟩ := frame_sim C hF
  obtain ⟨G', hG', hd⟩ := exists_confined C _ G hG
  refine ⟨G', hG', funext fun x => ?_⟩
  rw [Circuit.bornLaw_eq, Circuit.bornLaw_eq, hd, (ft C).recDist_shift F, C.recDist_shift G]
  refine sum_readout_eq (push_ft C hC) (fun r h0 => ?_) x
  have hg := good_of_support C hC r h0
  refine (ft_readout C _).trans (congrArg C.readout ?_)
  refine (congrArg _ (add_comm r _)).trans ((decRec_add C.had C.basis _ r hg).trans ?_)
  rw [← hfr, decRec_good C.nodup _ _ hg, add_comm]

end Main

/-! ### Hadamard gates act on prepared qubits at every level -/

section PFH

variable {Q L : Type}

theorem PrepFirstH.mono {had : L → Bool} {S S' : Set Q} (h : S ⊆ S') {A : List (L × Op Q)}
    (hA : PrepFirstH had S A) : PrepFirstH had S' A := by
  induction A generalizing S S' with
  | nil => trivial
  | cons x A ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact ih (Set.insert_subset_insert h) hA
    | cnot a b _ => exact ⟨h hA.1, h hA.2.1, ih h hA.2.2⟩
    | meas q => exact ⟨h hA.1, ih h hA.2⟩
    | wait q => exact ⟨fun hh => h (hA.1 hh), ih h hA.2⟩

/-- `PrepFirstH` from `PrepFirst`, if every Hadamard gate acts on a qubit of `S`. -/
theorem PrepFirstH.of_prepFirst {had : L → Bool} {S : Set Q} {A : List (L × Op Q)}
    (hA : PrepFirst S A) (hw : ∀ x ∈ A, ∀ q, x.2 = .wait q → had x.1 = true → q ∈ S) :
    PrepFirstH had S A := by
  induction A generalizing S with
  | nil => trivial
  | cons x A ih =>
    obtain ⟨l, op⟩ := x
    have hw' : ∀ y ∈ A, ∀ q, y.2 = .wait q → had y.1 = true → q ∈ S := fun y hy =>
      hw y (List.mem_cons_of_mem _ hy)
    cases op with
    | prep q => exact ih hA fun y hy q' e hh => Set.mem_insert_of_mem _ (hw' y hy q' e hh)
    | cnot a b _ => exact ⟨hA.1, hA.2.1, ih hA.2.2 hw'⟩
    | meas q => exact ⟨hA.1, ih hA.2 hw'⟩
    | wait q => exact ⟨fun hh => hw _ List.mem_cons_self q rfl hh, ih hA hw'⟩

theorem PrepFirstH.append {had : L → Bool} {S : Set Q} {A B : List (L × Op Q)}
    (hA : PrepFirstH had S A) (hB : PrepFirstH had (S ∪ prepSet A) B) :
    PrepFirstH had S (A ++ B) := by
  induction A generalizing S with
  | nil => exact hB.mono (by simp [prepSet])
  | cons x A ih =>
    obtain ⟨l, op⟩ := x
    have key : ∀ (S' : Set Q), S ⊆ S' → (∀ q, op = .prep q → q ∈ S') →
        S ∪ prepSet ((l, op) :: A) ⊆ S' ∪ prepSet A := by
      intro S' hS hq r hr
      rcases hr with hr | hr
      · exact Or.inl (hS hr)
      · rcases mem_prepSet_cons hr with he | he
        · exact Or.inl (hq r he)
        · exact Or.inr he
    cases op with
    | prep q =>
      exact ih hA (hB.mono (key _ (Set.subset_insert _ _) fun r he => by
        cases he; exact Set.mem_insert _ _))
    | cnot a b h =>
      exact ⟨hA.1, hA.2.1, ih hA.2.2 (hB.mono (key S subset_rfl fun _ he => by cases he))⟩
    | meas q => exact ⟨hA.1, ih hA.2 (hB.mono (key S subset_rfl fun _ he => by cases he))⟩
    | wait q => exact ⟨hA.1, ih hA.2 (hB.mono (key S subset_rfl fun _ he => by cases he))⟩

theorem prepFirstS_cons {S : Set Q} {l : L} {op : Op Q} {R : List (L × Op Q)}
    (h : PrepFirstS S ((l, op) :: R)) : PrepFirstS S [(l, op)] ∧ ∃ S', PrepFirstS S' R ∧
      (S' ⊆ S ∨ ∃ q, op = .prep q ∧ S' = insert q S) := by
  cases op with
  | prep q => exact ⟨trivial, insert q S, h, Or.inr ⟨q, rfl, rfl⟩⟩
  | cnot a b _ => exact ⟨⟨h.1, h.2.1, trivial⟩, S, h.2.2, Or.inl subset_rfl⟩
  | meas q => exact ⟨⟨h.1, trivial⟩, S, h.2, Or.inl subset_rfl⟩
  | wait q => exact ⟨⟨h.1, trivial⟩, S, h.2, Or.inl subset_rfl⟩

variable [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

theorem dataS_mono {S S' : Set Q} (h : S ⊆ S') : dataS P S ⊆ dataS P S' :=
  fun _ ⟨q, hq, hy⟩ => ⟨q, h hq, hy⟩

/-- The Hadamard gates of the block of a location act on the data blocks of the qubits it acts
on. -/
theorem had_block (hP : (P.map Prod.fst).Nodup) (had : L → Bool) {S : Set Q} {l : L}
    {op : Op Q} (hx : (l, op) ∈ P) (hS : PrepFirstS S [(l, op)]) :
    ∀ y ∈ blockProg P (l, op), ∀ q, y.2 = .wait q → ftHad P had y.1 = true →
      q ∈ dataS P S := by
  intro y hy q hq hh
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    rcases g with p | ⟨_ | _, i⟩
    · simp [ftHad, gs, DagExRec.Site.gad] at hh
    · have hH : isHAt P had l = true := hh
      rw [isHAt_of_mem hP had hx] at hH
      cases op with
      | wait q' =>
        simp only [gadOp, Op.wait.injEq] at hq
        exact ⟨q', hS.1, by rw [← hq]⟩
      | _ => simp [opWait] at hH
    · simp [ftHad, gs, DagExRec.Site.gad] at hh
  · obtain ⟨k, a, -, -, he⟩ := mem_ecsOf (List.mem_map_of_mem (f := Prod.fst) hy)
    rw [he] at hh
    simp [ftHad, DagExRec.Site.ec] at hh

/-- **The Hadamard gates of `FT(C)` act on prepared qubits**, if every location of `C` acts on
prepared qubits. -/
theorem prepFirstH_flatMap (hP : (P.map Prod.fst).Nodup) (had : L → Bool) :
    ∀ (R : List (L × Op Q)) (S : Set Q), PrepFirstS S R → (∀ x ∈ R, x ∈ P) →
      PrepFirstH (ftHad P had) (dataS P S) (R.flatMap (blockProg P))
  | [], _, _, _ => trivial
  | (l, op) :: R, S, hR, hsub => by
    rw [List.flatMap_cons]
    obtain ⟨h1, S', hR', hS'⟩ := prepFirstS_cons hR
    have hblk : PrepFirst (dataS P S) (blockProg P (l, op)) := by
      simpa using prepFirst_flatMap_blockProg (P := P) [(l, op)] S h1
    refine PrepFirstH.append (PrepFirstH.of_prepFirst hblk
      (had_block hP had (hsub _ List.mem_cons_self) h1))
      ((prepFirstH_flatMap hP had R S' hR' fun y hy => hsub y (List.mem_cons_of_mem _ hy)).mono
        ?_)
    rcases hS' with hS' | ⟨q, rfl, rfl⟩
    · exact (dataS_mono hS').trans Set.subset_union_left
    · rintro y ⟨q', hq', hy⟩
      rcases hq' with rfl | hq'
      · exact Or.inr (prepSet_append_left (blkS_subset_prepSet_gad l q' hy))
      · exact Or.inl ⟨q', hq', hy⟩

end PFH

/-! ### The tower -/

section HTowerSec

variable {Out : Type}

/-- **`FT(D')` has its Hadamard gates on prepared qubits**, if `D` does. -/
theorem prepFirstH_ft_fixC (D : Circuit Out) (hD : PrepFirstH D.had ∅ D.prog) :
    PrepFirstH (ft D.fixC).had ∅ (ft D.fixC).prog :=
  (prepFirstH_flatMap D.fixC.nodup D.fixC.had D.fixC.prog ∅
    (CSSTower.prepFirstS_fixC D.toCircuit hD.prepFirst) fun _ h => h).mono
    fun _ hy => by obtain ⟨_, hq, _⟩ := hy; exact hq.elim

/-- **The tower for circuits with Hadamard gates**: `C_0 = C` and `C_{k+1} = FT(C_k')`, where
`C_k'` is `C_k` with its waits on unprepared qubits turned into preparations (`HTower.fixC`), the
Hadamard gates of `C_k` being transversal Hadamard gates in `FT(C_k')`. -/
noncomputable def towerH (C : Circuit Out) : ℕ → Circuit Out
  | 0 => C
  | k + 1 => ft ((towerH C k).fixC)

@[simp]
theorem towerH_zero (C : Circuit Out) : towerH C 0 = C := rfl

/-- **Every level of the tower acts on prepared qubits**, Hadamard gates included, if `C`
does. -/
theorem prepFirstH_towerH (C : Circuit Out) (hC : PrepFirstH C.had ∅ C.prog) :
    ∀ k, PrepFirstH (towerH C k).had ∅ (towerH C k).prog
  | 0 => hC
  | k + 1 => prepFirstH_ft_fixC _ (prepFirstH_towerH C hC k)

/-- **The overhead of the tower**: at most `450 ^ l` times the locations of `C`. -/
theorem card_towerH_le (C : Circuit Out) (l : ℕ) :
    Fintype.card (towerH C l).L ≤ 450 ^ l * Fintype.card C.L :=
  card_loc_le_pow_mul (Loc := fun k => (towerH C k).L)
    (fun k => card_ft_le ((towerH C k).fixC)) l

variable [Fintype Out] [DecidableEq Out]

/-- **Level reduction for circuits with Hadamard gates** (Theorem 14.6 in the Born-rule
semantics): `FT(D')` and `D` form a `LevelReduction`, with the bad locations and the malignant
sets of `CSSTower.levelReduction` for `D'`. No hypothesis on the faults. -/
noncomputable def levelReductionH (D : Circuit Out) (hD : PrepFirstH D.had ∅ D.prog) :
    LevelReduction (hnoisy (ft D.fixC)) (hnoisy D) where
  bad Φ := badX D.fixC.nodup Φ
  malignant := (CSSTower.levelReduction false D.fixC.toCircuit).malignant
  sim {Φ} F := by
    obtain ⟨G, hG, h⟩ := bornLaw_ft D.fixC
      (CSSTower.prepFirstS_fixC D.toCircuit hD.prepFirst) (Φ := Φ) F.property
    refine ⟨⟨G, hG⟩, ?_⟩
    change D.bornLaw G = (ft D.fixC).bornLaw F.val
    rw [← h]
    exact (D.bornLaw_fixC hD G).symm
  exists_disjoint_witness :=
    (CSSTower.levelReduction false D.fixC.toCircuit).exists_disjoint_witness

variable {I : Type} [Fintype I]

/-- **Theorem 14.7 for circuits with Hadamard gates and the Steane code, unconditionally.** Let
`C` be a circuit of preparations, `CNOT`s, Hadamard gates, waits and measurements (in the `Z` or
`X` basis) with `T` locations, whose locations other than waits act on prepared qubits, and
`0 ≤ p ≤ p_th = 1 / 327645`. Under every adversarial local stochastic noise of rate at most `p`
(Pauli faults) on the level `l` of the tower of `C`, the Born-rule outcome distribution of the
noisy level `l` is within `T * p_th * (p / p_th) ^ (2 ^ l)` of the Born-rule outcome
distribution of the ideal circuit `C` (both on `|0…0⟩`). No hypothesis on the levels. -/
theorem towerH_born_statDist_le (C : Circuit Out) (hC : PrepFirstH C.had ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (hnoisy (towerH C l)) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (hnoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  tvDist_le_thresholdRate_pow_of_exRecs (Loc := fun k => (towerH C k).L) (A := 810)
    (fun k => hnoisy (towerH C k))
    (fun k => levelReductionH (towerH C k) (prepFirstH_towerH C hC k)) one_ne_zero (by norm_num)
    (fun k j => (wir ((towerH C k).fixC).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le ((towerH C k).fixC).toCircuit j _) hp0 hp
    l ν hν

/-- **Theorem 10.4 for circuits with Hadamard gates and the Steane code, unconditionally**: every
rate below `p_th = 1 / 327645` is tolerated by the tower, in the Born-rule semantics. -/
theorem towerH_born_toleratesRate (C : Circuit Out) (hC : PrepFirstH C.had ∅ C.prog) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < towerThreshold) :
    ToleratesRate (Loc := fun k => (towerH C k).L) I (fun k => hnoisy (towerH C k)) p :=
  toleratesRate_of_lt_thresholdRate (Loc := fun k => (towerH C k).L) (A := 810) (I := I)
    (fun k => hnoisy (towerH C k))
    (fun k => levelReductionH (towerH C k) (prepFirstH_towerH C hC k)) one_ne_zero (by norm_num)
    (fun k j => (wir ((towerH C k).fixC).nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j
      fun _ => false)
    (fun _ _ => subset_rfl) (fun k j => card_exRec_le ((towerH C k).fixC).toCircuit j _) hp0 hp

end HTowerSec

/-! ### A circuit with a Hadamard gate -/

section Example

/-- **The Hadamard circuit**: prepare `|0⟩`, apply a Hadamard gate, and measure in the `X`
basis; the readout is the outcome. Without the Hadamard gate the outcome would be uniform. -/
abbrev hadPlus : Circuit Bool where
  Q := Fin 1
  L := Fin 3
  prog := [(0, .prep 0), (1, .wait 0), (2, .meas 0)]
  nodup := by decide
  complete := by decide
  basis l := l == 2
  readout r := r 2
  had l := l == 1

/-- The Hadamard circuit acts on prepared qubits. -/
theorem prepFirstH_hadPlus : PrepFirstH hadPlus.had ∅ hadPlus.prog :=
  ⟨fun _ => Set.mem_insert _ _, Set.mem_insert _ _, trivial⟩

theorem hadPlus_heis (a : hadPlus.L → Bool) : hadPlus.heis 0 a = some (false, 0, 0) := by
  simp only [Circuit.heis, hback, List.foldr, Option.bind, Pi.zero_apply, hstep_zero]
  generalize a 2 = c2
  generalize a 1 = c1
  generalize a 0 = c0
  revert c0 c1 c2
  decide +kernel

/-- **The ideal outcome of the Hadamard circuit is `0`** (`H|0⟩ = |+⟩`). -/
theorem hadPlus_ideal : (hnoisy hadPlus).ideal = fun b => if b then 0 else 1 := by
  have hrd : hadPlus.recDist 0 = fun r => if r = 0 then 1 else 0 := by
    refine eq_of_fhat_eq fun a => Complex.ofReal_injective ?_
    rw [hadPlus.fourier_recDist, hadPlus_heis, hadPlus.hmatO_apply_zero]
    simp [fhat, chiR_zero]
  rw [hnoisy_ideal]
  funext b
  rw [Circuit.bornLaw_eq, hrd, Finset.sum_eq_single 0 (fun r _ hr => by simp [hr]) (by simp)]
  cases b <;> simp

variable {I : Type} [Fintype I]

/-- **The Hadamard circuit under the tower**: for `p ≤ 1 / 327645`, the Born-rule outcome
distribution of the level `l` of the tower of the Hadamard circuit, under every adversarial local
stochastic Pauli noise of rate `p`, gives `0` up to `3 * (1 / 327645) * (327645 p) ^ (2 ^ l)` in
statistical distance. -/
theorem hadPlus_towerH_born (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 327645) (l : ℕ)
    (ν : AdvNoise (hnoisy (towerH hadPlus l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (fun b : Bool => if b then 0 else 1) ≤
      3 * (1 / 327645 * (327645 * p) ^ (2 ^ l)) := by
  have h := towerH_born_statDist_le hadPlus prepFirstH_hadPlus hp0 (towerThreshold_eq ▸ hp) l ν
    hν
  rw [hadPlus_ideal, towerThreshold_eq, show Fintype.card hadPlus.L = 3 from rfl,
    Nat.cast_ofNat] at h
  convert h using 3
  ring

end Example

end HTower
