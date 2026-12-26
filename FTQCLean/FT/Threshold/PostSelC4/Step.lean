/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Sim

/-!
# The step of the postselected `[[4, 2, 2]]` simulation

The part of `FT(C)` replacing one location `j` of `C` (`PostSelC4.Compile.segFT`), run in one
picture from data blocks whose logical bits, with the frame of the decoder, are the bits of `C`,
leaves in the blocks of the consumers of the outgoing links of `j` the bits of `C` after `j` with
the faults `G Φ` (`PostSelC4.Compile.step_link`), decodes the record of `C` at `j`
(`PostSelC4.Compile.step_rec`), and gives its parity checks the predicted values
(`PostSelC4.Compile.step_link`, `PostSelC4.Compile.step_meas`).

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§11.1, 12.1 and Fig. 14; D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Definition 10.6.
-/

open CSSTower

namespace PostSelC4.Compile

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
  (β : L → Bool)

/-- **The part of `FT(C)` replacing the location `x` of `C`**: its gadget and the error
detections of its outgoing links. -/
def segFT (x : L × CSSTower.Op Q) : List (Site P × CSSTower.Op (FQ P)) :=
  gadProg P β x.1 ++ DagExRec.trailingECs (edProg P β) x.1 x.2.supp

theorem ftProg_eq_flatMap : ftProg P β = P.flatMap (segFT β) :=
  rfl

theorem edLogical_eq_bits (p : AGP.Pic) (r : Site P → Bool) (k : EdLnk P) :
    edLogical p r k = bits (edLogA p) (edRec r k) := by
  cases p <;> simp [edLogical, bits, edLogA]

theorem measLogical_eq_bits (p : AGP.Pic) (r : Site P → Bool) (j : L) :
    measLogical p r j = bits (measLogA p) (gadRec r j) := by
  cases p <;> simp [measLogical, bits, measLogA]

/-- The records read by the decoder in the picture `p` in an error detection are records of `p`. -/
theorem edLogA_basis (p : AGP.Pic) :
    ∀ n ∈ edLogA p, n < 28 → p.basis ((edOps.getD n (.restG 0)).basis) = false := by
  cases p <;> decide +kernel

/-- The records of the checks of the picture `p` in an error detection are records of `p`. -/
theorem edChkA_basis (p : AGP.Pic) :
    ∀ n ∈ edChkA p, n < 28 → p.basis ((edOps.getD n (.restG 0)).basis) = false := by
  cases p <;> decide +kernel

/-- The records of a measurement gadget of basis `b` are records of the picture in which it is
read. -/
theorem measOps_basis (b : Bool) : ∀ n < 4, ((measOps b).getD n (.restG 0)).basis = b := by
  cases b <;> decide +kernel

theorem bool_add_false (x : Bool) : x + false = x := by
  cases x <;> rfl

theorem bool_false_add (x : Bool) : false + x = x := by
  cases x <;> rfl

theorem gadBlk_cnot_apply (j : L) (b : Bool) {a c : Q} (hac : a ≠ c) (i : ℕ) :
    gadBlk P j b (.cnot a c hac) i = Sum.inl (j, cq b a c i) :=
  rfl

/-- **The blocks leaving a location after its gadget**: the logical bit of the block of `q`, with
the frame of the decoder and the effect of the trailing error detection, is the bit of `q` of `C`
after `j` with the faults `G Φ`; its parity is the predicted one. -/
theorem after_gad (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (Φ : Site P → Fault)
    (ω : Site P → Bool) (r : Site P → Bool) {j : L} {op : CSSTower.Op Q} (hx : (j, op) ∈ P)
    (hmd : ∀ q, op = .meas q → edAt P (j, q) = false)
    (hlink : op.isPrep = false → ∀ q ∈ op.supp, ∃ k : EdLnk P, k.cons = j ∧ k.val.2 = q)
    (S : PSt (FQ P) (Site P)) (T : TrSt Q L) (Dv : PSt Q L)
    (hin : ∀ k : EdLnk P, k.cons = j →
      blkL p S (Sum.inl (j, k.val.2)) + T.1 k.val.2 = Dv.v k.val.2 ∧
        blkP S (Sum.inl (j, k.val.2)) = edPar p (edF p Φ k))
    (hr : ∀ g, S.r (gadS P j g) = false) (k : EdLnk P) (hk : k.val.1 = j) :
    blkL p (run (ftB P β p) (gadProg P β j) (picFs p Φ) ω S) (Sum.inl k.val) +
        (trGad p (β j) j r T op).1 k.val.2 + edTau p (edF p Φ k) =
      (step (p.basis (β j)) j op (simFP β p Φ j) (simW β Φ ω j) Dv).v k.val.2 ∧
    blkP (run (ftB P β p) (gadProg P β j) (picFs p Φ) ω S) (Sum.inl k.val) =
      pOut β p Φ j k.val.2 := by
  have hl : P.lookup j = some op := AGP.Compile.lookup_eq_of_mem hP hx
  have hsupp := EdLnk.mem_supp hP k (hk ▸ hx)
  have hin' : op.isPrep = false → ∀ q ∈ op.supp,
      blkL p S (Sum.inl (j, q)) + T.1 q = Dv.v q ∧ blkP S (Sum.inl (j, q)) = pIn p Φ j q := by
    intro hp q hq
    obtain ⟨k', hk1, rfl⟩ := hlink hp q hq
    obtain ⟨h1, h2⟩ := hin k' hk1
    refine ⟨h1, ?_⟩
    rw [h2, ← hk1, pIn_eq hP]
  obtain ⟨⟨j', q'⟩, hk'⟩ := k
  simp only at hk hsupp ⊢
  subst hk
  cases op with
  | prep q =>
    have hq : q' = q := by simpa [Op.supp] using hsupp
    subst hq
    obtain ⟨hL, hPp⟩ := run_gadProg_prep β hl p (picFs p Φ) ω S hr
    refine ⟨?_, ?_⟩
    · rw [hL]
      simp only [trGad, step, simFP, simW, hl, outF, hk', ↓reduceDIte, Function.update_self]
      cases hb : p.basis (β j')
      · simp only [Bool.false_eq_true, ↓reduceIte, bits_nil, bool_add_false]
        ring
      · obtain rfl := eq_rndPic hb
        simp only [↓reduceIte]
        ring
    · rw [hPp]
      simp only [pOut, hl]
  | cnot a c hac =>
    obtain ⟨hia, hpa⟩ := hin' rfl a (by simp [Op.supp])
    obtain ⟨hic, hpc⟩ := hin' rfl c (by simp [Op.supp])
    have h0 := run_gadProg_cnot β hl p (picFs p Φ) ω S hr 0 (by omega)
    have h1 := run_gadProg_cnot β hl p (picFs p Φ) ω S hr 1 (by omega)
    simp only [gadBlk_cnot_apply] at h0 h1
    have hq : q' = a ∨ q' = c := by simpa [Op.supp] using hsupp
    simp only [trGad, step, simFP, pOut, hl]
    generalize hb : β j' = b at h0 h1 ⊢
    rcases hq with rfl | rfl <;> cases b <;> cases p <;>
      simp only [cq, AGP.Pic.basis, Bool.not_false, Bool.not_true, Bool.false_eq_true,
        Bool.true_eq_false, ↓reduceIte, Nat.sub_self, Nat.sub_zero, one_ne_zero, decide_true,
        decide_false, hac, Ne.symm hac, Function.update_self, Function.update_of_ne hac,
        Function.update_of_ne (Ne.symm hac), outF, hk', ↓reduceDIte, bool_add_false] at h0 h1 ⊢ <;>
      refine ⟨?_, ?_⟩ <;>
      first
        | rw [h0.1]; simp only [← hia, ← hic]; ring
        | rw [h1.1]; simp only [← hia, ← hic]; ring
        | rw [h0.2]; simp only [hpa, hpc]
        | rw [h1.2]; simp only [hpa, hpc]
  | meas q =>
    have hq : q' = q := by simpa [Op.supp] using hsupp
    subst hq
    exact absurd hk' (by rw [hmd q' rfl]; decide)
  | wait q =>
    have hq : q' = q := by simpa [Op.supp] using hsupp
    subst hq
    obtain ⟨hiq, hpq⟩ := hin' rfl q' (by simp [Op.supp])
    obtain ⟨hL, hPp⟩ := run_gadProg_wait β hl p (picFs p Φ) ω S hr
    refine ⟨?_, ?_⟩
    · rw [hL]
      simp only [trGad, step, simFP, hl, outF, hk', ↓reduceDIte, Function.update_self]
      rw [← hiq]
      ring
    · rw [hPp, hpq]
      simp only [pOut, hl]

theorem gadS_ne_ec (j : L) (g : Fin (gadLen (P.lookup j))) (k : EdLnk P) (e : Fin 28) :
    gadS P j g ≠ DagExRec.Site.ec k e :=
  (DagExRec.Site.ec_ne_gad (Lg := fun j => Fin (gadLen (P.lookup j))) k e j g).symm

theorem chkMeas_of_lookup {j : L} {q : Q} (hl : P.lookup j = some (.meas q))
    (Φ : Site P → Fault) :
    chkMeas β Φ j =
      pIn (mPic (β j)) Φ j q + measMu (β j) (mPic (β j)) (gadF (mPic (β j)) Φ j) := by
  unfold chkMeas
  split <;> simp_all

theorem run_segFT (p : AGP.Pic) (F : Site P → PF) (ω : Site P → Bool) (x : L × CSSTower.Op Q)
    (S : PSt (FQ P) (Site P)) :
    run (ftB P β p) (segFT β x) F ω S = run (ftB P β p)
      (DagExRec.trailingECs (edProg P β) x.1 x.2.supp) F ω
        (run (ftB P β p) (gadProg P β x.1) F ω S) :=
  run_append ..

theorem trStep_eq (p : AGP.Pic) (r : Site P → Bool) (T : TrSt Q L) (x : L × CSSTower.Op Q) :
    trStep P p β r T x = trEds p x.1 r (trGad p (β x.1) x.1 r T x.2) x.2.supp :=
  rfl

/-- **The step of the simulation on the links leaving `j`**: the block of the consumer of each
outgoing link of `j` holds, with the frame of the decoder, the bit of `C` after `j` with the
faults `G Φ`, and the parity left by the error detection of the link, whose check takes the
predicted value. -/
theorem step_link (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (Φ : Site P → Fault)
    (ω : Site P → Bool) (r : Site P → Bool) {j : L} {op : CSSTower.Op Q} (hx : (j, op) ∈ P)
    (hmd : ∀ q, op = .meas q → edAt P (j, q) = false)
    (hlink : op.isPrep = false → ∀ q ∈ op.supp, ∃ k : EdLnk P, k.cons = j ∧ k.val.2 = q)
    (S : PSt (FQ P) (Site P)) (T : TrSt Q L) (Dv : PSt Q L)
    (hin : ∀ k : EdLnk P, k.cons = j →
      blkL p S (Sum.inl (j, k.val.2)) + T.1 k.val.2 = Dv.v k.val.2 ∧
        blkP S (Sum.inl (j, k.val.2)) = edPar p (edF p Φ k))
    (hr : ∀ g, S.r (gadS P j g) = false)
    (hre : ∀ k : EdLnk P, k.val.1 = j → ∀ e, S.r (DagExRec.Site.ec k e) = false)
    (hRe : ∀ k : EdLnk P, k.val.1 = j → ∀ e, ftB P β p (DagExRec.Site.ec k e) = false →
      r (DagExRec.Site.ec k e) =
        (run (ftB P β p) (segFT β (j, op)) (picFs p Φ) ω S).r (DagExRec.Site.ec k e))
    (k : EdLnk P) (hk : k.val.1 = j) :
    blkL p (run (ftB P β p) (segFT β (j, op)) (picFs p Φ) ω S) (Sum.inl (k.cons, k.val.2)) +
        (trStep P p β r T (j, op)).1 k.val.2 =
      (step (p.basis (β j)) j op (simFP β p Φ j) (simW β Φ ω j) Dv).v k.val.2 ∧
    blkP (run (ftB P β p) (segFT β (j, op)) (picFs p Φ) ω S) (Sum.inl (k.cons, k.val.2)) =
      edPar p (edF p Φ k) ∧
    bits (edChkA p) (edRec (run (ftB P β p) (segFT β (j, op)) (picFs p Φ) ω S).r k) =
      chkEd β p Φ k := by
  rw [run_segFT] at hRe ⊢
  rw [trStep_eq]
  have hsupp := EdLnk.mem_supp hP k (hk ▸ hx)
  have hr₀ : ∀ k' : EdLnk P, k'.val.1 = j → k'.val.2 ∈ op.supp → ∀ e,
      (run (ftB P β p) (gadProg P β j) (picFs p Φ) ω S).r (DagExRec.Site.ec k' e) = false := by
    intro k' h1 _ e
    rw [run_gadProg_r β j p _ ω S (fun g => gadS_ne_ec j g k' e)]
    exact hre k' h1 e
  have hR : ∀ k' : EdLnk P, k'.val.1 = j → k'.val.2 ∈ op.supp →
      edLogical p r k' = bits (edLogA p) (edRec (run (ftB P β p)
        (DagExRec.trailingECs (edProg P β) j op.supp) (picFs p Φ) ω
          (run (ftB P β p) (gadProg P β j) (picFs p Φ) ω S)).r k') := by
    intro k' h1 _
    rw [edLogical_eq_bits]
    refine bits_congr fun n hn => ?_
    unfold edRec
    split_ifs with h
    · exact hRe k' h1 ⟨n, h⟩ (edLogA_basis p n hn h)
    · rfl
  obtain ⟨h1, h2, h3⟩ := run_trailing β hP p j (picFs p Φ) ω r (Op.supp_nodup op)
    (run (ftB P β p) (gadProg P β j) (picFs p Φ) ω S) (trGad p (β j) j r T op) hr₀ hR k hk hsupp
  obtain ⟨g1, g2⟩ := after_gad β hP p Φ ω r hx hmd hlink S T Dv hin hr k hk
  refine ⟨?_, h2, ?_⟩
  · rw [h1]
    exact g1
  · rw [h3, g2, chkEd, hk]

/-- The trailing error detections of `j` leave the records of the gadget of `j`. -/
theorem gadRec_run_trailing (p : AGP.Pic) (F : Site P → PF) (ω : Site P → Bool) (j : L)
    (qs : List Q) (S : PSt (FQ P) (Site P)) :
    gadRec (run (ftB P β p) (DagExRec.trailingECs (edProg P β) j qs) F ω S).r j =
      gadRec S.r j := by
  funext n
  unfold gadRec
  split_ifs with h
  · exact run_trailing_r β p j F ω (fun k _ _ e => DagExRec.Site.ec_ne_gad k e j _) S
  · rfl

/-- The sites of a measurement gadget record in the picture in which it is read. -/
theorem ftB_gad_meas {j : L} {q : Q} (hl : P.lookup j = some (.meas q)) (p : AGP.Pic)
    (g : Fin (gadLen (P.lookup j))) : ftB P β p (gadS P j g) = p.basis (β j) := by
  have h4 : gadLen (P.lookup j) = 4 := by rw [hl]; rfl
  have hg : (g : ℕ) < 4 := lt_of_lt_of_eq g.isLt h4
  change p.basis (gadOpAt (β j) (P.lookup j) g).basis = _
  rw [gadOpAt_of_eq (β j) hl g, gadOps_meas, measOps_basis (β j) g hg]

/-- **The step of the simulation on the record**: the decoder of the picture `p` decodes, at a
measurement of `C` read in `p`, the record of `C` with the faults `G Φ`. -/
theorem step_rec (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (Φ : Site P → Fault)
    (ω : Site P → Bool) (r : Site P → Bool) {j : L} {op : CSSTower.Op Q} (hx : (j, op) ∈ P)
    (hlink : op.isPrep = false → ∀ q ∈ op.supp, ∃ k : EdLnk P, k.cons = j ∧ k.val.2 = q)
    (S : PSt (FQ P) (Site P)) (T : TrSt Q L) (Dv : PSt Q L)
    (hin : ∀ k : EdLnk P, k.cons = j →
      blkL p S (Sum.inl (j, k.val.2)) + T.1 k.val.2 = Dv.v k.val.2 ∧
        blkP S (Sum.inl (j, k.val.2)) = edPar p (edF p Φ k))
    (hr : ∀ g, S.r (gadS P j g) = false)
    (hRg : ∀ g, ftB P β p (gadS P j g) = false →
      r (gadS P j g) = (run (ftB P β p) (segFT β (j, op)) (picFs p Φ) ω S).r (gadS P j g))
    (hT2 : ∀ l, T.2 l = Dv.r l) (l : L) :
    (trStep P p β r T (j, op)).2 l =
      (step (p.basis (β j)) j op (simFP β p Φ j) (simW β Φ ω j) Dv).r l := by
  have hl : P.lookup j = some op := AGP.Compile.lookup_eq_of_mem hP hx
  rw [trStep_eq, trEds_snd]
  cases op with
  | prep q => exact hT2 l
  | cnot a c hac =>
    simp only [trGad, step]
    split_ifs <;> exact hT2 l
  | wait q => exact hT2 l
  | meas q =>
    simp only [trGad, step]
    by_cases hb : p.basis (β j) = true
    · simp only [hb, ↓reduceIte]
      exact hT2 l
    · rw [Bool.not_eq_true] at hb
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      by_cases hlj : l = j
      · subst hlj
        simp only [Function.update_self, simFP, hl, hb, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨k, hk1, hk2⟩ := hlink rfl q (by simp [Op.supp])
        have hi := (hin k hk1).1
        rw [hk2] at hi
        have hm := (run_gadProg_meas β hl p hb (picFs p Φ) ω S hr).1
        have hlog : measLogical p r l = bits (measLogA p)
            (gadRec (run (ftB P β p) (gadProg P β l) (picFs p Φ) ω S).r l) := by
          rw [measLogical_eq_bits, ← gadRec_run_trailing β p (picFs p Φ) ω l (Op.meas q).supp]
          refine bits_congr fun n _ => ?_
          unfold gadRec
          split_ifs with h
          · rw [hRg ⟨n, h⟩ (by rw [ftB_gad_meas β hl p]; exact hb), run_segFT]
          · rfl
        rw [hlog, hm, ← hi]
        ring
      · rw [Function.update_of_ne hlj, Function.update_of_ne hlj]
        exact hT2 l

/-- **The step of the simulation on the check of a measurement**: the parity of the outcomes of the
measurement gadget of `j`, in the picture in which it is read, is the predicted one. -/
theorem step_meas (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (Φ : Site P → Fault)
    (ω : Site P → Bool) {j : L} {q : Q} (hx : (j, .meas q) ∈ P) (hb : p.basis (β j) = false)
    (hlink : ∃ k : EdLnk P, k.cons = j ∧ k.val.2 = q) (S : PSt (FQ P) (Site P))
    (hin : ∀ k : EdLnk P, k.cons = j → blkP S (Sum.inl (j, k.val.2)) = edPar p (edF p Φ k))
    (hr : ∀ g, S.r (gadS P j g) = false) :
    bits [0, 1, 2, 3]
        (gadRec (run (ftB P β p) (segFT β (j, .meas q)) (picFs p Φ) ω S).r j) =
      chkMeas β Φ j := by
  have hl : P.lookup j = some (.meas q) := AGP.Compile.lookup_eq_of_mem hP hx
  obtain rfl := eq_mPic hb
  rw [run_segFT, gadRec_run_trailing, (run_gadProg_meas β hl _ hb (picFs _ Φ) ω S hr).2]
  obtain ⟨k, hk1, rfl⟩ := hlink
  rw [hin k hk1, chkMeas_of_lookup β hl, ← hk1, pIn_eq hP]

/-- The part of `FT(C)` replacing `j` leaves the blocks of the consumers of the links neither
leaving nor entering `j`. -/
theorem run_segFT_v (hP : (P.map Prod.fst).Nodup) (p : AGP.Pic) (F : Site P → PF)
    (ω : Site P → Bool) {j : L} {op : CSSTower.Op Q} (hl : P.lookup j = some op)
    (S : PSt (FQ P) (Site P)) (k : EdLnk P) (h1 : k.val.1 ≠ j) (h2 : k.cons ≠ j) (i : Fin 4) :
    (run (ftB P β p) (segFT β (j, op)) F ω S).v (Sum.inl (k.cons, k.val.2), i) =
      S.v (Sum.inl (k.cons, k.val.2), i) := by
  rw [run_segFT]
  refine (run_trailing_v β p j F ω (fun k' hk' _ => ⟨fun he => h2 ?_, Sum.inl_ne_inr,
    fun he => h1 ?_⟩) _ i).trans ?_
  · rw [← hk']
    exact congrArg Prod.fst (Sum.inl_injective he)
  · have he' := Prod.ext_iff.mp (Sum.inl_injective he)
    rw [← EdLnk.eq_of_cons_eq hP he'.2.symm he'.1.symm]
    exact hk'
  · refine run_gadProg_v β hl p F ω S (fun n he => h2 ?_) i
    cases op <;>
    · simp only [gadBlk, Sum.inl.injEq, Prod.mk.injEq] at he
      exact he.1.symm

/-- The decoder through the part of `FT(C)` replacing `j` keeps the frame of the qubits that `j`
does not act on. -/
theorem trStep_fst_of_notMem (p : AGP.Pic) (r : Site P → Bool) (T : TrSt Q L) {j : L}
    {op : CSSTower.Op Q} {u : Q} (hu : u ∉ op.supp) :
    (trStep P p β r T (j, op)).1 u = T.1 u := by
  rw [trStep_eq, trEds_fst_of_notMem p j r hu]
  cases op with
  | prep q =>
    simp only [Op.supp, List.mem_singleton] at hu
    exact Function.update_of_ne hu _ _
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hu
    simp only [trGad]
    split_ifs
    · exact Function.update_of_ne hu.1 _ _
    · exact Function.update_of_ne hu.2 _ _
  | meas q =>
    simp only [trGad]
    split_ifs <;> rfl
  | wait q => rfl

/-- The part of `FT(C)` replacing `j` writes only the records of its sites. -/
theorem run_segFT_r (p : AGP.Pic) (F : Site P → PF) (ω : Site P → Bool) {j : L}
    {op : CSSTower.Op Q} (S : PSt (FQ P) (Site P)) {s : Site P}
    (hg : ∀ g, gadS P j g ≠ s)
    (he : ∀ k : EdLnk P, k.val.1 = j → ∀ e, DagExRec.Site.ec k e ≠ s) :
    (run (ftB P β p) (segFT β (j, op)) F ω S).r s = S.r s := by
  rw [run_segFT, run_trailing_r β p j F ω (fun k hk _ e => he k hk e)]
  exact run_gadProg_r β j p F ω S hg

end PostSelC4.Compile
