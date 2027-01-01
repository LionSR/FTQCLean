/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragTower
/-!
# The tower of any kit of measurement-free gadgets (Sections 13.5, 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291): a fault-tolerant protocol whose gadgets are made
without measurement "still has a threshold": all that the argument uses is that the gadgets
are fault tolerant for a quantum code of the qubits and a classical code of the bits, and that
their sizes do not depend on the circuit.

An `MFKit t` is such a set of gadgets: a code of a qubit and a code of a bit on one block, an
EC gadget for each of the two, and one gadget for every location of a circuit with classical
wires, correct with at most `t` faults (GPP, GCP, ECRP, ECCP); the gadget preparing an encoded
magic state is correct without faults, as in Section 13.5. The code of a qubit is any block
code, and `t` is any number.

The outcome of a circuit may depend on the wires of the types whose code can be read
(`WCode.Read`). The code of a bit can always be read, so every kit applies to the circuits whose
outcome depends on their bits only (`WSpec.ReadsBits`), the final measurements being locations of
the circuit, as noisy as the others. If the code of a qubit can be read as well, as for the CSS
codes with a transversal measurement, the kit also applies to circuits with an ideal final readout
of all wires.

## Main definitions

* `MFTable`, `MFKit`: gadgets of one level, and gadgets that are correct.
* `MFKit.next`, `MFKit.tower`: the compilation of a circuit with a kit, and its tower.
* `MFKit.level`: one level of the tower.

## Main statements

* `MFKit.exists_advNoise_zero_tower`: noise of rate `p` on the level `l` of the tower is noise
  on the circuit of rate `(C p) ^ ((t + 1) ^ l) / C` at the locations other than preparations
  of magic states, and of rate `(2 E + 3) p` at these, `E` the size of the encoder.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 13.5, Theorems 10.4, 14.6, 14.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire MFGad

/-! ### The two rates of a tower with a code correcting `t` errors -/

/-- **The two rates below `l` levels of a tower with fragile locations**, for any `t ≥ 1`: under
the constant rate `p` with `C p ≤ 1 / 2`, the rate of an ordinary location is at most
`(C p) ^ ((t + 1) ^ l) / C` and the rate of a fragile location at most `(2 N + 3) p`
(Gottesman, Theorem 10.4 with Section 13.5). -/
theorem iterate_fragStep_const_le {C N p : ℝ} {t : ℕ} (ht : 1 ≤ t) (hC : 1 ≤ C) (hN : 0 ≤ N)
    (hp0 : 0 ≤ p) (hp : C * p ≤ 1 / 2) (l : ℕ) :
    (fragStep C N t)^[l] (fun _ => p) false ≤ 1 / C * (C * p) ^ (t + 1) ^ l ∧
      (fragStep C N t)^[l] (fun _ => p) true ≤ (2 * N + 3) * p := by
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  have key : ∀ l, 0 ≤ (fragStep C N t)^[l] (fun _ => p) false ∧
      (fragStep C N t)^[l] (fun _ => p) false ≤ 1 / C * (C * p) ^ (t + 1) ^ l ∧
      C * (fragStep C N t)^[l] (fun _ => p) false ≤ 1 / 2 ∧
      (fragStep C N t)^[l] (fun _ => p) true +
        2 * (N + 1) * (fragStep C N t)^[l] (fun _ => p) false ≤ p + 2 * (N + 1) * p := by
    intro l
    induction l with
    | zero =>
      refine ⟨hp0, ?_, hp, le_rfl⟩
      simp only [Function.iterate_zero, id_eq, pow_zero, pow_one]
      rw [one_div, inv_mul_cancel_left₀ hC0.ne']
    | succ l ih =>
      obtain ⟨h0, h1, h2, h3⟩ := ih
      rw [Function.iterate_succ_apply']
      set y := (fragStep C N t)^[l] fun _ => p
      have hy1 : y false ≤ 1 := by nlinarith
      have hsq : C * y false ^ (t + 1) ≤ C * y false ^ (1 + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h0 hy1 (by omega)) hC0.le
      obtain ⟨-, k2, k3⟩ := fragStep_one_step (N := N) hC0 hN h0 h2
      simp only [fragStep] at k2 k3 ⊢
      refine ⟨by positivity, ?_, ?_, ?_⟩
      · calc C * y false ^ (t + 1) ≤ C * (1 / C * (C * p) ^ (t + 1) ^ l) ^ (t + 1) := by gcongr
          _ = (1 / C) ^ t * (C * p) ^ (t + 1) ^ (l + 1) := by
            have hCt : C * (1 / C) ^ (t + 1) = (1 / C) ^ t := by
              rw [pow_succ, mul_comm, mul_assoc, one_div, inv_mul_cancel₀ hC0.ne', mul_one]
            rw [mul_pow, ← mul_assoc, hCt, ← pow_mul, ← pow_succ]
          _ ≤ (1 / C) ^ 1 * (C * p) ^ (t + 1) ^ (l + 1) := by
            refine mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by positivity) ?_ ht)
              (by positivity)
            rw [div_le_one hC0]
            exact hC
          _ = 1 / C * (C * p) ^ (t + 1) ^ (l + 1) := by rw [pow_one]
      · exact (mul_le_mul_of_nonneg_left hsq hC0.le).trans k2
      · have h4 : 0 ≤ 2 * (N + 1) := by linarith
        have h5 := mul_le_mul_of_nonneg_left hsq h4
        linarith
  obtain ⟨h0, h1, -, h3⟩ := key l
  exact ⟨h1, by nlinarith⟩

/-! ### Kits -/

/-- **The gadgets of one level without measurement**, for circuits on any wires (Gottesman,
Section 15.3.1): the codes of a qubit and of a bit on the wires `X` of a block, the EC gadget of
each of the two, of `N` locations, and one gadget of `M + 1` locations for every location of a
circuit with classical wires. -/
structure MFTable where
  /-- The wires of a block. -/
  X : Type
  /-- The syndrome register of a block. -/
  Rb : Type
  /-- A block has finitely many wires. -/
  [finX : Fintype X]
  /-- The wires of a block have decidable equality. -/
  [decX : DecidableEq X]
  /-- There are finitely many syndromes. -/
  [finRb : Fintype Rb]
  /-- The syndromes have decidable equality. -/
  [decRb : DecidableEq Rb]
  /-- The code of a qubit and the code of a bit. -/
  code : BCode X Rb
  /-- The number of locations of an EC gadget. -/
  N : ℕ
  /-- The number of locations of a gadget, minus one. -/
  M : ℕ
  /-- The bits among the wires of the block of a qubit. -/
  xbit : X → Bool
  /-- The locations of the EC gadgets of a qubit (`false`) and of a bit (`true`). -/
  ec : Bool → ℕ → WLoc X
  /-- The locations of the gadget of a location. -/
  gad : ∀ {W : Type} [Fintype W] [DecidableEq W], WLoc W → ℕ → WLoc (W × X)

attribute [instance] MFTable.finX MFTable.decX MFTable.finRb MFTable.decRb

/-- **The gadgets of a table for the circuits on the wires `W`.** -/
def MFTable.gadget (K : MFTable) (W : Type) [Fintype W] [DecidableEq W] : WGad W K.X where
  N := K.N
  M := K.M
  xbit := K.xbit
  ec := K.ec
  gad := K.gad

/-- **A kit of measurement-free gadgets tolerating `t` faults** (Gottesman, Section 15.3.1 with
Sections 10.2 and 13.5): the gadgets of a table have gadgets themselves, are correct with at
most `t` faults for the codes of the table, and act on boundedly many wires; the gadget of the
preparation of a magic state is correct without faults and contains at most one such
preparation. The circuits are made of the locations `MFGad.mfDomT`: `CNOT`, `H`, powers of the
phase gate, reversible gates on bits, copies of qubits onto fresh bits, Pauli and phase gates
controlled by bits, preparations of `|0⟩` and of the magic state `T|+⟩`.

A kit without measurement is not read as a gadget table (`HilbertMB.Kit`), as a kit with
measurements is by `Kit.ofMeas`. A gadget of a table without faults acts as one labelled Kraus
operator of its location for every value of the classical memory (`Kit.IsFTF`). A gadget of an
`MFKit` without faults acts as its location up to operators diagonal in the bits it reads
(`correct`): the code of a bit does not correct phase errors, and the bits are part of the register
(Section 15.3.1, p. 287). The two kinds of ideal locations define different noise
(`QSpec.not_realizedIn_mfNoisy`). The codes of both kinds of kits are block codes `BlockCode`. -/
structure MFKit (t : ℕ) extends MFTable where
  /-- A bound of the number of wires of the locations of the gadgets. -/
  m₀ : ℕ
  /-- A bound of the number of locations of the gadget of the preparation of a magic state that are
  not such preparations. -/
  encN : ℕ
  /-- The gadgets are well formed. -/
  wf : ∀ {W : Type} [Fintype W] [DecidableEq W] (bit : W → Bool),
    (toMFTable.gadget W).WF bit (mfDomT bit)
  /-- The gadgets are correct with at most `t` faults, those of the preparations of magic states
  without faults. -/
  correct : ∀ {W : Type} [Fintype W] [DecidableEq W] (bit : W → Bool),
    (toMFTable.gadget W).CorrectDF code.code bit (mfDomT bit) tFr t
  /-- The locations of a gadget have gadgets. -/
  gad_mem : ∀ {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool} {k : WLoc W},
    k ∈ mfDomT bit → ∀ l, gad k l ∈ mfDomT ((toMFTable.gadget W).bit1 bit)
  /-- The locations of an EC gadget have gadgets. -/
  ec_mem : ∀ {W : Type} [Fintype W] [DecidableEq W] (bit : W → Bool) (w : W) (l : ℕ),
    (ec (bit w) l).map (Function.Embedding.sectR w X) ∈
      mfDomT ((toMFTable.gadget W).bit1 bit)
  /-- The gadget of a location that is not the preparation of a magic state contains no such
  preparation. -/
  gad_notMem : ∀ {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool} {k : WLoc W},
    k ∈ mfDomT bit → k ∉ (tFr : Set (WLoc W)) → ∀ l, gad k l ∉ (tFr : Set (WLoc (W × X)))
  /-- The gadget of the preparation of a magic state contains at most one such preparation. -/
  gad_unique : ∀ {W : Type} [Fintype W] [DecidableEq W] {k : WLoc W},
    k ∈ (tFr : Set (WLoc W)) → ∀ l l', gad k l ∈ (tFr : Set (WLoc (W × X))) →
      gad k l' ∈ (tFr : Set (WLoc (W × X))) → l = l'
  /-- The gadget of the preparation of a magic state has at most `encN` other locations. -/
  gad_encN : ∀ {W : Type} [Fintype W] [DecidableEq W] {k : WLoc W},
    k ∈ (tFr : Set (WLoc W)) → ∃ s : Finset ℕ, s.card ≤ encN ∧
      ∀ l ≤ M, gad k l ∉ (tFr : Set (WLoc (W × X))) → l ∈ s
  /-- The EC gadgets contain no preparation of a magic state. -/
  ec_notMem : ∀ {W : Type} (b : Bool) (w : W) (l : ℕ),
    (ec b l).map (Function.Embedding.sectR w X) ∉ (tFr : Set (WLoc (W × X)))
  /-- A location of a gadget acts on at most as many wires as the location, or on at most `m₀`
  wires. -/
  card_supp_gad : ∀ {W : Type} [Fintype W] [DecidableEq W] {bit : W → Bool} {k : WLoc W},
    k ∈ mfDomT bit → ∀ l, (gad k l).supp.card ≤ max k.supp.card m₀
  /-- A location of an EC gadget acts on at most `m₀` wires. -/
  card_supp_ec : ∀ (b : Bool) (l : ℕ), (ec b l).supp.card ≤ m₀

namespace MFKit

variable {t : ℕ} (K : MFKit t) {Out : Type} [Fintype Out] [DecidableEq Out]

omit [Fintype Out] [DecidableEq Out] in
/-- The locations of the compiled circuit have gadgets. -/
theorem ft_mem_dom {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} (Ws : WSpec W n Out)
    (hdom : ∀ j, Ws.kind j ∈ mfDomT Ws.bit) (p : Fin (Ws.ftN (K.gadget W) + 2)) :
    (Ws.ft (K.gadget W) K.code (K.wf Ws.bit) hdom).kind p ∈
      mfDomT (Ws.ft (K.gadget W) K.code (K.wf Ws.bit) hdom).bit := by
  obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos Ws.supp (K.gadget W).N (K.gadget W).M p
  change Ws.ftKind (K.gadget W) _ ∈ mfDomT ((K.gadget W).bit1 Ws.bit)
  rw [WSpec.ftKind_pos]
  cases s with
  | inl i => exact K.gad_mem (hdom v) _
  | inr ml => exact K.ec_mem Ws.bit _ _

/-- **The compilation of a circuit with the gadgets of a kit** (Gottesman, Definition 10.6 with
Section 15.3.1): a circuit of the same kind on the blocks. -/
noncomputable def next (L : LvlT Out) : LvlT Out where
  W := L.W × K.X
  n := L.Ws.ftN (K.gadget L.W)
  Ws := L.Ws.ft (K.gadget L.W) K.code (K.wf L.Ws.bit) L.hdom
  hdom := K.ft_mem_dom L.Ws L.hdom

/-- **The tower of compilations of a circuit with a kit.** -/
noncomputable def tower (L : LvlT Out) : ℕ → LvlT Out
  | 0 => L
  | k + 1 => K.next (tower L k)

omit [Fintype Out] [DecidableEq Out] in
/-- **A kit applies to every circuit whose outcome depends on its bits only**: the code of a bit
can be read. -/
theorem readsOn_of_readsBits {W : Type} [Fintype W] [DecidableEq W] {n : ℕ} {Ws : WSpec W n Out}
    (hb : Ws.ReadsBits) : Ws.ReadsOn K.code.Read :=
  hb.mono K.code.reads

/-- If the code of a qubit can be read, both codes can be read. -/
theorem read_of_read (hK : K.code.Read false) : ∀ b, K.code.Read b
  | false => hK
  | true => K.code.reads true rfl

omit [Fintype Out] [DecidableEq Out] in
/-- **If the code of a qubit can be read, the kit applies to every circuit.** -/
theorem readsOn_of_read (hK : K.code.Read false) {W : Type} [Fintype W] [DecidableEq W] {n : ℕ}
    (Ws : WSpec W n Out) : Ws.ReadsOn K.code.Read := fun _ _ h =>
  congrArg Ws.read (funext fun w => h w (K.read_of_read hK _))

/-- The outcome of every circuit of the tower depends only on the wires whose code can be read, if
that of the circuit does. -/
theorem tower_readsOn {L : LvlT Out} (hb : L.Ws.ReadsOn K.code.Read) :
    ∀ k, (K.tower L k).Ws.ReadsOn K.code.Read
  | 0 => hb
  | k + 1 => (K.tower L k).Ws.ft_readsOn (K.gadget (K.tower L k).W) K.code (K.code.reads true rfl)
      (tower_readsOn hb k) (K.wf (K.tower L k).Ws.bit) (K.tower L k).hdom

/-- **One level of the tower of a kit** (Gottesman, Sections 13.5, 15.3.1, Lemma 14.5): the
compiled circuit simulates the circuit, a preparation of a magic state being bad as soon as one
location of its gadget is faulty, every other location when its extended rectangle has more than
`t` faults. -/
noncomputable def level (L : LvlT Out) (hb : L.Ws.ReadsOn K.code.Read) :
    CohLevelF (K.next L).Ws.isClassical (K.next L).Ws.supp L.Ws.isClassical L.Ws.lay t
      (Fin (K.gadget L.W).N) (Fin ((K.gadget L.W).M + 1)) :=
  L.Ws.cohLevelDFB (K.gadget L.W) (K.wf L.Ws.bit) L.hdom K.code hb (K.correct L.Ws.bit)

variable (L : LvlT Out) (hb : L.Ws.ReadsOn K.code.Read)

/-- A location that is not the preparation of a magic state has no fragile gadget location. -/
theorem level_frag_of_isT_eq_false {j : Fin (L.n + 2)} (h : L.isT j = false) :
    (K.level L hb).frag j = ∅ :=
  WSpec.fragOf_of_notMem (by simpa [LvlT.isT] using h)

/-- A location of the gadget of `v` is a preparation of a magic state only if `v` is one. -/
theorem isT_of_next_isT_inl (v : Fin (L.n + 2)) (i : Fin ((K.gadget L.W).M + 1))
    (h : (K.next L).isT (FTIx.pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M v (Sum.inl i)) =
      true) : L.isT v = true := by
  by_contra hv
  simp only [LvlT.isT, decide_eq_true_eq] at h hv
  refine K.gad_notMem (L.hdom v) hv i ?_
  have h' := L.Ws.ftKind_pos (K.gadget L.W) v (Sum.inl i)
  change L.Ws.ftKind (K.gadget L.W) _ ∈ _ at h
  rw [h'] at h
  exact h

/-- The gadget of a location has at most one preparation of a magic state. -/
theorem next_isT_inl_unique (v : Fin (L.n + 2)) (i i' : Fin ((K.gadget L.W).M + 1))
    (h : (K.next L).isT (FTIx.pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M v (Sum.inl i)) =
      true)
    (h' : (K.next L).isT (FTIx.pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M v
      (Sum.inl i')) = true) : i = i' := by
  have hv := K.isT_of_next_isT_inl L v i h
  simp only [LvlT.isT, decide_eq_true_eq] at h h' hv
  change L.Ws.ftKind (K.gadget L.W) _ ∈ _ at h h'
  rw [L.Ws.ftKind_pos] at h h'
  exact Fin.ext (K.gad_unique hv i i' h h')

/-- No location of the compiled circuit in an EC gadget is a preparation of a magic state. -/
theorem next_isT_inr (v : Fin (L.n + 2))
    (s : Fin (FTIx.cnt L.Ws.supp v) × Fin (K.gadget L.W).N) :
    (K.next L).isT (FTIx.pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M v (Sum.inr s)) =
      false := by
  have h := K.ec_notMem (L.Ws.bit (L.Ws.lay.lblk (FTIx.seg L.Ws.supp v s.1)))
    (L.Ws.lay.lblk (FTIx.seg L.Ws.supp v s.1)) s.2
  simp only [LvlT.isT, decide_eq_false_iff_not]
  change L.Ws.ftKind (K.gadget L.W) _ ∉ _
  rw [L.Ws.ftKind_pos]
  exact h

/-- The fragile locations of `j` are the locations of its gadget, when `j` is the preparation
of a magic state. -/
theorem mem_fragPre_iff (j : Fin (L.n + 2)) (x : Fin ((K.next L).n + 2)) :
    x ∈ (K.level L hb).fragPre j ↔ L.isT j = true ∧
      ∃ i, x = FTIx.pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M j (Sum.inl i) := by
  have he := FTIx.emb_pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M
  rw [FragLevel.mem_fragPre_iff]
  by_cases hT : L.isT j = true
  · have hf : (K.level L hb).frag j = univ :=
      WSpec.fragOf_of_mem (by simpa [LvlT.isT] using hT)
    simp only [hf, mem_univ, true_and, hT]
    constructor
    · rintro ⟨a, hxa⟩
      obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M x
      change FTIx.emb _ _ _ _ = _ at hxa
      rw [he] at hxa
      rcases s with i | ⟨m, l⟩
      · simp only [FTIx.slotSite, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.inj_iff,
          heq_eq_eq] at hxa
        obtain ⟨rfl, rfl⟩ := hxa
        exact ⟨_, rfl⟩
      · exact absurd hxa (DagExRec.Site.ec_ne_gad _ _ _ _)
    · rintro ⟨i, rfl⟩
      exact ⟨i, he _ _⟩
  · rw [Bool.not_eq_true] at hT
    simp only [K.level_frag_of_isT_eq_false L hb hT, notMem_empty, false_and, exists_false, hT,
      Bool.false_eq_true]

/-- The locations of an extended rectangle outside the gadget of a preparation of a magic
state are not preparations of magic states. -/
theorem level_isT_eq_false (j : Fin (L.n + 2)) (x : Fin ((K.next L).n + 2))
    (hx : x ∈ (K.level L hb).exRecPre j) (hf : x ∉ (K.level L hb).fragPre j) :
    (K.next L).isT x = false := by
  obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M x
  rcases s with i | s
  · rw [Bool.eq_false_iff]
    intro hT
    have hx' := FragLevel.mem_exRecPre_iff.1 hx
    change FTIx.emb _ _ _ _ ∈ _ at hx'
    rw [FTIx.emb_pos] at hx'
    have hvj : v = j := by simpa [FTIx.slotSite] using hx'
    subst hvj
    exact hf ((K.mem_fragPre_iff L hb v _).2 ⟨K.isT_of_next_isT_inl L v i hT, i, rfl⟩)
  · exact K.next_isT_inr L v s

/-- The gadget of a preparation of a magic state has at most one preparation of a magic
state. -/
theorem card_fragPre_isT_le (j : Fin (L.n + 2)) :
    #(((K.level L hb).fragPre j).filter fun x => (K.next L).isT x = true) ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  obtain ⟨hx, hxT⟩ := mem_filter.1 hx
  obtain ⟨hy, hyT⟩ := mem_filter.1 hy
  obtain ⟨-, i, rfl⟩ := (K.mem_fragPre_iff L hb j x).1 hx
  obtain ⟨-, i', rfl⟩ := (K.mem_fragPre_iff L hb j y).1 hy
  rw [K.next_isT_inl_unique L j i i' hxT hyT]

/-- The gadget of a preparation of a magic state has at most `encN` other locations. -/
theorem card_fragPre_not_isT_le (j : Fin (L.n + 2)) :
    #(((K.level L hb).fragPre j).filter fun x => (K.next L).isT x = false) ≤ K.encN := by
  by_cases hj : L.isT j = true
  · obtain ⟨s, hs, hsl⟩ := K.gad_encN (k := L.Ws.kind j) (by simpa [LvlT.isT] using hj)
    refine (card_le_card fun x hx => ?_).trans ((card_image_le (s := s) (f := fun l =>
      FTIx.pos L.Ws.supp (K.gadget L.W).N (K.gadget L.W).M j (Sum.inl (Fin.ofNat _ l)))).trans hs)
    obtain ⟨hx, hxT⟩ := mem_filter.1 hx
    obtain ⟨-, i, rfl⟩ := (K.mem_fragPre_iff L hb j x).1 hx
    refine mem_image.2 ⟨i, hsl i (Nat.lt_succ_iff.1 i.isLt) ?_, by rw [Fin.ofNat_val_eq_self]⟩
    simp only [LvlT.isT, decide_eq_false_iff_not] at hxT
    change L.Ws.ftKind (K.gadget L.W) _ ∉ _ at hxT
    rwa [L.Ws.ftKind_pos] at hxT
  · rw [card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx =>
      absurd ((K.mem_fragPre_iff L hb j x).1 hx).1 hj)]
    exact Nat.zero_le _

/-- **The number of wires of the locations of the tower** of circuits whose locations act on at
most `m` wires. -/
def wires (m : ℕ) : ℕ :=
  max (max m 15) K.m₀

variable {L}

/-- Every location of the tower acts on at most `K.wires m` wires. -/
theorem card_supp_tower_le {m : ℕ} (hm : ∀ j, (L.Ws.supp j).card ≤ max m 15) (k : ℕ)
    (j : Fin ((K.tower L k).n + 2)) : ((K.tower L k).Ws.supp j).card ≤ K.wires m := by
  induction k with
  | zero => exact (hm j).trans (le_max_left _ _)
  | succ k ih =>
    set L' := K.tower L k
    obtain ⟨⟨v, s⟩, rfl⟩ := FTIx.exists_pos L'.Ws.supp (K.gadget L'.W).N (K.gadget L'.W).M j
    change (L'.Ws.ftKind (K.gadget L'.W) _).supp.card ≤ _
    rw [WSpec.ftKind_pos]
    rcases s with i | ⟨k, l⟩
    · exact (K.card_supp_gad (L'.hdom v) i).trans (max_le (ih v) (le_max_right _ _))
    · rw [WSpec.slotKind, WLoc.supp_map, Finset.card_map]
      exact (K.card_supp_ec _ l).trans (le_max_right _ _)

/-- A bound of the number of locations of an extended rectangle of the tower, for circuits whose
locations act on at most `m` wires, not less than `t + 1`. -/
def exSize (m : ℕ) : ℕ :=
  max (t + 1) (2 * K.wires m * K.N + (K.M + 1))

/-- **The constant of the level reduction** of the tower of a kit for circuits whose locations
act on at most `m` wires: `C(A, t + 1)`, `A` the size of an extended rectangle
(Gottesman, Theorem 14.6). -/
def thrC (m : ℕ) : ℕ :=
  (K.exSize m).choose (t + 1)

/-- The constant of the level reduction is positive. -/
theorem thrC_pos (m : ℕ) : 0 < K.thrC m :=
  Nat.choose_pos (le_max_left _ _)

/-- **`l` levels of the measurement-free tower of a kit** (Gottesman, Section 15.3.1, pp. 290–291,
with Section 13.5 and Theorems 10.4, 14.6, 14.7): for a circuit with classical wires whose outcome
depends only on the wires whose code can be read (on its bits, or on any wires if the code of a
qubit can be read) and whose locations act on at most `max m 15` wires, adversarial noise of rate
`p` with `C p ≤ 1 / 2` on the level `l` of its tower (block-local CP faults on every location, the
other locations ideal up to operators diagonal in the data they read) is such noise on the circuit,
with the rate `(2 E + 3) p` at the preparations of magic states, `E = K.encN` the size of the
encoder of a magic state, and `(C p) ^ ((t + 1) ^ l) / C` at every other location, `C` the constant
`K.thrC m`. -/
theorem exists_advNoise_zero_tower (ht : 1 ≤ t) (hb : L.Ws.ReadsOn K.code.Read) {m : ℕ}
    (hm : ∀ j, (L.Ws.supp j).card ≤ max m 15) {I : Type*} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (K.thrC m : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise (K.tower L l).Ws.noisy I) (hν : ∀ x, ν.rate x ≤ p) :
    ∃ ν₀ : AdvNoise L.Ws.noisy I, ν₀.out = ν.out ∧
      ∀ j, ν₀.rate j ≤ if L.isT j = true then (2 * (K.encN : ℝ) + 3) * p
        else 1 / (K.thrC m : ℝ) * ((K.thrC m : ℝ) * p) ^ (t + 1) ^ l := by
  have hC1 : (1 : ℝ) ≤ K.thrC m := by exact_mod_cast K.thrC_pos m
  have hN0 : (0 : ℝ) ≤ (K.encN : ℝ) := Nat.cast_nonneg _
  have hx : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp0
  obtain ⟨ν₀, hout, hrate⟩ := exists_advNoise_zero_of_profileReduces
    (N := fun k => (K.tower L k).Ws.circuit.noisyCoh (K.tower L k).Ws.lay.blk
      (K.tower L k).Ws.isClassical) (I := I) (kind := fun k => (K.tower L k).isT)
    (F := fragStep (K.thrC m) (K.encN : ℝ) t) (mapsTo_fragStep (by linarith) hN0 t)
    (fun k r hr => (K.level (K.tower L k) (K.tower_readsOn hb k)).profileReduces
      (fun j => (FragLevel.card_exRecPre_le _ j).trans
        (((K.tower L k).Ws.card_exRec_ft_le (K.gadget (K.tower L k).W)
          (K.card_supp_tower_le hm k) j).trans (le_max_right _ _)))
      (K.tower L (k + 1)).isT (K.tower L k).isT
      (fun _ h => K.level_frag_of_isT_eq_false _ _ h) (K.level_isT_eq_false _ _)
      (K.card_fragPre_isT_le _ _) (K.card_fragPre_not_isT_le _ _) I hr) l (fun _ => p) hx ν hν
  refine ⟨ν₀, hout, fun j => (hrate j).trans ?_⟩
  obtain ⟨h1, h2⟩ := iterate_fragStep_const_le ht hC1 hN0 hp0 hp l
  split_ifs with hk
  · change (fragStep _ _ t)^[l] _ (L.isT j) ≤ _
    rw [hk]
    exact h2
  · change (fragStep _ _ t)^[l] _ (L.isT j) ≤ _
    rw [Bool.eq_false_iff.2 hk]
    exact h1

end MFKit

end HilbertMB
