/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryReaderColumns
import FTQCLean.FT.ExRec.HilbertMemoryVPrepOutput

/-!
# The good measurement rectangles of the compiler are correct

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Theorem 14.1 for the measurement exRecs (Definition 14.5, eq. (14.4); Definition 14.8,
eq. (14.23); Definition 10.15; Section 12.3). The gadget of a measurement location `measZ q` or
`measX q` of the compiler `QSpec.compile` measures the seven data qubits of the block `q`
transversally, re-prepares the block in `|0̄⟩` by the verified preparation, and applies the
transversal `X̄^o` for the Hamming decoding `o` of the seven outcomes. In decoded coordinates,
with at most one fault in the leading EC gadget, the gadget and the kept EC gadgets together,
every Kraus operator of the good rectangle acts on the inputs passing the leading-EC filter as
the projective measurement `|o⟩⟨o|` (resp. `|o⟩⟨o| H`) of the logical qubit times an operator on
the syndrome registers, and the outcome it reports is `o`.

## Main results

* `HilbertMB.MemTower.QSpec.colGad_isGaMB_at`: the multi-block GPP and GCP of seven transversal
  columns at any offset of a segment.
* `HilbertMB.MemTower.QSpec.card_stretchFaults_add`: the faults of adjacent stretches add up.
* `HilbertMB.MemTower.QSpec.measGad_decoded`: the measurement gadget in decoded coordinates
  (seven column measurements, the verified preparation, seven column Paulis `X^o`).
* `HilbertMB.MemTower.QSpec.rect_meas`: the good measurement rectangle in decoded coordinates.
* `HilbertMB.MemTower.QSpec.rectsOKAt_measZ`, `HilbertMB.MemTower.QSpec.rectsOKAt_measX`
  (**Theorem 14.1 for the measurement locations of the compiler**).

**Scope restriction (Theorem 14.1, measurement exRec):** the Steane code with `t = 1`, the
measurement gadget of `QSpec.compile` (transversal measurement, Hamming decoding in the noiseless
classical memory, verified re-preparation of `|0̄⟩` and `X̄^o`, then the EC gadget), block-local
CP faults seeing the selected gate; Theorem 14.1 is stated for general codes and gadgets.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder Pointwise

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

/-! ### One qubit -/

/-- The Pauli `X^o` after the projector on `|0⟩` outputs `|o⟩`. -/
theorem hZ_mul_pauliM_mul_hZ (o : F2) : hZ o * (pauliM o 0 * hZ 0) = pauliM o 0 * hZ 0 := by
  ext a b
  rcases f2_cases o with rfl | rfl <;> rcases f2_cases a with rfl | rfl <;>
    rcases f2_cases b with rfl | rfl <;>
    simp [hZ, pauliM, Matrix.mul_apply, Fintype.sum_eq_add_sum_compl (0 : F2)]

/-! ### The segment of a measurement -/

section Segment

variable {Q : Type}

/-- The locations `99, …, 105` of a measurement segment are the column Paulis `X^o`. -/
theorem segMeas_pauli (mk : Q × MQ → QK (Q × MQ)) (q : Q) (i : Fin 7) :
    segMeas mk q (99 + i.val) = .pauli (q, dq i) (fun m => (memDecQ m q, 0)) := by
  have h : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
  rw [segMeas, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left, h]

/-- The first seven locations of a measurement segment are the column measurements. -/
theorem segMeas_col (mk : Q × MQ → QK (Q × MQ)) (q : Q) (i : Fin 7) :
    segMeas mk q i.val = mk (q, dq i) := by
  have h : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
  rw [segMeas, ite_eq_left i.isLt, h]

/-- The locations of a measurement segment act on the block of the measured qubit. -/
theorem segMeas_supp [DecidableEq Q] {mk : Q × MQ → QK (Q × MQ)} (hmk : ∀ x, (mk x).supp = {x})
    (q : Q) (t : ℕ) : ∀ x ∈ (segMeas mk q t).supp, x.1 = q := by
  intro x hx
  unfold segMeas at hx
  split_ifs at hx
  · rw [hmk, mem_singleton] at hx
    rw [hx]
  · exact vK_supp q _ x hx
  · rw [show (QK.pauli (q, dq (fin7 (t - 99))) (fun m => (memDecQ m q, (0 : F2)))).supp =
      {(q, dq (fin7 (t - 99)))} from rfl, mem_singleton] at hx
    rw [hx]
  · exact ecK_supp q _ x hx

/-- A location writing no data slot of the block `q` leaves its decoded value unchanged. -/
theorem memDecQ_upd_of_wr [DecidableEq Q] {a : QK (Q × MQ)} {q : Q}
    (h : ∀ x ∈ a.wr, ∀ i, x ≠ (q, dq i)) (m : Q × MQ → F2) (o : a.op.O) :
    memDecQ (a.op.upd m o) q = memDecQ m q := by
  simp only [memDecQ]
  congr 1
  funext i
  exact QK.upd_apply_of_notMem a m o fun hx => h _ hx i rfl

end Segment

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

/-! ### Faults of adjacent stretches -/

/-- **The faults of adjacent stretches of a segment add up.** -/
theorem card_stretchFaults_add (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (s0 N M : ℕ) :
    (A.stretchFaults F' j s0 (N + M)).card =
      (A.stretchFaults F' j s0 N).card + (A.stretchFaults F' j (s0 + N) M).card := by
  simp only [stretchFaults, filtF, Finset.card_filter, Finset.sum_range_add, Nat.add_assoc]

/-! ### Transversal columns at any offset of a segment -/

/-- The faulty columns of the seven locations `s0, …, s0 + 6` of the segment of `j`. -/
noncomputable def colFAt (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (s0 : ℕ) :
    Finset (Fin 7) :=
  univ.filter fun i : Fin 7 => A.segLoc j (s0 + i.val) ∈ F'

/-- The faulty columns at the offset `s0` are as many as the faults of the stretch. -/
theorem card_colFAt (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (s0 : ℕ) :
    (A.colFAt F' j s0).card = (A.stretchFaults F' j s0 7).card := by
  rw [stretchFaults, filtF, colFAt, ← Finset.card_map Fin.valEmbedding]
  congr 1
  ext l
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
    Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.isLt, hi⟩
  · rintro ⟨hl, hF⟩
    exact ⟨⟨l, hl⟩, hF, rfl⟩

set_option synthInstance.maxSize 256 in
/-- **The multi-block GPP and GCP of seven transversal columns at any offset of a segment**
(Proposition 11.1 with Theorem 10.1, as `QSpec.colGad_isGaMB`): if the locations
`s0, …, s0 + 6` of the segment of `j` act, on the memories of an invariant `P`, on the columns
of the blocks `S` with the unitary column gates `V` implementing the logical gate `U`, every
Kraus operator of the path through them satisfies, in the code of the blocks with their
workspaces and environments, the multi-block GPP and GCP for `U` with as many faults as faulty
columns. -/
theorem colGad_isGaMB_at (e₀ : EM Eb) {j : Fin (n + 2)} (s0 : ℕ) (S : Finset Q)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (hV : ∀ i, (V i)ᴴ * V i = 1)
    {US : Matrix ({c // c ∈ S} → Fin 1 → F2) ({c // c ∈ S} → Fin 1 → F2) ℂ}
    (hU : QCode.transversalOp (X := fun _ : Fin 7 => F2) V *
      piKron (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) =
      piKron (fun _ : {c // c ∈ S} => DepthOne.sFrame.encoderMatrix DepthOne.sZero) * US)
    (hlen : s0 + 7 ≤ (A.kind j).len) (P : (Q × MQ → F2) → Prop)
    (hP : ∀ (y : Fin (A.nc + 2)), A.off j + s0 ≤ y.val → y.val < A.off j + s0 + 7 → ∀ m k, P m →
      P (A.compile.vnxt r.toViewRealization y m k))
    (hcol : ∀ (i : Fin 7) (m : Q × MQ → F2), P m →
      (A.compile.kind (A.segLoc j (s0 + i.val))).supp ⊆ S ×ˢ {dq i} ∧
      ∀ o, (A.compile.kind (A.segLoc j (s0 + i.val))).op.gate m o = liftI (colιM S i) (V i))
    (m : Q × MQ → F2) (hm : P m)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j + s0) 7)) :
    (cB Eb e₀).IsGaMB 1 S ((Matrix.placeOn (X := fun _ => Fin 1 → F2) S US).submatrix
        (eFQ Q) (eFQ Q))
      ((A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j + s0) 7) m p).submatrix
        (blkM Q Eb) (blkM Q Eb)) (A.stretchFaults F' j s0 7).card := by
  have hseg : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = A.off j + s0 + i.val →
      y = A.segLoc j (s0 + i.val) := fun i y hy =>
    Fin.ext (by rw [segLoc_val A (by omega), hy, Nat.add_assoc])
  have hle := A.off_add_len_le' j
  refine isGaMB_cB e₀ ?_ fun u u' => ?_
  · refine A.compile.isBlockLocal_pathOp r _ _ (fun y hy => ?_) m p
    rw [mem_finRng] at hy
    obtain ⟨i, hi⟩ : ∃ i : Fin 7, y.val = A.off j + s0 + i.val :=
      ⟨⟨y.val - (A.off j + s0), by omega⟩, by simp only; omega⟩
    intro x hx
    have h1 := (hcol i m hm).1
    rw [← hseg i y hi] at h1
    have h2 := h1 hx
    rw [mem_product] at h2
    exact mem_filter.2 ⟨mem_univ _, h2.1⟩
  · rw [← A.card_colFAt F' j s0]
    refine isGaMB_sCodeF (isGaMB_of_mem_span_partG S V hV hU (A.colFAt F' j s0)
      (A.dsl_cols r (A.off j + s0) S V (A.colFAt F' j s0) P hP (fun i y hy m' hm' k => ?_) 7
        le_rfl (by omega) _ rfl m p hm u u'))
    obtain ⟨hsupp, hgate⟩ := hcol i m' hm'
    rw [← hseg i y hy] at hsupp hgate
    refine ⟨Matrix.IsSupportedOn.mono (r.loc_local y m' k) hsupp, fun hi => ?_⟩
    have hF : y ∉ F' := fun h => hi (by
      rw [colFAt, mem_filter]
      exact ⟨mem_univ _, by rw [← hseg i y hy]; exact h⟩)
    obtain ⟨Aop, hAop, -⟩ := r.ideal y hF m'
    exact ⟨Aop k, (hAop k).trans (congrArg (· ⊗ₖ Aop k) (hgate _))⟩

/-! ### The measurement gadget in decoded coordinates -/

/-- The kind of a location of the segment of `j`, given by its position. -/
theorem kind_of_val {j : Fin (n + 2)} {y : Fin (A.nc + 2)} {t : ℕ} (ht : t < (A.kind j).len)
    (hy : y.val = A.off j + t) : A.compile.kind y = segOp (A.kind j) t := by
  rw [show y = A.segLoc j t from Fin.ext (by rw [segLoc_val A ht, hy]), kind_segLoc A ht]

set_option synthInstance.maxSize 256 in
/-- **The algebra of the measurement gadget** in decoded coordinates: the columns `NM` read the
logical input (`NM Φ_s = NM Φ_s (R ⊗ 1)`), the verified preparation `NV` outputs `|0⟩` passing
the filter `fV`, the column Paulis `NX` act as `X^o` on the inputs passing that filter, with
outputs passing the filter `fV + fX`. Then `NX NV NM Φ_s` outputs `|o⟩`, reads the input
through `R`, and its outputs pass every filter `f ≥ fV + fX`. -/
theorem meas_algebra (e₀ : EM Eb) {q : Q} {o : F2} {s fV fX f : ℕ} (hf : fV + fX ≤ f)
    {Rm : Matrix F2 F2 ℂ} {AX : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ}
    {NX NV NM : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ}
    (hR : NM * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
      NM * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
        (place1 q Rm ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)))
    (hV : (place1 q (hZ 0) ⊗ₖ place1 q ((cB Eb e₀).filt fV)) * NV = NV)
    (hX : NX * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt fV)) =
      place1 q (pauliM o 0) ⊗ₖ AX)
    (hPX : ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt (fV + fX))) *
        (NX * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt fV))) =
      NX * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt fV))) :
    (place1 q (hZ o) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) *
        (NX * NV * NM * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s))) =
      NX * NV * NM * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) ∧
    NX * NV * NM * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
        (place1 q Rm ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) =
      NX * NV * NM * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) ∧
    ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt f)) *
        (NX * NV * NM * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s))) =
      NX * NV * NM * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) := by
  have hsplit : place1 q (hZ 0) ⊗ₖ place1 q ((cB Eb e₀).filt fV) =
      ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt fV)) *
        (place1 q (hZ 0) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hFV : ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt fV)) * NV = NV := by
    conv_lhs => rw [← hV]
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, place1_mul,
      (cB Eb e₀).filt_mul_self, hV]
  have hXV : NX * NV = (place1 q (pauliM o 0 * hZ 0) ⊗ₖ AX) * NV := by
    conv_lhs => rw [← hV, hsplit]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hX, ← mul_kronecker_mul, place1_mul,
      Matrix.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hXV]
    simp only [← Matrix.mul_assoc]
    rw [← mul_kronecker_mul, place1_mul, hZ_mul_pauliM_mul_hZ, Matrix.one_mul]
  · simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc NM, ← hR]
  · have hFF : ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt f)) *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt (fV + fX))) =
        (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt (fV + fX)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, place1_mul, (cB Eb e₀).filt_mono _ _ hf]
    have hNX : ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt f)) *
        (NX * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt fV))) =
        NX * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt fV)) := by
      rw [← hPX, ← Matrix.mul_assoc, hFF]
    conv_lhs => rw [← hFV]
    rw [← Matrix.mul_assoc NX, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hNX,
      Matrix.mul_assoc NX, hFV]

set_option synthInstance.maxSize 256 in
/-- **The measurement gadget in decoded coordinates** (Theorem 14.1 for the measurement gadget,
Definition 14.8 eq. (14.23)): if the segment of `j` is the measurement segment of the block `q`
with column measurements `mk`, whose columns read the logical input through `R o` and whose
block-local rank-one operators are `K o`, every Kraus operator of the gadget acts on the inputs
passing the `s`-filter of `q` as `K o` times a syndrome operator, `o` the decoded outcome, with
outputs passing the filter `s + #faults`, when `s + #faults ≤ 1`. The locations of the gadget are
the seven columns, the verified preparation `LV` and the seven column Paulis. -/
theorem measGad_decoded (e₀ : EM Eb) {j : Fin (n + 2)} {q : Q} (mk : Q × MQ → QK (Q × MQ))
    (hmk : ∀ x, (mk x).supp = {x}) (hseg : segOp (A.kind j) = segMeas mk q)
    (hlen : 106 ≤ (A.kind j).len) (R K : F2 → Matrix F2 F2 ℂ)
    (hread : ∀ s, s + (A.stretchFaults F' j 0 7).card ≤ 1 → ∀ (m : Q × MQ → F2)
      (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) 7)),
      Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
          (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
        Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
          (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
          (place1 q (R (memDecQ (A.compile.pathNxt r.toViewRealization
            (finRng (A.nc + 2) (A.off j) 7) m p) q)) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)))
    (hrank : ∀ (o : F2) (M : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ),
      IsBlockLocal M {q} →
      (place1 q (hZ o) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) * M = M →
      M * (place1 q (R o) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) = M →
      ∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ, M = place1 q (K o) ⊗ₖ A0)
    {s : ℕ} (hs : s + (A.stretchFaults F' j 0 106).card ≤ 1) {LV : List (Fin (A.nc + 2))}
    (hLV : LV = finRng (A.nc + 2) (A.off j + 7) 92) (m : Q × MQ → F2)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) 7 ++
      (LV ++ finRng (A.nc + 2) (A.off j + 99) 7))) :
    (∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7 ++
        (LV ++ finRng (A.nc + 2) (A.off j + 99) 7)) m p * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
      place1 q (K (memDecQ (A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) (A.off j) 7 ++
        (LV ++ finRng (A.nc + 2) (A.off j + 99) 7)) m p) q)) ⊗ₖ A0) ∧
    ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt
        (s + (A.stretchFaults F' j 0 106).card))) *
      (Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7 ++
        (LV ++ finRng (A.nc + 2) (A.off j + 99) 7)) m p * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s))) =
      Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7 ++
        (LV ++ finRng (A.nc + 2) (A.off j + 99) 7)) m p * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) := by
  have hle := A.off_add_len_le' j
  have hkind : ∀ (y : Fin (A.nc + 2)) (t : ℕ), t < 106 → y.val = A.off j + t →
      A.compile.kind y = segMeas mk q t := fun y t ht hy => by
    rw [A.kind_of_val (by omega) hy, hseg]
  obtain ⟨pM, pR, hMR⟩ := A.compile.pathOp_append r.toViewRealization
    (finRng (A.nc + 2) (A.off j) 7)
    (LV ++ finRng (A.nc + 2) (A.off j + 99) 7) p
  obtain ⟨pV, pX, hVX⟩ := A.compile.pathOp_append r.toViewRealization
    LV (finRng (A.nc + 2) (A.off j + 99) 7) pR
  set m1 := A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m pM with hm1
  set m2 := A.compile.pathNxt r.toViewRealization LV m1 pV with hm2
  -- the decoded value of `q` is not changed after the columns
  have hm2o : memDecQ m2 q = memDecQ m1 q := by
    refine A.pathNxt_finRng_inv r (A.off j + 7) 92 (fun m' => memDecQ m' q = memDecQ m1 q)
      (fun y hy1 hy2 m' k hm' => ?_) 92 le_rfl (by omega) _ hLV m1 pV rfl
    have hk := hkind y (7 + (y.val - A.off j - 7)) (by omega) (by omega)
    rw [segMeas_v mk q (by omega)] at hk
    refine (memDecQ_upd_of_wr (fun x hx i he => ?_) m' _).trans hm'
    rw [hk] at hx
    exact (vK_wr q _ x hx).2 i (congrArg Prod.snd he)
  have hPX : ∀ (y : Fin (A.nc + 2)), A.off j + 99 ≤ y.val → y.val < A.off j + 99 + 7 →
      ∀ (m' : Q × MQ → F2) k, memDecQ m' q = memDecQ m1 q →
        memDecQ (A.compile.vnxt r.toViewRealization y m' k) q = memDecQ m1 q := by
    intro y hy1 hy2 m' k hm'
    have hk := hkind y (99 + (⟨y.val - A.off j - 99, by omega⟩ : Fin 7).val) (by simp only; omega)
      (by simp only; omega)
    rw [segMeas_pauli] at hk
    refine (memDecQ_upd_of_wr (fun x hx i _ => ?_) m' _).trans hm'
    rw [hk] at hx
    exact absurd hx (notMem_empty _)
  have hm3o : memDecQ (A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) (A.off j) 7 ++
        (LV ++ finRng (A.nc + 2) (A.off j + 99) 7)) m p) q =
      memDecQ m1 q := by
    rw [(hMR m).2, (hVX _).2]
    exact A.pathNxt_finRng_inv r (A.off j + 99) 7 (fun m' => memDecQ m' q = memDecQ m1 q) hPX 7
      le_rfl (by omega) _ rfl m2 pX hm2o
  -- the fault budget
  have e1 := A.card_stretchFaults_add F' j 0 7 99
  have e2 := A.card_stretchFaults_add F' j 7 92 7
  norm_num at e1 e2
  -- the three parts
  have hR := hread s (by omega) m pM
  have hV := A.vprep_decoded r e₀ j q 7 (by omega)
    (fun l hl => by rw [hseg]; exact segMeas_v mk q hl) (by omega) hLV m1 pV
  set c0 : {c // c ∈ ({q} : Finset Q)} := ⟨q, Finset.mem_singleton_self q⟩
  have hXg := A.colGad_isGaMB_at r e₀ (j := j) 99 {q}
    (fun _ => place1 c0 (pauliM (memDecQ m1 q) 0))
    (fun _ => unitary_place1 c0 (pauliM_unitary _ _)) (hU_single q _ _ (hU_pauliM _ 0))
    (by omega) (fun m' => memDecQ m' q = memDecQ m1 q) hPX (fun i m' hm' => ?_) m2 hm2o pX
  swap
  · have hk : A.compile.kind (A.segLoc j (99 + i.val)) =
        .pauli (q, dq i) (fun m => (memDecQ m q, 0)) := by
      rw [kind_segLoc A (by omega), hseg, segMeas_pauli]
    refine ⟨supp_col_single q i (by rw [hk]; rfl),
      gate_eq_of_kind' (a := .pauli (q, dq i) (fun m => (memDecQ m q, 0))) m' (fun o => ?_) _
        hk⟩
    change place1 (q, dq i) (pauliM (memDecQ m' q) 0) = _
    rw [hm', liftI_place1 (colιM_injective _ i)]
    rfl
  rw [placeOn_single, place1_submatrix_eFQ, pauliL_submatrix_eF] at hXg
  obtain ⟨⟨AX, hAX⟩, hPXf⟩ := gad_of_isGaMB e₀ hXg
    (fun _ => (A.stretchFaults F' j 7 92).card) (by rw [sum_singleton]; omega)
  have hPXq := hPXf q (mem_singleton_self q)
  rw [gFilt_singleton] at hAX hPXq
  rw [sum_singleton] at hPXq
  obtain ⟨hl, hr, hf⟩ := meas_algebra e₀ (f := s + (A.stretchFaults F' j 0 106).card)
    (by omega) hR hV hAX hPXq
  have hop : Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7 ++
        (LV ++ finRng (A.nc + 2) (A.off j + 99) 7)) m p * (Wd Q e₀)ᴴ =
      Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j + 99) 7) m2 pX *
          (Wd Q e₀)ᴴ *
        (Wd Q e₀ * A.compile.pathOp r.toViewRealization LV m1 pV * (Wd Q e₀)ᴴ) *
        (Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m pM *
          (Wd Q e₀)ᴴ) := by
    rw [(hMR m).1, (hVX _).1, Wd_conj_mul, Wd_conj_mul]
  have hBL : IsBlockLocal (Wd Q e₀ * A.compile.pathOp r.toViewRealization
      (finRng (A.nc + 2) (A.off j) 7 ++ (LV ++ finRng (A.nc + 2) (A.off j + 99) 7)) m p *
      (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s))) {q} := by
    refine (isBlockLocal_Wd_conj e₀ (A.compile.isBlockLocal_pathOp r _ _ (fun y hy => ?_) m
      p)).mul (isBlockLocal_kronecker (Matrix.isSupportedOn_one _) (isSupportedOn_place1 q _))
    have hy' : A.off j ≤ y.val ∧ y.val < A.off j + 106 := by
      simp only [List.mem_append, hLV, mem_finRng] at hy
      omega
    intro x hx
    change x ∈ (A.compile.kind y).supp at hx
    rw [hkind y (y.val - A.off j) (by omega) (by omega)] at hx
    exact mem_filter.2 ⟨mem_univ _, mem_singleton.2 (segMeas_supp hmk q _ x hx)⟩
  rw [hop] at hBL
  rw [hop, hm3o]
  exact ⟨hrank _ _ hBL hl hr, hf⟩

set_option synthInstance.maxSize 256 in
/-- **A good measurement rectangle in decoded coordinates** (Theorem 14.1 for the measurement
exRec, the chain (14.9)–(14.14) with `QSpec.rect_of_gad`): under the hypotheses of
`QSpec.measGad_decoded`, every Kraus operator of the decoded rectangle of a good measurement
location acts on the inputs passing the leading-EC filter as `K o` times a syndrome operator,
`o` the decoded outcome written by the rectangle. -/
theorem rect_meas (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {q : Q}
    (mk : Q × MQ → QK (Q × MQ)) (hmk : ∀ x, (mk x).supp = {x})
    (hseg : segOp (A.kind j) = segMeas mk q) (hblk : A.blk j = {q})
    (hg : gLen (A.kind j) = 106) (R K : F2 → Matrix F2 F2 ℂ)
    (hread : ∀ s, s + (A.stretchFaults F' j 0 7).card ≤ 1 → ∀ (m : Q × MQ → F2)
      (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) 7)),
      Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
          (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
        Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
          (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
          (place1 q (R (memDecQ (A.compile.pathNxt r.toViewRealization
            (finRng (A.nc + 2) (A.off j) 7) m p) q)) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)))
    (hrank : ∀ (o : F2) (M : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ),
      IsBlockLocal M {q} →
      (place1 q (hZ o) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) * M = M →
      M * (place1 q (R o) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) = M →
      ∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ, M = place1 q (K o) ⊗ₖ A0)
    (d : Q → F2) (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      (A.decRect e₀ r (A.procCut F')).op j d p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        place1 q (K (memDecQ (A.compile.pathNxt r.toViewRealization (A.rectL (A.procCut F') j)
          (canon d) p) q)) ⊗ₖ A' := by
  obtain ⟨p1, hnxt, hcomp⟩ := A.rect_of_gad e₀ r hj d p
  obtain ⟨LV, hLV, p1', hp1'⟩ : ∃ LV : List (Fin (A.nc + 2)),
      LV = finRng (A.nc + 2) (A.off j + 7) 92 ∧ ∃ p1' : A.compile.PathIdx r.toViewRealization
        (finRng (A.nc + 2) (A.off j) 7 ++ (LV ++ finRng (A.nc + 2) (A.off j + 99) 7)),
        ∀ m : Q × MQ → F2, A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) m p1 =
          A.compile.pathOp r.toViewRealization _ m p1' ∧
          A.compile.pathNxt r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) m p1 =
          A.compile.pathNxt r.toViewRealization _ m p1' :=
    ⟨_, rfl, A.compile.pathOp_transport r.toViewRealization (by
      rw [hg, show (106 : ℕ) = 7 + (92 + 7) from rfl, finRng_add, finRng_add, Nat.add_assoc])
      p1⟩
  have hbud := A.budget_gad F' hj
  rw [hblk, sum_singleton, hg] at hbud
  have hlen : 106 ≤ (A.kind j).len := hg ▸ gLen_le (A.kind j)
  obtain ⟨⟨A0, hA0⟩, hgpp⟩ := A.measGad_decoded r e₀ mk hmk hseg hlen R K hread hrank hbud hLV
    (canon d) p1'
  have ho : memDecQ (A.compile.pathNxt r.toViewRealization (A.rectL (A.procCut F') j)
      (canon d) p) q = memDecQ (A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2)
        (A.off j) 7 ++ (LV ++ finRng (A.nc + 2) (A.off j + 99) 7)) (canon d) p1') q := by
    simp only [memDecQ]
    congr 1
    funext i
    rw [hnxt, (hp1' _).2]
  refine hcomp (place1 q (K (memDecQ (A.compile.pathNxt r.toViewRealization
    (A.rectL (A.procCut F') j) (canon d) p) q))) A0 ?_ ?_
  · rw [(hp1' (canon d)).1, hblk, gFilt_singleton, ho]
    exact hA0
  · rw [(hp1' (canon d)).1, hblk, hg, sum_singleton, gFilt_singleton]
    intro b hb
    rw [mem_singleton.1 hb]
    exact hgpp

/-- The length of the segment of a measurement exceeds its gadget. -/
theorem len_meas {j : Fin (n + 2)} {q : Q}
    (hq : A.kind j = .measZ q ∨ A.kind j = .measX q) : 106 ≤ (A.kind j).len := by
  rcases hq with h | h <;> rw [h] <;> simp [QK.len]

set_option synthInstance.maxSize 256 in
/-- **Theorem 14.1 for the `Z`-measurement locations of the compiler** (Definition 14.5,
eq. (14.4); Definition 14.8, eq. (14.23); Section 12.3): for every realization of the compiled
circuit with block-local CP faults seeing the selected gate, every Kraus operator of the decoded
rectangle of a good `Z`-measurement location of the block `q` acts on the inputs passing the
leading-EC filter as the projector `|o⟩⟨o|` on the logical qubit of `q` times a syndrome
operator, `o` the outcome the rectangle reports.

**Scope restriction (Theorem 14.1, measurement exRec):** as the module docstring. -/
theorem rectsOKAt_measZ (j : Fin (n + 2)) (hk : ∃ q, A.kind j = .measZ q) : A.RectsOKAt j := by
  obtain ⟨q, hq⟩ := hk
  have hlen := A.len_meas (Or.inl hq)
  refine A.rectsOKAt_of j fun Eb _ _ e₀ F' r hj => ⟨(A.decRect e₀ r (A.procCut F')).lab j,
    fun _ _ => rfl, fun d p => ?_⟩
  have hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) = .measZ (q, dq i) := fun i => by
    rw [kind_segLoc A (by omega), hq, segOp_measZ, segMeas_col]
  obtain ⟨A', hA'⟩ := A.rect_meas r e₀ hj QK.measZ (fun _ => rfl) (by rw [hq]; rfl)
    (by rw [blk, hq]; rfl) (by rw [hq]; rfl) hZ hZ
    (fun s hs m p => A.readCols_measZ r e₀ (by omega) hkind hs m p)
    (fun o M hM hl hr => by
      obtain ⟨A0, h⟩ := eq_single_kronecker_of_proj hM hl hr
      exact ⟨A0, by rw [h, hZ_eq_single]⟩) d p
  refine ⟨A', hA'.trans (congrArg (· ⊗ₖ A') ?_)⟩
  rw [A.memDecQ_pathNxt_rect (A.procCut F') r.toViewRealization j (canon d) p, memDecQ_canon]
  exact (gate_measZ_eq _ hq d _).symm

set_option synthInstance.maxSize 256 in
/-- **Theorem 14.1 for the `X`-measurement locations of the compiler** (Definition 14.5,
eq. (14.4); Definition 14.8, eq. (14.23); Section 12.3): as `rectsOKAt_measZ`, every Kraus
operator of the decoded rectangle of a good `X`-measurement location of the block `q` acts on the
inputs passing the leading-EC filter as `|o⟩⟨o| H` on the logical qubit of `q` times a syndrome
operator, `o` the outcome the rectangle reports.

**Scope restriction (Theorem 14.1, measurement exRec):** as the module docstring. -/
theorem rectsOKAt_measX (j : Fin (n + 2)) (hk : ∃ q, A.kind j = .measX q) : A.RectsOKAt j := by
  obtain ⟨q, hq⟩ := hk
  have hlen := A.len_meas (Or.inr hq)
  refine A.rectsOKAt_of j fun Eb _ _ e₀ F' r hj => ⟨(A.decRect e₀ r (A.procCut F')).lab j,
    fun _ _ => rfl, fun d p => ?_⟩
  have hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) = .measX (q, dq i) := fun i => by
    rw [kind_segLoc A (by omega), hq, segOp_measX, segMeas_col]
  obtain ⟨A', hA'⟩ := A.rect_meas r e₀ hj QK.measX (fun _ => rfl) (by rw [hq]; rfl)
    (by rw [blk, hq]; rfl) (by rw [hq]; rfl) (fun o => hadM * hZ o * hadM)
    (fun o => hZ o * hadM) (fun s hs m p => A.readCols_measX r e₀ (by omega) hkind hs m p)
    (fun o M hM hl hr => by
      obtain ⟨A0, h⟩ := eq_single_mul_hadM_kronecker_of_proj hM hl hr
      exact ⟨A0, by rw [h, hZ_eq_single]⟩) d p
  refine ⟨A', hA'.trans (congrArg (· ⊗ₖ A') ?_)⟩
  rw [A.memDecQ_pathNxt_rect (A.procCut F') r.toViewRealization j (canon d) p, memDecQ_canon]
  exact (gate_measX_eq _ hq d _).symm

end QSpec

end MemTower

end HilbertMB
