/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

/-!
# Lemma 15.7: a classical frame of `E` as the binary frame of Pauli faults of `E`

Readings of the \*-decoder that agree with a classical frame of `E` outside the locations `B`
(`QHam.ReadOK`) are the decoded configuration and the sign bits of the binary frame of a
pattern of Pauli faults of `E`: trivial outside `B` and on the qubits of the location at every
location.

Outside `B` the classical fault is a gauge fault (Section 14.4.2), and the Pauli fault is
trivial at the location: `Z` (`X` in the basis `X`) after a preparation, and the same Pauli
operator on both sides of a measurement in its basis, chosen so that the sign bit of the
measurement is the gauge bit. In `B` the Pauli fault on the qubits of the location sets the
flip and the sign bit of the cell and the bits of the qubits after it at will; at the last
location of a qubit, to the readings of its data block.

## Main statements

* `QHam.exists_good_step`: a trivial Pauli fault realizes a gauge fault at one location.
* `QHam.exists_bad_step`: a Pauli fault on the qubits of a location realizes any step.
* `QHam.exists_gfr_of_readOK`: the readings are those of the binary frame of a pattern.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- The bits of the two pictures of a classical frame as the `X` and `Z` bits of a binary
frame. -/
def bfv {Q L : Type} (s : PSt Q L × PSt Q L) : (Q → F2) × (Q → F2) :=
  (fun q => bf (s.1.v q), fun q => bf (s.2.v q))

/-- The Boolean of the element of `F2` of a bit is the bit. -/
theorem boolOf_bf_eq (b : Bool) : boolOf (bf b) = b := by
  cases b <;> rfl

section Aux

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

/-- **The Pauli operator of the basis is trivial after a preparation**: `Z` after a preparation
in the basis `Z`, `X` after a preparation in the basis `X`, to any power `c`. -/
theorem sigma_mul_prep (β h p d : Bool) (q : Q) (c m : Bool) :
    pmat (if β then Pi.single q (bf c) else 0) (if β then 0 else Pi.single q (bf c)) *
      skraus β h p d (.prep q) 0 m = skraus β h p d (.prep q) 0 m := by
  cases c
  · have e : pmat (if β then Pi.single q (bf false) else 0)
        (if β then 0 else Pi.single q (bf false)) = (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
      cases β <;> simp [pmat_zero_zero]
    rw [e, Matrix.one_mul]
  · rw [congrFun (skraus_prep β h p d q) m]
    cases β
    · exact meas_mul_pkr (pmatZ_mul_self q) (xq_mul_zq q) m
    · exact meas_mul_pkr (pmatX_mul_self q) (zq_mul_xq q) m

/-- **The Pauli operator of the basis passes through a measurement**: `Z` (`X`) to any power `c`
on both sides of a measurement in the basis `Z` (`X`) leaves the measurement unchanged. -/
theorem sigma_mul_meas_mul_sigma (β h p d : Bool) (q : Q) (c m : Bool) :
    pmat (if β then Pi.single q (bf c) else 0) (if β then 0 else Pi.single q (bf c)) *
        skraus β h p d (.meas q) 0 m *
      pmat (if β then Pi.single q (bf c) else 0) (if β then 0 else Pi.single q (bf c)) =
      skraus β h p d (.meas q) 0 m := by
  cases c
  · have e : pmat (if β then Pi.single q (bf false) else 0)
        (if β then 0 else Pi.single q (bf false)) = (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
      cases β <;> simp [pmat_zero_zero]
    rw [e, Matrix.one_mul, Matrix.mul_one]
  · rw [congrFun (skraus_meas β h p d q) m]
    have e : pmat (if β then Pi.single q (bf true) else 0)
        (if β then 0 else Pi.single q (bf true)) = Pauli.toMatrix (sq (!β) q) := by
      cases β <;> rfl
    rw [e, mul_prj_self (sq_mul_self _ q), Matrix.smul_mul, prj_mul_self (sq_mul_self _ q),
      smul_smul, sg_mul_self, one_smul]

end Aux

/-- **A gauge fault is realized by a trivial Pauli fault** (Section 14.4.2): at a location with
the classical gauge fault of bit `b`, a Pauli fault on its qubits, trivial at the location,
moves the binary frame of the classical frame `s` to that of the classical frame after the
location; the flip of the cell of a preparation or a measurement is the bit of the classical
frame in the picture of its basis, the sign bit of a preparation the bit in the other picture,
and the sign bit of a measurement the gauge bit. -/
theorem exists_good_step {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]
    (β h p d : Bool) (l : L) (op : Op Q) (b : Bool) (s : PSt Q L × PSt Q L) :
    ∃ g : GFault Q, IsTrivF (fun m => skraus β h p d op 0 m) g ∧
      g.xb ∈ supF (opSupp op) ∧ g.zb ∈ supF (opSupp op) ∧ g.xa ∈ supF (opSupp op) ∧
      g.za ∈ supF (opSupp op) ∧
      (gStep β h p op g (bfv s)).1 = bfv (fstepS β h p l op (gaugeF β op b) s) ∧
      (∀ q, op = Op.prep q →
        (gStep β h p op g (bfv s)).2.1 = (if β then s.2.v q else s.1.v q) ∧
          (gStep β h p op g (bfv s)).2.2 = (if β then s.1.v q else s.2.v q)) ∧
      (∀ q, op = Op.meas q →
        (gStep β h p op g (bfv s)).2.1 = (if β then s.2.v q else s.1.v q) ∧
          (gStep β h p op g (bfv s)).2.2 = b) ∧
      (isPM op = false →
        (gStep β h p op g (bfv s)).2.1 = false ∧ (gStep β h p op g (bfv s)).2.2 = false) := by
  have hs : ∀ (β' : Bool) (q : Q) (c : Bool),
      (if β' then Pi.single q (bf c) else 0 : Q → F2) ∈ supF {q} := fun β' q c => by
    cases β'
    · exact zero_mem_supF _
    · exact single_mem_supF q _ (Finset.mem_singleton_self q)
  have hs' : ∀ (β' : Bool) (q : Q) (c : Bool),
      (if β' then 0 else Pi.single q (bf c) : Q → F2) ∈ supF {q} := fun β' q c => by
    cases β'
    · exact single_mem_supF q _ (Finset.mem_singleton_self q)
    · exact zero_mem_supF _
  have h1 : IsTrivF (fun m => skraus β h p d op 0 m) (GFault.one Q) :=
    ⟨1, one_ne_zero, fun m => by
      simp only [gSand, GFault.one, pmat_zero_zero, Matrix.one_mul, Matrix.mul_one,
        QCoh.bool_add_false, one_smul]⟩
  cases op with
  | prep q =>
    refine ⟨⟨0, 0, if β then Pi.single q (bf b) else 0, if β then 0 else Pi.single q (bf b),
      false⟩, ⟨1, one_ne_zero, fun m => ?_⟩, zero_mem_supF _, zero_mem_supF _, hs β q b,
      hs' β q b, ?_, ?_, ?_, ?_⟩
    · simp only [gSand, pmat_zero_zero, Matrix.mul_one, QCoh.bool_add_false, one_smul]
      exact sigma_mul_prep β h p d q b m
    · cases β
      · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> by_cases hj : j = q <;>
          simp [gStep, bfv, fstepS, HTower.fstep, pstep, step, gaugeF, isPM, hj]
      · refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;> by_cases hj : j = q <;>
          simp [gStep, bfv, fstepS, HTower.fstep, pstep, step, gaugeF, isPM, hj]
    · rintro q' ⟨⟩
      cases β <;> simp [gStep, bfv, boolOf_bf_eq]
    · rintro q' ⟨⟩
    · intro h'
      cases h'
  | meas q =>
    let t : Bool := b + if β then s.1.v q else s.2.v q
    have ht : b = (if β then s.1.v q else s.2.v q) + t := by
      simp only [t]
      cases b <;> cases (if β then s.1.v q else s.2.v q) <;> rfl
    refine ⟨⟨if β then Pi.single q (bf t) else 0, if β then 0 else Pi.single q (bf t),
      if β then Pi.single q (bf t) else 0, if β then 0 else Pi.single q (bf t), false⟩,
      ⟨1, one_ne_zero, fun m => ?_⟩, hs β q t, hs' β q t, hs β q t, hs' β q t, ?_, ?_, ?_, ?_⟩
    · simp only [gSand, QCoh.bool_add_false, one_smul]
      exact sigma_mul_meas_mul_sigma β h p d q t m
    · have ht' : bf t = bf ((if β then s.1.v q else s.2.v q) + b) := by
        rw [add_comm]
      cases β <;> refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        by_cases hj : j = q <;>
        simp [gStep, bfv, fstepS, HTower.fstep, pstep, step, gaugeF, isPM, hj, ht']
    · rintro q' ⟨⟩
    · rintro q' ⟨⟩
      rw [ht]
      cases β <;> simp [gStep, bfv, ← bf_add, boolOf_bf_eq]
    · intro h'
      cases h'
  | cnot a c hac =>
    refine ⟨GFault.one Q, h1, zero_mem_supF _, zero_mem_supF _, zero_mem_supF _, zero_mem_supF _,
      ?_, ?_, ?_, ?_⟩
    · cases β <;> refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        (rcases eq_or_ne j a with rfl | hj
         · simp [gStep, GFault.one, cxz, bfv, fstepS, HTower.fstep, pstep, step, gaugeF, isPM, hac,
             bf_add]
         · rcases eq_or_ne j c with rfl | hj' <;>
             simp [gStep, GFault.one, cxz, bfv, fstepS, HTower.fstep, pstep, step, gaugeF, isPM,
               *, bf_add])
    · rintro q' ⟨⟩
    · rintro q' ⟨⟩
    · exact fun _ => ⟨rfl, rfl⟩
  | wait q =>
    refine ⟨GFault.one Q, h1, zero_mem_supF _, zero_mem_supF _, zero_mem_supF _, zero_mem_supF _,
      ?_, ?_, ?_, ?_⟩
    · cases p <;> cases h <;> refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
        by_cases hj : j = q <;>
        simp [gStep, GFault.one, sxz, hxz, bfv, fstepS, HTower.fstep, pstep, step, gaugeF, isPM, hj,
          bf_add]
    · rintro q' ⟨⟩
    · rintro q' ⟨⟩
    · exact fun _ => ⟨rfl, rfl⟩

section Off

variable {Q L : Type} [DecidableEq Q]

/-- The step of an ideal location leaves the bits off its qubits. -/
theorem iStep_off (β h p : Bool) (op : Op Q) (w : (Q → F2) × (Q → F2)) {j : Q}
    (hj : j ∉ opSupp op) :
    (iStep β h p op w).1.1 j = w.1 j ∧ (iStep β h p op w).1.2 j = w.2 j := by
  cases op with
  | prep q =>
    simp only [opSupp, Finset.mem_singleton] at hj
    simp [iStep, hj]
  | meas q =>
    simp only [opSupp, Finset.mem_singleton] at hj
    cases β <;> simp [iStep, hj]
  | cnot a c hac =>
    simp only [opSupp, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    cases β <;> simp [iStep, cxz, hj]
  | wait q =>
    simp only [opSupp, Finset.mem_singleton] at hj
    cases p <;> cases h <;> simp [iStep, sxz, hxz, hj]

variable [DecidableEq L]

/-- The step of a classical frame at a location leaves the bits off its qubits. -/
theorem fstepS_v_off (β h p : Bool) (l : L) (op : Op Q) (f : Fault) (s : PSt Q L × PSt Q L)
    {j : Q} (hj : j ∉ op.supp) :
    (fstepS β h p l op f s).1.v j = s.1.v j ∧ (fstepS β h p l op f s).2.v j = s.2.v j := by
  cases op with
  | prep q =>
    simp only [Op.supp, List.mem_singleton] at hj
    cases β <;> simp [fstepS, HTower.fstep, pstep, step, hj]
  | meas q =>
    simp only [Op.supp, List.mem_singleton] at hj
    cases β <;> simp [fstepS, HTower.fstep, pstep, step, hj]
  | cnot a c hac =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hj
    cases β <;> simp [fstepS, HTower.fstep, pstep, step, hj]
  | wait q =>
    simp only [Op.supp, List.mem_singleton] at hj
    cases p <;> cases h <;> simp [fstepS, HTower.fstep, pstep, step, hj]

/-- The bits of the qubits of a location after it depend only on the bits of these qubits
before it. -/
theorem fstepS_v_congr (β h p : Bool) (l : L) (op : Op Q) (f : Fault)
    {s s' : PSt Q L × PSt Q L}
    (hs : ∀ q ∈ op.supp, s.1.v q = s'.1.v q ∧ s.2.v q = s'.2.v q) {j : Q} (hj : j ∈ op.supp) :
    (fstepS β h p l op f s).1.v j = (fstepS β h p l op f s').1.v j ∧
      (fstepS β h p l op f s).2.v j = (fstepS β h p l op f s').2.v j := by
  cases op with
  | prep q =>
    obtain rfl := List.mem_singleton.mp hj
    cases β <;> simp [fstepS, HTower.fstep, pstep, step]
  | meas q =>
    obtain rfl := List.mem_singleton.mp hj
    obtain ⟨h1, h2⟩ := hs j hj
    cases β <;> simp [fstepS, HTower.fstep, pstep, step, h1, h2]
  | cnot a c hac =>
    obtain ⟨h1, h2⟩ := hs a (by simp [Op.supp])
    obtain ⟨h3, h4⟩ := hs c (by simp [Op.supp])
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;>
      cases β <;> simp [fstepS, HTower.fstep, pstep, step, h1, h2, h3, h4, hac]
  | wait q =>
    obtain rfl := List.mem_singleton.mp hj
    obtain ⟨h1, h2⟩ := hs j hj
    cases p <;> cases h <;> simp [fstepS, HTower.fstep, pstep, step, h1, h2]

end Off

/-- **The Pauli operator after a location and the flip of its cell are free**: if a Pauli
operator before the location, on its qubits, gives the sign bit `a`, then some fault on the
qubits of the location with this operator before gives any flip and any bits after it that agree
off its qubits with those before. -/
theorem exists_step_of_before {Q : Type} [Fintype Q] [DecidableEq Q] (β h p : Bool) (op : Op Q)
    (w w' : (Q → F2) × (Q → F2)) (c a : Bool)
    (hw : ∀ q, q ∉ opSupp op → w'.1 q = w.1 q ∧ w'.2 q = w.2 q) {x z : Q → F2}
    (hx : x ∈ supF (opSupp op)) (hz : z ∈ supF (opSupp op))
    (ha : (iStep β h p op (w.1 + x, w.2 + z)).2.2 = a) :
    ∃ g : GFault Q, g.xb ∈ supF (opSupp op) ∧ g.zb ∈ supF (opSupp op) ∧
      g.xa ∈ supF (opSupp op) ∧ g.za ∈ supF (opSupp op) ∧ gStep β h p op g w = (w', c, a) := by
  set r := iStep β h p op (w.1 + x, w.2 + z) with hr
  refine ⟨⟨x, z, r.1.1 + w'.1, r.1.2 + w'.2, xor r.2.1 c⟩, hx, hz, mem_supF.mpr fun q hq => ?_,
    mem_supF.mpr fun q hq => ?_, ?_⟩
  · have e : r.1.1 q = w.1 q + x q := (iStep_off β h p op (w.1 + x, w.2 + z) hq).1
    change r.1.1 q + w'.1 q = 0
    rw [e, (hw q hq).1, mem_supF.mp hx q hq, add_zero, F2.add_self]
  · have e : r.1.2 q = w.2 q + z q := (iStep_off β h p op (w.1 + x, w.2 + z) hq).2
    change r.1.2 q + w'.2 q = 0
    rw [e, (hw q hq).2, mem_supF.mp hz q hq, add_zero, F2.add_self]
  · rw [gStep_eq]
    dsimp only
    rw [← hr, ← add_assoc, ← add_assoc, F2.vec_add_self, F2.vec_add_self, zero_add, zero_add, ha,
      ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

/-- **A Pauli fault on the qubits of a location realizes any step**: any flip, any sign bit of a
preparation or a measurement, and any bits after the location that agree off its qubits with
those of the step without fault. -/
theorem exists_bad_step {Q : Type} [Fintype Q] [DecidableEq Q] (β h p : Bool) (op : Op Q)
    (w w' : (Q → F2) × (Q → F2)) (c a : Bool)
    (hw : ∀ q, q ∉ opSupp op → w'.1 q = (gStep β h p op (GFault.one Q) w).1.1 q ∧
      w'.2 q = (gStep β h p op (GFault.one Q) w).1.2 q)
    (ha : isPM op = false → a = false) :
    ∃ g : GFault Q, g.xb ∈ supF (opSupp op) ∧ g.zb ∈ supF (opSupp op) ∧
      g.xa ∈ supF (opSupp op) ∧ g.za ∈ supF (opSupp op) ∧ gStep β h p op g w = (w', c, a) := by
  have hw' : ∀ q, q ∉ opSupp op → w'.1 q = w.1 q ∧ w'.2 q = w.2 q := fun q hq => by
    obtain ⟨h1, h2⟩ := hw q hq
    obtain ⟨h3, h4⟩ := iStep_off β h p op (w.1 + 0, w.2 + 0) hq
    rw [gStep_eq] at h1 h2
    simp only [GFault.one, Pi.add_apply, Pi.zero_apply, add_zero] at h1 h2 h3 h4
    exact ⟨h1.trans h3, h2.trans h4⟩
  have hb : ∀ u : F2, boolOf (u + (u + bf a)) = a := fun u => by
    rw [← add_assoc, F2.add_self, zero_add, boolOf_bf_eq]
  have hq : ∀ (q : Q) (u : F2), (Pi.single q u : Q → F2) ∈ supF {q} := fun q u =>
    single_mem_supF q u (Finset.mem_singleton_self q)
  cases op with
  | prep q =>
    cases β
    · exact exists_step_of_before _ h p _ w w' c a hw' (zero_mem_supF _) (hq q (w.2 q + bf a))
        (by simpa [iStep] using hb (w.2 q))
    · exact exists_step_of_before _ h p _ w w' c a hw' (hq q (w.1 q + bf a)) (zero_mem_supF _)
        (by simpa [iStep] using hb (w.1 q))
  | meas q =>
    cases β
    · exact exists_step_of_before _ h p _ w w' c a hw' (zero_mem_supF _) (hq q (w.2 q + bf a))
        (by simpa [iStep] using hb (w.2 q))
    · exact exists_step_of_before _ h p _ w w' c a hw' (hq q (w.1 q + bf a)) (zero_mem_supF _)
        (by simpa [iStep] using hb (w.1 q))
  | cnot x y hxy =>
    exact exists_step_of_before β h p _ w w' c a hw' (zero_mem_supF _) (zero_mem_supF _)
      (ha rfl).symm
  | wait q =>
    exact exists_step_of_before β h p _ w w' c a hw' (zero_mem_supF _) (zero_mem_supF _)
      (ha rfl).symm

-- SKEL unit=g15.ld_merge size=L route=G' along E.prog: exists_good_step off B, exists_bad_step in B
/-- **The readings are those of the binary frame of a pattern of Pauli faults of `E`**:
readings that agree with a classical frame of `E` outside the locations `B` are the decoded
configuration and the sign bits of the binary frame of a pattern of Pauli faults of `E`,
trivial at the locations outside `B` and on the qubits of the location at every location.
Every location of `E`, waits included, acts on prepared qubits (`hW`). -/
theorem exists_gfr_of_readOK (E : STower.Circuit Out) (hW : PrepFirstS ∅ E.prog)
    {B : Finset E.L} {D S : {l : E.L // IsLive E l} ⊕ E.Q → Bool} {G : E.L → Fault}
    (h : ReadOK E B D S G) :
    ∃ G' : E.L → GFault E.Q,
      (∀ x ∈ E.prog, (x.1 ∉ B → IsTrivF (idealK E x) (G' x.1)) ∧
        (G' x.1).xb ∈ supF (opSupp x.2) ∧ (G' x.1).zb ∈ supF (opSupp x.2) ∧
        (G' x.1).xa ∈ supF (opSupp x.2) ∧ (G' x.1).za ∈ supF (opSupp x.2)) ∧
      (gfr E G').sh 0 = (fun l => if h : IsLive E l then D (.inl ⟨l, h⟩) else false,
        fun q => if D (.inr q) then 1 else 0) ∧
      ∀ i, (gfr E G').sBit (live := IsLive E) i = S i := by
  sorry

end QHam
