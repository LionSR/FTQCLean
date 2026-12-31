/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157DevRead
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

The auxiliary statements are in the namespace `QHam.DevMerge`; there `readFr` is the classical
frame of `E` at a cut of its program with the readings of the data blocks at the qubits whose
last location is before the cut and in `B`. It starts trivial and ends with the readings, and
every location moves it by a step of the binary frame.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### One location -/

/-- The bits of the two pictures of a classical frame as the `X` and `Z` bits of a binary
frame. -/
def bfv {Q L : Type} (s : PSt Q L × PSt Q L) : (Q → F2) × (Q → F2) :=
  (fun q => F2.ofBool (s.1.v q), fun q => F2.ofBool (s.2.v q))

namespace DevMerge

/-- The Boolean of the element of `F2` of a bit is the bit. -/
theorem boolOf_bf_eq (b : Bool) : boolOf (F2.ofBool b) = b := by
  cases b <;> rfl

section Aux

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [DecidableEq L]

/-- **The Pauli operator of the basis is trivial after a preparation**: `Z` after a preparation
in the basis `Z`, `X` after a preparation in the basis `X`, to any power `c`. -/
theorem sigma_mul_prep (β h p d : Bool) (q : Q) (c m : Bool) :
    pmat (if β then Pi.single q (F2.ofBool c) else 0) (if β then 0 else Pi.single q (F2.ofBool c)) *
      skraus β h p d (.prep q) 0 m = skraus β h p d (.prep q) 0 m := by
  cases c
  · have e : pmat (if β then Pi.single q (F2.ofBool false) else 0)
        (if β then 0 else Pi.single q (F2.ofBool false)) = (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
      cases β <;> simp [pmat_zero_zero]
    rw [e, Matrix.one_mul]
  · rw [congrFun (skraus_prep β h p d q) m]
    cases β
    · exact meas_mul_pkr (pmatZ_mul_self q) (xq_mul_zq q) m
    · exact meas_mul_pkr (pmatX_mul_self q) (zq_mul_xq q) m

/-- **The Pauli operator of the basis passes through a measurement**: `Z` (`X`) to any power `c`
on both sides of a measurement in the basis `Z` (`X`) leaves the measurement unchanged. -/
theorem sigma_mul_meas_mul_sigma (β h p d : Bool) (q : Q) (c m : Bool) :
    pmat (if β then Pi.single q (F2.ofBool c) else 0) (if β then 0 else Pi.single q (F2.ofBool c)) *
        skraus β h p d (.meas q) 0 m *
      pmat (if β then Pi.single q (F2.ofBool c) else 0) (if β then 0 else Pi.single q (F2.ofBool c))
        =
      skraus β h p d (.meas q) 0 m := by
  cases c
  · have e : pmat (if β then Pi.single q (F2.ofBool false) else 0)
        (if β then 0 else Pi.single q (F2.ofBool false)) = (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
      cases β <;> simp [pmat_zero_zero]
    rw [e, Matrix.one_mul, Matrix.mul_one]
  · rw [congrFun (skraus_meas β h p d q) m]
    have e : pmat (if β then Pi.single q (F2.ofBool true) else 0)
        (if β then 0 else Pi.single q (F2.ofBool true)) = Pauli.toMatrix (sq (!β) q) := by
      cases β <;> rfl
    rw [e, mul_prj_self (sq_mul_self _ q), Matrix.smul_mul, prj_mul_self (sq_mul_self _ q),
      smul_smul, F2.sign_mul_self, one_smul]

end Aux

end DevMerge

open DevMerge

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
      (if β' then Pi.single q (F2.ofBool c) else 0 : Q → F2) ∈ supF {q} := fun β' q c => by
    cases β'
    · exact zero_mem_supF _
    · exact single_mem_supF q _ (Finset.mem_singleton_self q)
  have hs' : ∀ (β' : Bool) (q : Q) (c : Bool),
      (if β' then 0 else Pi.single q (F2.ofBool c) : Q → F2) ∈ supF {q} := fun β' q c => by
    cases β'
    · exact single_mem_supF q _ (Finset.mem_singleton_self q)
    · exact zero_mem_supF _
  have h1 : IsTrivF (fun m => skraus β h p d op 0 m) (GFault.one Q) :=
    ⟨1, one_ne_zero, fun m => by
      simp only [gSand, GFault.one, pmat_zero_zero, Matrix.one_mul, Matrix.mul_one,
        QCoh.bool_add_false, one_smul]⟩
  cases op with
  | prep q =>
    refine ⟨⟨0, 0, if β then Pi.single q (F2.ofBool b) else 0,
      if β then 0 else Pi.single q (F2.ofBool b),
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
    refine ⟨⟨if β then Pi.single q (F2.ofBool t) else 0, if β then 0 else Pi.single q (F2.ofBool t),
      if β then Pi.single q (F2.ofBool t) else 0, if β then 0 else Pi.single q (F2.ofBool t),
        false⟩,
      ⟨1, one_ne_zero, fun m => ?_⟩, hs β q t, hs' β q t, hs β q t, hs' β q t, ?_, ?_, ?_, ?_⟩
    · simp only [gSand, QCoh.bool_add_false, one_smul]
      exact sigma_mul_meas_mul_sigma β h p d q t m
    · have ht' : F2.ofBool t = F2.ofBool ((if β then s.1.v q else s.2.v q) + b) := by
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

namespace DevMerge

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

end DevMerge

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
  have hb : ∀ u : F2, boolOf (u + (u + F2.ofBool a)) = a := fun u => by
    rw [← add_assoc, F2.add_self, zero_add, boolOf_bf_eq]
  have hq : ∀ (q : Q) (u : F2), (Pi.single q u : Q → F2) ∈ supF {q} := fun q u =>
    single_mem_supF q u (Finset.mem_singleton_self q)
  cases op with
  | prep q =>
    cases β
    · exact exists_step_of_before _ h p _ w w' c a hw' (zero_mem_supF _) (hq q (w.2 q + F2.ofBool
        a))
        (by simpa [iStep] using hb (w.2 q))
    · exact exists_step_of_before _ h p _ w w' c a hw' (hq q (w.1 q + F2.ofBool a)) (zero_mem_supF
        _)
        (by simpa [iStep] using hb (w.1 q))
  | meas q =>
    cases β
    · exact exists_step_of_before _ h p _ w w' c a hw' (zero_mem_supF _) (hq q (w.2 q + F2.ofBool
        a))
        (by simpa [iStep] using hb (w.2 q))
    · exact exists_step_of_before _ h p _ w w' c a hw' (hq q (w.1 q + F2.ofBool a)) (zero_mem_supF
        _)
        (by simpa [iStep] using hb (w.1 q))
  | cnot x y hxy =>
    exact exists_step_of_before β h p _ w w' c a hw' (zero_mem_supF _) (zero_mem_supF _)
      (ha rfl).symm
  | wait q =>
    exact exists_step_of_before β h p _ w w' c a hw' (zero_mem_supF _) (zero_mem_supF _)
      (ha rfl).symm

namespace DevMerge

/-! ### Building a pattern along a program -/

section Build

variable {L Q : Type} [DecidableEq L] [DecidableEq Q]

/-- The frame of a pattern along a program depends only on its faults at the locations of the
program. -/
theorem gRun_congr (β h ph : L → Bool) {G G' : L → GFault Q} {P : List (L × Op Q)}
    (hG : ∀ x ∈ P, G x.1 = G' x.1) (W : BFr L Q) : gRun β h ph G P W = gRun β h ph G' P W := by
  induction P generalizing W with
  | nil => rfl
  | cons y P ih =>
    simp only [gRun, hG y List.mem_cons_self]
    exact ih (fun x hx => hG x (List.mem_cons_of_mem _ hx)) _

/-- **A pattern of faults from its steps**: if at every cut of the program `P` some fault with
the property `R` moves the bits `T` before the location to those after it, with the flip `C` and
the sign bit `A` of the cell, then some pattern with the property `R` at every location has a
frame with these flips and sign bits at the cells of the program, and the bits `T` at the end. -/
theorem exists_gRun (β h ph : L → Bool) {P : List (L × Op Q)}
    (T : List (L × Op Q) → List (L × Op Q) → (Q → F2) × (Q → F2)) (C A : L → Bool)
    (R : L × Op Q → GFault Q → Prop)
    (hstep : ∀ pre x rest, pre ++ x :: rest = P → ∃ g, R x g ∧
      gStep (β x.1) (h x.1) (ph x.1) x.2 g (T pre (x :: rest)) =
        (T (pre ++ [x]) rest, C x.1, A x.1)) :
    ∀ rest pre : List (L × Op Q), pre ++ rest = P → (rest.map Prod.fst).Nodup →
      ∀ c a : L → Bool, ∃ G : L → GFault Q, (∀ x ∈ rest, R x (G x.1)) ∧
        gRun β h ph G rest ⟨c, a, (T pre rest).1, (T pre rest).2⟩ =
          ⟨fun l => if l ∈ rest.map Prod.fst then C l else c l,
            fun l => if l ∈ rest.map Prod.fst then A l else a l, (T P []).1, (T P []).2⟩
  | [], pre, hP, _, c, a => by
    rw [List.append_nil] at hP
    subst hP
    exact ⟨fun _ => GFault.one Q, fun x hx => absurd hx List.not_mem_nil, by simp [gRun]⟩
  | x :: rest, pre, hP, hnd, c, a => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨g, hR, hg⟩ := hstep pre x rest hP
    obtain ⟨G, hG, hrun⟩ := exists_gRun β h ph T C A R hstep rest (pre ++ [x])
      (by rw [List.append_assoc]; exact hP) hnd.2 (Function.update c x.1 (C x.1))
      (Function.update a x.1 (A x.1))
    have hne : ∀ y ∈ rest, y.1 ≠ x.1 := fun y hy e =>
      hnd.1 (e ▸ List.mem_map_of_mem (f := Prod.fst) hy)
    refine ⟨Function.update G x.1 g, fun y hy => ?_, ?_⟩
    · rcases List.mem_cons.mp hy with rfl | hy
      · rwa [Function.update_self]
      · rw [Function.update_of_ne (hne y hy)]
        exact hG y hy
    · have e : gRun β h ph (Function.update G x.1 g) rest = gRun β h ph G rest :=
        funext fun W => gRun_congr β h ph
          (fun y hy => Function.update_of_ne (hne y hy) _ _) W
      simp only [gRun, Function.update_self, Prod.mk.eta, hg, e, hrun]
      congr 1 <;> funext l <;> by_cases hl : l = x.1
      · subst hl
        simp [hnd.1]
      · simp only [List.map_cons, List.mem_cons, hl, false_or, ne_eq, not_false_eq_true,
          Function.update_of_ne]
      · subst hl
        simp [hnd.1]
      · simp only [List.map_cons, List.mem_cons, hl, false_or, ne_eq, not_false_eq_true,
          Function.update_of_ne]

end Build

/-! ### The bits of the frame with the readings of the finished qubits -/

/-- If a location outside `B` acts on `q` and no later one does, then the last location acting
on `q` is outside `B`. -/
theorem lastOut_of_last (E : STower.Circuit Out) {B : Finset E.L} {q : E.Q}
    {pre rest : List (E.L × Op E.Q)} {x : E.L × Op E.Q} (hP : E.fixC.prog = pre ++ x :: rest)
    (hx : x.1 ∉ B) (hq : q ∈ x.2.supp) (hr : ∀ y ∈ rest, q ∉ y.2.supp) : LastOut E B q := by
  intro pre' rest' l' op' hP' hq' hr'
  rcases List.append_eq_append_iff.mp (hP.symm.trans hP') with ⟨as, -, h2⟩ | ⟨as, -, h2⟩
  · cases as with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj h2
      exact hx
    | cons a as =>
      obtain ⟨-, h3⟩ := List.cons.inj h2
      exact absurd hq' (hr (l', op') (by rw [h3]; simp))
  · cases as with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj h2
      exact hx
    | cons a as =>
      obtain ⟨-, h3⟩ := List.cons.inj h2
      exact absurd hq (hr' x (by rw [h3]; simp))

/-- A qubit is finished before the locations `rest` if no location of `rest` acts on it and the
last location acting on it is in `B`. -/
def IsFinished (E : STower.Circuit Out) (B : Finset E.L) (rest : List (E.L × Op E.Q)) (q : E.Q) :
    Prop :=
  ¬ LastOut E B q ∧ ∀ y ∈ rest, q ∉ y.2.supp

open Classical in
/-- **The classical frame of `E` after `pre` and before `rest`, with the readings `D`, `S` of the
data blocks at the finished qubits.** -/
noncomputable def readFr (E : STower.Circuit Out) (B : Finset E.L)
    (D S : {l : E.L // IsLive E l} ⊕ E.Q → Bool) (G : E.L → Fault)
    (pre rest : List (E.L × Op E.Q)) : PSt E.Q E.L × PSt E.Q E.L :=
  (⟨fun q => if IsFinished E B rest q then D (.inr q) else (clE E G pre).1.v q, 0⟩,
    ⟨fun q => if IsFinished E B rest q then S (.inr q) else (clE E G pre).2.v q, 0⟩)

section Steps

variable {E : STower.Circuit Out} {B : Finset E.L} {D S : {l : E.L // IsLive E l} ⊕ E.Q → Bool}
  {G : E.L → Fault} {pre rest : List (E.L × Op E.Q)} {x : E.L × Op E.Q}

/-- A qubit on which a location still acts has the bits of the classical frame. -/
theorem readFr_of_mem {q : E.Q} (hx : x ∈ rest) (hq : q ∈ x.2.supp) :
    (readFr E B D S G pre rest).1.v q = (clE E G pre).1.v q ∧
      (readFr E B D S G pre rest).2.v q = (clE E G pre).2.v q := by
  have h : ¬ IsFinished E B rest q := fun h => h.2 x hx hq
  exact ⟨ite_eq_right h, ite_eq_right h⟩

/-- The classical frame of `E` after one more location. -/
theorem clE_snoc (E : STower.Circuit Out) (G : E.L → Fault) (pre : List (E.L × Op E.Q))
    (x : E.L × Op E.Q) : clE E G (pre ++ [x]) =
      fstepS (E.basis x.1) (E.had x.1) (E.ph x.1) x.1 x.2 (G x.1) (clE E G pre) :=
  STower.frun_snoc _ _ _ _ _ _ _

/-- A location leaves the bits of the frame with readings off its qubits. -/
theorem readFr_off {q : E.Q} (hq : q ∉ x.2.supp) :
    (readFr E B D S G (pre ++ [x]) rest).1.v q = (readFr E B D S G pre (x :: rest)).1.v q ∧
      (readFr E B D S G (pre ++ [x]) rest).2.v q = (readFr E B D S G pre (x :: rest)).2.v q := by
  have h : IsFinished E B (x :: rest) q ↔ IsFinished E B rest q := by
    simp [IsFinished, hq]
  obtain ⟨h1, h2⟩ := fstepS_v_off (E.basis x.1) (E.had x.1) (E.ph x.1) x.1 x.2 (G x.1)
    (clE E G pre) hq
  rw [← clE_snoc] at h1 h2
  by_cases hf : IsFinished E B rest q
  · exact ⟨(ite_eq_left hf).trans (ite_eq_left (h.mpr hf)).symm,
      (ite_eq_left hf).trans (ite_eq_left (h.mpr hf)).symm⟩
  · have hf' := mt h.mp hf
    exact ⟨(ite_eq_right hf).trans (h1.trans (ite_eq_right hf').symm),
      (ite_eq_right hf).trans (h2.trans (ite_eq_right hf').symm)⟩

/-- **A location outside `B` moves the frame with readings by its classical step.** -/
theorem fstepS_readFr (hP : pre ++ x :: rest = E.fixC.prog) (hx : x.1 ∉ B) :
    bfv (fstepS (E.basis x.1) (E.had x.1) (E.ph x.1) x.1 x.2 (G x.1)
      (readFr E B D S G pre (x :: rest))) = bfv (readFr E B D S G (pre ++ [x]) rest) := by
  have key : ∀ q, (fstepS (E.basis x.1) (E.had x.1) (E.ph x.1) x.1 x.2 (G x.1)
        (readFr E B D S G pre (x :: rest))).1.v q = (readFr E B D S G (pre ++ [x]) rest).1.v q ∧
      (fstepS (E.basis x.1) (E.had x.1) (E.ph x.1) x.1 x.2 (G x.1)
        (readFr E B D S G pre (x :: rest))).2.v q =
          (readFr E B D S G (pre ++ [x]) rest).2.v q := by
    intro q
    by_cases hq : q ∈ x.2.supp
    · have hf : ¬ IsFinished E B rest q := fun h => h.1 (lastOut_of_last E hP.symm hx hq h.2)
      obtain ⟨h1, h2⟩ := fstepS_v_congr (E.basis x.1) (E.had x.1) (E.ph x.1) x.1 x.2 (G x.1)
        (s := readFr E B D S G pre (x :: rest)) (s' := clE E G pre)
        (fun q hq => readFr_of_mem List.mem_cons_self hq) hq
      rw [← clE_snoc] at h1 h2
      exact ⟨h1.trans (ite_eq_right hf).symm, h2.trans (ite_eq_right hf).symm⟩
    · obtain ⟨h1, h2⟩ := fstepS_v_off (E.basis x.1) (E.had x.1) (E.ph x.1) x.1 x.2 (G x.1)
        (readFr E B D S G pre (x :: rest)) hq
      obtain ⟨h3, h4⟩ := readFr_off (B := B) (D := D) (S := S) (G := G) (pre := pre)
        (rest := rest) hq
      exact ⟨h1.trans h3.symm, h2.trans h4.symm⟩
  exact Prod.ext (funext fun q => congrArg F2.ofBool (key q).1) (funext fun q => congrArg F2.ofBool
    (key q).2)

/-- The labels of the program, cut at a location, are distinct. -/
theorem nodup_of_cut (hP : pre ++ x :: rest = E.fixC.prog) :
    (∀ y ∈ pre, y.1 ≠ x.1) ∧ x.1 ∉ rest.map Prod.fst := by
  have hnd : ((pre ++ x :: rest).map Prod.fst).Nodup := by
    rw [hP]
    exact E.fixC.nodup
  rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
  exact ⟨fun y hy => hnd.2.2 _ (List.mem_map_of_mem hy) _ List.mem_cons_self, hnd.2.1.1⟩

/-- The locations before a location of the program. -/
theorem preOf_eq (hP : pre ++ x :: rest = E.fixC.prog) : preOf E x.1 = pre := by
  rw [preOf, ← hP, List.takeWhile_append_of_pos
      (fun y hy => by simpa using (nodup_of_cut hP).1 y hy),
    List.takeWhile_cons_of_neg (by simp), List.append_nil]

/-- A label of a location that is no preparation and no measurement is not live. -/
theorem not_isLive (hx : x ∈ E.fixC.prog) (hop : isPM x.2 = false) : ¬ IsLive E x.1 := by
  rintro ⟨y, hy, hyx, hpm⟩
  have e : y = x := List.inj_on_of_nodup_map E.fixC.nodup hy hx hyx
  subst e
  rcases hpm with ⟨q, hq⟩ | ⟨q, hq⟩ <;> rw [hq] at hop <;> cases hop

/-- The record of a measurement of `E` with a gauge fault is the bit of its qubit before it, in
the picture of its basis. -/
theorem clE_r_meas (hP : pre ++ x :: rest = E.fixC.prog) {q : E.Q} (hop : x.2 = Op.meas q)
    {b : Bool} (hG : G x.1 = gaugeF (E.basis x.1) x.2 b) :
    (if E.basis x.1 then (clE E G E.fixC.prog).2.r x.1 else (clE E G E.fixC.prog).1.r x.1) =
      if E.basis x.1 then (clE E G pre).2.v q else (clE E G pre).1.v q := by
  have e : clE E G E.fixC.prog = STower.frun E.fixC.basis E.fixC.had E.fixC.ph G rest
      (clE E G (pre ++ [x])) := by
    rw [← hP, show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp]
    exact STower.frun_append _ _ _ _ _ _ _
  obtain ⟨h1, h2⟩ := STower.frun_r_notMem E.fixC.basis E.fixC.had E.fixC.ph G
    (nodup_of_cut hP).2 (clE E G (pre ++ [x]))
  rw [e, h1, h2, clE_snoc, hG, hop]
  cases E.basis x.1 <;> simp [fstepS, HTower.fstep, pstep, step, gaugeF, isPM]

/-- **One location of the pattern**: at every location some Pauli fault on its qubits, trivial
outside `B`, moves the frame with readings before the location to that after it, and gives the
readings of a live cell. -/
theorem exists_step_readFr (h : ReadOK E B D S G) (hP : pre ++ x :: rest = E.fixC.prog) :
    ∃ g : GFault E.Q, ((x.1 ∉ B → IsTrivF (idealK E x) g) ∧ g.xb ∈ supF (opSupp x.2) ∧
        g.zb ∈ supF (opSupp x.2) ∧ g.xa ∈ supF (opSupp x.2) ∧ g.za ∈ supF (opSupp x.2)) ∧
      gStep (E.basis x.1) (E.had x.1) (E.ph x.1) x.2 g
          (bfv (readFr E B D S G pre (x :: rest))) =
        (bfv (readFr E B D S G (pre ++ [x]) rest),
          if h : IsLive E x.1 then D (.inl ⟨x.1, h⟩) else false,
          if h : IsLive E x.1 then S (.inl ⟨x.1, h⟩) else false) := by
  have hx : x ∈ E.fixC.prog := by
    rw [← hP]
    exact List.mem_append_right _ List.mem_cons_self
  by_cases hB : x.1 ∈ B
  · obtain ⟨g, h1, h2, h3, h4, hg⟩ := exists_bad_step (E.basis x.1) (E.had x.1) (E.ph x.1) x.2
      (bfv (readFr E B D S G pre (x :: rest))) (bfv (readFr E B D S G (pre ++ [x]) rest))
      (if h : IsLive E x.1 then D (.inl ⟨x.1, h⟩) else false)
      (if h : IsLive E x.1 then S (.inl ⟨x.1, h⟩) else false)
      (fun q hq => by
        obtain ⟨e1, e2⟩ := iStep_off (E.basis x.1) (E.had x.1) (E.ph x.1) x.2
          (bfv (readFr E B D S G pre (x :: rest))) hq
        obtain ⟨e3, e4⟩ := readFr_off (B := B) (D := D) (S := S) (G := G) (pre := pre)
          (rest := rest) (fun h => hq ((mem_opSupp_iff _ _).mpr h))
        simp only [gStep_eq, GFault.one, add_zero, Prod.mk.eta, e1, e2]
        exact ⟨congrArg F2.ofBool e3, congrArg F2.ofBool e4⟩)
      (fun hop => dite_eq_right (not_isLive hx hop))
    exact ⟨g, ⟨fun h' => absurd hB h', h1, h2, h3, h4⟩, hg⟩
  · obtain ⟨b, hb, hbS⟩ : ∃ b, G x.1 = gaugeF (E.basis x.1) x.2 b ∧
        ∀ q, x.2 = Op.meas q → ∀ hl : IsLive E x.1, S (.inl ⟨x.1, hl⟩) = b := by
      by_cases hm : ∃ q, x.2 = Op.meas q
      · obtain ⟨q, hq⟩ := hm
        have hl : IsLive E x.1 := ⟨x, hx, rfl, .inr ⟨q, hq⟩⟩
        refine ⟨S (.inl ⟨x.1, hl⟩), ?_, fun _ _ _ => rfl⟩
        rw [hq]
        exact (h.2.2.1 x.1 hl q (by rw [← hq]; exact hx) hB).2
      · obtain ⟨b, hb⟩ := h.1 x hx hB
        exact ⟨b, hb, fun q hq => absurd ⟨q, hq⟩ hm⟩
    obtain ⟨g, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_good_step (E.basis x.1) (E.had x.1)
      (E.ph x.1) (E.dg x.1) x.1 x.2 b (readFr E B D S G pre (x :: rest))
    refine ⟨g, ⟨fun _ => h1, h2, h3, h4, h5⟩, Prod.ext ?_ ?_⟩
    · rw [h6, ← hb]
      exact fstepS_readFr hP hB
    · have hmem : ∀ q ∈ x.2.supp, _ := fun q hq =>
        readFr_of_mem (B := B) (D := D) (S := S) (G := G) (pre := pre) (rest := x :: rest)
          List.mem_cons_self hq
      cases hop : x.2 with
      | prep q =>
        have hl : IsLive E x.1 := ⟨x, hx, rfl, .inl ⟨q, hop⟩⟩
        obtain ⟨e1, e2⟩ := h.2.1 x.1 hl q (by rw [← hop]; exact hx) hB
        obtain ⟨e3, e4⟩ := h7 q hop
        obtain ⟨e5, e6⟩ := hmem q (by simp [hop, Op.supp])
        rw [preOf_eq hP] at e1 e2
        rw [hop] at e3 e4
        rw [dite_eq_left hl, dite_eq_left hl, e1, e2, ← e5, ← e6]
        exact Prod.ext e3 e4
      | meas q =>
        have hl : IsLive E x.1 := ⟨x, hx, rfl, .inr ⟨q, hop⟩⟩
        have e1 := (h.2.2.1 x.1 hl q (by rw [← hop]; exact hx) hB).1.trans (clE_r_meas hP hop hb)
        obtain ⟨e3, e4⟩ := h8 q hop
        obtain ⟨e5, e6⟩ := hmem q (by simp [hop, Op.supp])
        rw [hop] at e3 e4
        rw [dite_eq_left hl, dite_eq_left hl, e1, hbS q hop hl, ← e5, ← e6]
        exact Prod.ext e3 e4
      | cnot a c hac =>
        have hpm : isPM x.2 = false := by rw [hop]; rfl
        obtain ⟨e3, e4⟩ := h9 hpm
        rw [hop] at e3 e4
        rw [dite_eq_right (not_isLive hx hpm), dite_eq_right (not_isLive hx hpm)]
        exact Prod.ext e3 e4
      | wait q =>
        have hpm : isPM x.2 = false := by rw [hop]; rfl
        obtain ⟨e3, e4⟩ := h9 hpm
        rw [hop] at e3 e4
        rw [dite_eq_right (not_isLive hx hpm), dite_eq_right (not_isLive hx hpm)]
        exact Prod.ext e3 e4

/-- Before the program no qubit is finished, and the frame with readings is trivial. -/
theorem bfv_readFr_nil : bfv (readFr E B D S G [] E.fixC.prog) = (0, 0) := by
  have hf : ∀ q, ¬ IsFinished E B E.fixC.prog q := by
    rintro q ⟨h1, h2⟩
    refine h1 fun pre rest l op hP hq _ => ?_
    exact absurd hq (h2 (l, op) (by simp [hP]))
  refine Prod.ext (funext fun q => ?_) (funext fun q => ?_)
  · exact congrArg F2.ofBool (ite_eq_right (hf q))
  · exact congrArg F2.ofBool (ite_eq_right (hf q))

/-- After the program the frame with readings has the readings of the data blocks. -/
theorem readFr_prog (h : ReadOK E B D S G) (q : E.Q) :
    (readFr E B D S G E.fixC.prog []).1.v q = D (.inr q) ∧
      (readFr E B D S G E.fixC.prog []).2.v q = S (.inr q) := by
  by_cases hf : IsFinished E B [] q
  · exact ⟨ite_eq_left hf, ite_eq_left hf⟩
  · have hl : LastOut E B q := by
      by_contra hl
      exact hf ⟨hl, fun y hy => absurd hy List.not_mem_nil⟩
    obtain ⟨h1, h2⟩ := h.2.2.2 q hl
    exact ⟨(ite_eq_right hf).trans h1.symm, (ite_eq_right hf).trans h2.symm⟩

end Steps

end DevMerge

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
  have hprog : E.fixC.prog = E.prog := fixC_prog_of_prepFirstS E hW
  obtain ⟨G', hG', hrun⟩ := exists_gRun (L := E.L) (Q := E.Q) E.basis E.had E.ph
    (P := E.fixC.prog)
    (fun pre rest => bfv (readFr E B D S G pre rest))
    (fun l => if h : IsLive E l then D (.inl ⟨l, h⟩) else false)
    (fun l => if h : IsLive E l then S (.inl ⟨l, h⟩) else false)
    (fun x g => (x.1 ∉ B → IsTrivF (idealK E x) g) ∧ g.xb ∈ supF (opSupp x.2) ∧
      g.zb ∈ supF (opSupp x.2) ∧ g.xa ∈ supF (opSupp x.2) ∧ g.za ∈ supF (opSupp x.2))
    (fun _ _ _ hP => exists_step_readFr h hP) E.fixC.prog [] rfl E.fixC.nodup 0 0
  have hmem : ∀ l, l ∈ E.fixC.prog.map Prod.fst := E.fixC.complete
  simp only [bfv_readFr_nil] at hrun
  rw [hprog] at hG'
  have e : gfr E G' = ⟨_, _, _, _⟩ := (congrArg (fun P => gRun E.basis E.had E.ph G' P
    ⟨0, 0, 0, 0⟩) hprog.symm).trans hrun
  refine ⟨G', hG', ?_, ?_⟩
  · rw [e]
    refine Prod.ext (funext fun l => ?_) (funext fun q => ?_)
    · exact (bool_false_add _).trans (ite_eq_left (hmem l))
    · change 0 + F2.ofBool ((readFr E B D S G E.fixC.prog []).1.v q) = _
      rw [(readFr_prog h q).1, zero_add]
      rfl
  · rw [e]
    rintro (⟨l, hl⟩ | q)
    · exact (ite_eq_left (hmem l)).trans (dite_eq_left hl)
    · change decide (F2.ofBool ((readFr E B D S G E.fixC.prog []).2.v q) = 1) = _
      rw [(readFr_prog h q).2]
      exact boolOf_bf_eq _

end QHam
