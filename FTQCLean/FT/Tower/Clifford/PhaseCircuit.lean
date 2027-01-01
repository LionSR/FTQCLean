/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.HadamardThreshold

/-!
# Clifford circuits with phase gates: the Born rule in the Heisenberg picture

The circuits of `FTQCLean.FT.Tower.Clifford.HadamardCircuit` (preparations of `|0⟩`/`|+⟩`, `CNOT`s,
waits, Hadamard gates, `Z`/`X` measurements) are extended by the phase gates `S` and `S†`, so that
every Clifford circuit (from `|0…0⟩`, with Pauli measurements in the `Z` and `X` bases) is in the
class. This file sets up their Born-rule semantics and proves its three facts used by the threshold
theorem of `FTQCLean.FT.Tower.Clifford.PhaseThreshold`: the Born rule in the Heisenberg picture, the
frame lemma, and the invariance under trivial faults and under the normalization of waits.

## The circuit class

A circuit (`STower.Circuit`) is a circuit of `FTQCLean.FT.Tower.Clifford.HadamardCircuit` with two
more flags on the locations: a wait flagged by `ph` is a phase gate, `S` (`R_{π/4} = diag(e^{-iπ/4},
e^{iπ/4})`, `Clifford.phaseGate`, which is `S` up to a global phase) if `dg` is `false` and `S†` if
`dg` is `true`; the flag `ph` has priority over the Hadamard flag. The Kraus operator of a phase
gate on `q` with the Pauli fault `P_f` is `P_f S_q` (outcome `0`) and `0` (outcome `1`)
(`STower.skraus`); the other locations are those of `HTower.hkraus`.

## The Heisenberg calculus with phases

The phase gate maps `X` to `±Y = ±i X Z`, so the operators of the Heisenberg calculus carry a phase
`i^k`, `k : ZMod 4` (`STower.PV`, the operator `i^k X^u Z^v`, `STower.pmat4`). The other locations
act on it through the signed calculus of `HTower.hstep` (a sign `s` being the phase `2 s`,
`STower.liftW`); the phase gate `S` maps `i^k X^u Z^v` to `i^(k - u_q) X^u Z^(v + u_q e_q)`,
the gate `S†` to `i^(k + u_q) X^u Z^(v + u_q e_q)` (`STower.sact`, from
`Clifford.phaseGate_mul_toMatrix`).

## Main statements

* `STower.skraus_heis`: every location, summed over its outcome with the weight of a character of
  its record, acts in the Heisenberg picture as `STower.sstep`.
* `STower.Circuit.fourier_recDist` (**the Born rule in the Heisenberg picture**): the Fourier
  transform of the record distribution at a character `a` is `⟨0…0| W |0…0⟩`, `W` the Heisenberg
  evolution of the identity.
* `STower.Circuit.recDist_shift` (**the frame lemma**): with Pauli faults `F` the record
  distribution is the ideal one shifted by the record of the Pauli frame of `F` (`STower.frun`: a
  phase gate adds the `X` bit of its qubit to its `Z` bit).
* `STower.Circuit.recDist_gauge`, `STower.Circuit.recDist_fixC`, `STower.snoisy`.

## Restrictions

* Preparations of `|0⟩` and `|+⟩`, `CNOT`, waits, `H`, `S`, `S†`, `Z` and `X` measurements; all
  qubits start in `|0⟩`; Pauli faults fixed in advance (not depending on outcomes).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3 (the Born rule), 3.1 (Pauli operators), 6.1 (Clifford gates and their
action by conjugation, eqs. (6.8) and (6.9)), 10.1 (the model of locations).
-/

open Matrix Finset

namespace STower

open CSSTower HTower

/-! ### Pauli operators with phases -/

section Phase

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- A Pauli operator with its phase, `i^k X^u Z^v`. -/
abbrev PV (Q : Type) : Type := ZMod 4 × (Q → Bool) × (Q → Bool)

/-- A Pauli operator with its phase, or the zero operator (`none`). -/
abbrev PW (Q : Type) : Type := Option (PV Q)

/-- The phase of a sign: `-1 = i^2`. -/
def sgn4 (s : Bool) : ZMod 4 := if s then 2 else 0

/-- The phase `i^b` of a bit. -/
def bph (b : Bool) : ZMod 4 := if b then 1 else 0

/-- The matrix of `i^k X^u Z^v`. -/
noncomputable def pmat4 (w : PV Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  Pauli.phaseChar w.1 • pmat (toF w.2.1) (toF w.2.2)

/-- The matrix of an operator with phase or of zero. -/
noncomputable def pmatO : PW Q → Matrix (Q → F2) (Q → F2) ℂ
  | none => 0
  | some w => pmat4 w

/-- **A signed operator with the phase `i^k` added**: the sign `(-1)^s` is the phase `i^(2s)`. -/
def liftW (k : ZMod 4) : HW Q → PW Q :=
  Option.map fun w => (k + sgn4 w.1, w.2.1, w.2.2)

theorem sgn4_add (a b : Bool) : sgn4 (a + b) = sgn4 a + sgn4 b := by
  cases a <;> cases b <;> decide

theorem phaseChar_sgn4 (s : Bool) : Pauli.phaseChar (sgn4 s) = F2.sign ℂ (F2.ofBool s) := by
  cases s
  · simp [sgn4, F2.sign]
  · simp only [sgn4, ↓reduceIte, Pauli.phaseChar_apply, F2.ofBool_true, F2.sign]
    rw [show (2 : ZMod 4).val = 2 from rfl, show (1 : F2).val = 1 from rfl, Complex.I_sq]
    norm_num

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem liftW_none (k : ZMod 4) : liftW k (none : HW Q) = none := rfl

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem liftW_some (k : ZMod 4) (w : HV Q) :
    liftW k (some w) = some (k + sgn4 w.1, w.2.1, w.2.2) := rfl

theorem hmat_eq (w : HV Q) : hmat w = F2.sign ℂ (F2.ofBool w.1) • hmat (false, w.2.1, w.2.2) := by
  obtain ⟨s, u, v⟩ := w
  have := hmat_sign false s u v
  rwa [show false + s = s by cases s <;> rfl] at this

theorem pmat4_eq (w : PV Q) : pmat4 w = Pauli.phaseChar w.1 • hmat (false, w.2.1, w.2.2) := by
  simp [pmat4, hmat]

theorem pmatO_liftW (k : ZMod 4) (W : HW Q) :
    pmatO (liftW k W) = Pauli.phaseChar k • hmatO W := by
  rcases W with _ | ⟨s, u, v⟩
  · simp [pmatO, hmatO]
  · simp only [liftW_some, pmatO, pmat4_eq, hmatO, AddChar.map_add_eq_mul, mul_smul,
      phaseChar_sgn4]
    rw [hmat_eq (s, u, v)]

/-- The library Pauli operator of an operator with phase. -/
def toP4 (w : PV Q) : Pauli Q :=
  ⟨toF w.2.1, toF w.2.2, w.1⟩

theorem toMatrix_toP4 (w : PV Q) : Pauli.toMatrix (toP4 w) = pmat4 w := by
  have h : toP4 w = GenPauli.scalar w.1 * (⟨toF w.2.1, toF w.2.2, 0⟩ : Pauli Q) := by
    ext1
    · simp [toP4]
    · simp [toP4]
    · simp [toP4]
  rw [h, map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, pmat4, pmat]
  rfl

/-- **The action of a phase gate on an operator with phase** (`d = false`: `S`, the operator
`S† P S`; `d = true`: `S†`, the operator `S P S†`). -/
def sact (d : Bool) (q : Q) (w : PV Q) : PV Q :=
  (if d then w.1 + bph (w.2.1 q) else w.1 - bph (w.2.1 q), w.2.1,
    Function.update w.2.2 q (w.2.2 q + w.2.1 q))

omit [Fintype Q] in
theorem phaseInvFun_toP4 (q : Q) (w : PV Q) :
    Pauli.phaseInvFun q (toP4 w) = toP4 (sact false q w) := by
  obtain ⟨k, u, v⟩ := w
  ext1
  · rfl
  · simp [Pauli.phaseInvFun, toP4, sact, toF_update, bf_add]
  · simp only [Pauli.phaseInvFun, toP4, sact, toF_apply, Bool.false_eq_true, ↓reduceIte]
    cases u q <;> rfl

omit [Fintype Q] in
theorem phaseFun_toP4 (q : Q) (w : PV Q) :
    Pauli.phaseFun q (toP4 w) = toP4 (sact true q w) := by
  obtain ⟨k, u, v⟩ := w
  ext1
  · rfl
  · simp [Pauli.phaseFun, toP4, sact, toF_update, bf_add]
  · simp only [Pauli.phaseFun, toP4, sact, toF_apply, ↓reduceIte]
    cases u q <;> rfl

/-- **The phase gate in the Heisenberg picture**: `S† (i^k X^u Z^v) S`. -/
theorem phase_heis (q : Q) (w : PV Q) :
    (Clifford.phaseGate q)ᴴ * pmat4 w * Clifford.phaseGate q = pmat4 (sact false q w) := by
  have hu := Clifford.rot_mem_unitaryGroup (Real.pi / 4) q
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  have key := Clifford.phaseGate_mul_toMatrix q (Pauli.phaseInvFun q (toP4 w))
  rw [PauliAut.phaseGate_apply, Pauli.phaseFun_phaseInvFun] at key
  rw [← toMatrix_toP4, Matrix.mul_assoc, ← key, ← Matrix.mul_assoc]
  change (Clifford.rot (Real.pi / 4) q)ᴴ * Clifford.rot (Real.pi / 4) q * _ = _
  rw [hu, Matrix.one_mul, phaseInvFun_toP4, toMatrix_toP4]

/-- **The inverse phase gate in the Heisenberg picture**: `S (i^k X^u Z^v) S†`. -/
theorem phaseInv_heis (q : Q) (w : PV Q) :
    Clifford.phaseGate q * pmat4 w * (Clifford.phaseGate q)ᴴ = pmat4 (sact true q w) := by
  have hu := Clifford.rot_mem_unitaryGroup (Real.pi / 4) q
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hu
  have key := Clifford.phaseGate_mul_toMatrix q (toP4 w)
  rw [PauliAut.phaseGate_apply] at key
  rw [← toMatrix_toP4, key, Matrix.mul_assoc]
  change _ * (Clifford.rot (Real.pi / 4) q * (Clifford.rot (Real.pi / 4) q)ᴴ) = _
  rw [hu, Matrix.mul_one, phaseFun_toP4, toMatrix_toP4]

end Phase

/-! ### Circuits with phase gates and their Kraus operators -/

/-- **A Clifford circuit**: a circuit with Hadamard gates whose waits flagged by `ph` are phase
gates, `S` (`dg = false`) or `S†` (`dg = true`). The flag `ph` has priority over `had`. -/
structure Circuit (Out : Type) extends toHCircuit : HTower.Circuit Out where
  /-- The waits that are phase gates. -/
  ph : L → Bool
  /-- The phase gates that are `S†` (the flag is ignored at the other locations). -/
  dg : L → Bool

section Kraus

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The matrix of the phase gate `S` (`d = false`) or `S†` (`d = true`) on `q`. -/
noncomputable def sgate (d : Bool) (q : Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  if d then (Clifford.phaseGate q)ᴴ else Clifford.phaseGate q

/-- **The Kraus operator of a location** with the Hadamard flag `h`, the phase flag `p`, the
dagger flag `d` and the Pauli fault `f`: a flagged wait on `q` is `P_f S_q` (outcome `0`) and `0`
(outcome `1`); the other locations are those of `HTower.hkraus`. -/
noncomputable def skraus (β h p d : Bool) : Op Q → Fault → Bool → Matrix (Q → F2) (Q → F2) ℂ
  | .wait q, f, m =>
    if p then pmat (toF (faultX (.wait q) f)) (toF (faultZ (.wait q) f)) *
      (if m then 0 else sgate d q)
    else hkraus β h (.wait q) f m
  | .prep q, f, m => hkraus β h (.prep q) f m
  | .cnot a c hac, f, m => hkraus β h (.cnot a c hac) f m
  | .meas q, f, m => hkraus β h (.meas q) f m

/-- **A location with its fault in the Heisenberg picture**, with the character `c` of its
record: a phase gate acts by `sact` after the sign of the fault; the other locations act by
`HTower.hstep`, the phase being carried along. -/
def sstep (β h p d c : Bool) : Op Q → Fault → PV Q → PW Q
  | .wait q, f, w =>
    if p then some (sact d q (w.1 + sgn4 (fsgn β c (.wait q) f (false, w.2.1, w.2.2)), w.2.1,
      w.2.2))
    else liftW w.1 (hstep β h c (.wait q) f (false, w.2.1, w.2.2))
  | .prep q, f, w => liftW w.1 (hstep β h c (.prep q) f (false, w.2.1, w.2.2))
  | .cnot a b hab, f, w => liftW w.1 (hstep β h c (.cnot a b hab) f (false, w.2.1, w.2.2))
  | .meas q, f, w => liftW w.1 (hstep β h c (.meas q) f (false, w.2.1, w.2.2))

/-- At a location which is not a phase gate, `sstep` is `HTower.hstep` with the phase. -/
theorem sstep_of_not (β h p d c : Bool) (op : Op Q) (f : Fault) (w : PV Q)
    (hp : p = false ∨ opWait op = false) :
    sstep β h p d c op f w = liftW w.1 (hstep β h c op f (false, w.2.1, w.2.2)) := by
  cases op with
  | wait q =>
    rcases hp with hp | hp
    · simp [sstep, hp]
    · simp [opWait] at hp
  | _ => rfl

theorem skraus_of_not (β h p d : Bool) (op : Op Q) (f : Fault) (m : Bool)
    (hp : p = false ∨ opWait op = false) : skraus β h p d op f m = hkraus β h op f m := by
  cases op with
  | wait q =>
    rcases hp with hp | hp
    · simp [skraus, hp]
    · simp [opWait] at hp
  | _ => rfl

theorem fsgn_wait (β c : Bool) (q : Q) (f : Fault) (u v : Q → Bool) :
    fsgn β c (.wait q) f (false, u, v) =
      faultZ (.wait q) f ⬝ᵥ u + v ⬝ᵥ faultX (.wait q) f := by
  simp [fsgn, measFlip]

/-- **A location, summed over its outcome with the weight of the character `c` of its record,
acts in the Heisenberg picture as `sstep`.** -/
theorem skraus_heis (β h p d c : Bool) (op : Op Q) (f : Fault) (w : PV Q) :
    ∑ m : Bool, (if c && isMeas op && (m + measFlip β op f) then -1 else 1 : ℂ) •
      ((skraus β h p d op f m)ᴴ * pmat4 w * skraus β h p d op f m) =
      pmatO (sstep β h p d c op f w) := by
  obtain ⟨k, u, v⟩ := w
  by_cases hS : p = true ∧ opWait op = true
  · obtain ⟨hp, hw⟩ := hS
    obtain ⟨q, rfl⟩ : ∃ q, op = .wait q := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hw
    rw [Fintype.sum_bool]
    simp only [skraus, hp, ↓reduceIte, isMeas, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, one_smul, Matrix.mul_zero, conjTranspose_zero, Matrix.zero_mul,
      zero_add, sstep, pmatO]
    have hpm : (pmat (toF (faultX (.wait q) f)) (toF (faultZ (.wait q) f)))ᴴ * pmat4 (k, u, v) *
        pmat (toF (faultX (.wait q) f)) (toF (faultZ (.wait q) f)) =
        pmat4 (k + sgn4 (fsgn β c (.wait q) f (false, u, v)), u, v) := by
      rw [pmat4_eq, Matrix.mul_smul, Matrix.smul_mul, pmat_heis, pmat4_eq,
        AddChar.map_add_eq_mul, mul_smul, phaseChar_sgn4, fsgn_wait]
      simp only
      rw [hmat_sign]
    rw [heis_mul, hpm]
    cases d
    · exact phase_heis q _
    · simp only [sgate, ↓reduceIte, conjTranspose_conjTranspose]
      exact phaseInv_heis q _
  · have hn : p = false ∨ opWait op = false := by
      by_contra hc
      simp only [not_or, Bool.not_eq_false] at hc
      exact hS hc
    simp only [skraus_of_not β h p d op f _ hn, sstep_of_not β h p d c op f _ hn, pmatO_liftW,
      pmat4_eq]
    rw [← hkraus_heis β h c op f (false, u, v), Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [smul_comm, Matrix.mul_smul, Matrix.smul_mul]

theorem skraus_heisO (β h p d c : Bool) (op : Op Q) (f : Fault) (W : PW Q) :
    ∑ m : Bool, (((if c && isMeas op && (m + flipOf β f) then -1 else 1 : ℝ)) : ℂ) •
      ((skraus β h p d op f m)ᴴ * pmatO W * skraus β h p d op f m) =
      pmatO (W.bind (sstep β h p d c op f)) := by
  cases W with
  | none => simp [pmatO]
  | some w =>
    rw [Option.bind_some, ← skraus_heis β h p d c op f w]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp only [apply_ite (fun x : ℝ => (x : ℂ)), Complex.ofReal_neg, Complex.ofReal_one]
    cases op <;> simp [isMeas, measFlip]

end Kraus

/-! ### The Born rule in the Heisenberg picture -/

section Global

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- **The Heisenberg evolution of a program** with the flags `had`, `ph`, `dg`, the faults `F`
and the character `a` of the records (the last location first). -/
def sback (β had ph dg a : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (W : PW Q) : PW Q :=
  P.foldr (fun x W => W.bind (sstep (β x.1) (had x.1) (ph x.1) (dg x.1) (a x.1) x.2 (F x.1))) W

theorem sback_nil (β had ph dg a : L → Bool) (F : L → Fault) (W : PW Q) :
    sback β had ph dg a F ([] : List (L × Op Q)) W = W := rfl

theorem sback_cons (β had ph dg a : L → Bool) (F : L → Fault) (x : L × Op Q)
    (P : List (L × Op Q)) (W : PW Q) : sback β had ph dg a F (x :: P) W =
      (sback β had ph dg a F P W).bind
        (sstep (β x.1) (had x.1) (ph x.1) (dg x.1) (a x.1) x.2 (F x.1)) := rfl

theorem sback_map_fst {L' : Type} (f : L → L') (β had ph dg a : L' → Bool) (F : L' → Fault)
    (P : List (L × Op Q)) (W : PW Q) :
    sback β had ph dg a F (P.map fun x => (f x.1, x.2)) W =
      sback (β ∘ f) (had ∘ f) (ph ∘ f) (dg ∘ f) (a ∘ f) (F ∘ f) P W := by
  unfold sback
  rw [List.foldr_map]
  rfl

theorem sback_append (β had ph dg a : L → Bool) (F : L → Fault) (P P' : List (L × Op Q))
    (W : PW Q) : sback β had ph dg a F (P ++ P') W =
      sback β had ph dg a F P (sback β had ph dg a F P' W) := by
  simp [sback, List.foldr_append]

theorem sback_none (β had ph dg a : L → Bool) (F : L → Fault) (P : List (L × Op Q)) :
    sback β had ph dg a F P none = none := by
  induction P with
  | nil => rfl
  | cons x P ih => rw [sback_cons, ih]; rfl

/-- The Kraus operator of the branch `m` of a program. -/
noncomputable def skprod (β had ph dg : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    (m : L → Bool) : Matrix (Q → F2) (Q → F2) ℂ :=
  P.foldl (fun M x => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1) * M) 1

theorem skprod_snoc (β had ph dg : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    (x : L × Op Q) (m : L → Bool) : skprod β had ph dg F (P ++ [x]) m =
      skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1) * skprod β had ph dg F P m :=
  by simp [skprod, List.foldl_append]

variable [DecidableEq L]

theorem skprod_update (β had ph dg : L → Bool) (F : L → Fault) {P : List (L × Op Q)} {l : L}
    (hl : l ∉ P.map Prod.fst) (m : L → Bool) (c : Bool) :
    skprod β had ph dg F P (Function.update m l c) = skprod β had ph dg F P m :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 1

variable [Fintype L]

/-- **The Heisenberg identity along a program**: summed over the branches with the weight of the
character `a` of their records, the Kraus evolution of an operator with phase is its Heisenberg
evolution `sback`. -/
theorem heis_progS (β had ph dg a : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    (hP : (P.map Prod.fst).Nodup) (W : PW Q) :
    (2 : ℂ) ^ P.length • ∑ m, (chiR a (qrec β F P m) : ℂ) •
        ((skprod β had ph dg F P m)ᴴ * pmatO W * skprod β had ph dg F P m) =
      (2 : ℂ) ^ Fintype.card L • pmatO (sback β had ph dg a F P W) := by
  induction P using List.reverseRecOn generalizing W with
  | nil =>
    simp only [List.length_nil, pow_zero, one_smul, skprod, List.foldl_nil, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one, sback_nil]
    have h0 : ∀ m : L → Bool, qrec β F ([] : List (L × Op Q)) m = 0 := fun m => rfl
    simp only [h0, chiR_zero, Complex.ofReal_one, one_smul, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    rfl
  | append_singleton P x ih =>
    obtain ⟨l, op⟩ := x
    rw [List.map_append, List.nodup_append] at hP
    have hl : l ∉ P.map Prod.fst := fun h => hP.2.2 l h l List.mem_cons_self rfl
    have ih := ih hP.1
    rw [sback_append]
    refine (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)) ?_
    simp only
    rw [← ih (sback β had ph dg a F [(l, op)] W)]
    rw [List.length_append, List.length_singleton, pow_succ, mul_comm, mul_smul, smul_comm]
    congr 1
    simp only [qrec_snoc, skprod_snoc, chiR_qupd β F hl]
    rw [smul_comm (2 : ℂ), sum_flip l (fun m b => (((if a l && isMeas op &&
        (b + flipOf (β l) (F l)) then -1 else 1 : ℝ) * chiR a (qrec β F P m) : ℝ) : ℂ) •
          ((skraus (β l) (had l) (ph l) (dg l) op (F l) b * skprod β had ph dg F P m)ᴴ *
            pmatO W * (skraus (β l) (had l) (ph l) (dg l) op (F l) b * skprod β had ph dg F P m)))
      (fun m c b => by simp only [qrec_update β F hl, skprod_update β had ph dg F hl])]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [heis_mul, Complex.ofReal_mul, mul_comm _ ((chiR a (qrec β F P m) : ℝ) : ℂ),
      mul_smul, ← Finset.smul_sum]
    congr 1
    rw [show sback β had ph dg a F [(l, op)] W =
        W.bind (sstep (β l) (had l) (ph l) (dg l) (a l) op (F l)) from rfl,
      ← skraus_heisO, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]

end Global

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The Kraus operator of the branch `m`** of the quantum circuit with the Pauli faults `F`. -/
noncomputable def krausOf (F : C.L → Fault) (m : C.L → Bool) : Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  skprod C.basis C.had C.ph C.dg F C.prog m

/-- **The Born probability of the branch `m`** on `|0…0⟩`: `‖K_m |0…0⟩‖²`. -/
noncomputable def branchProb (F : C.L → Fault) (m : C.L → Bool) : ℝ :=
  ∑ u, Complex.normSq (C.krausOf F m u 0)

/-- **The Born probability of the record `r`** with the Pauli faults `F` (the record of a branch
is `HTower.Circuit.qrecord`: the outcomes of the measurements with their flips). -/
noncomputable def recDist (F : C.L → Fault) (r : C.L → Bool) : ℝ :=
  ∑ m, if C.qrecord F m = r then C.branchProb F m else 0

/-- **The Born-rule outcome distribution** of the quantum circuit with the Pauli faults `F`. -/
noncomputable def bornLaw [DecidableEq Out] (F : C.L → Fault) (x : Out) : ℝ :=
  ∑ r, if C.readout r = x then C.recDist F r else 0

/-- The Heisenberg evolution of the identity through the circuit, with the character `a`. -/
def heis (F : C.L → Fault) (a : C.L → Bool) : PW C.Q :=
  sback C.basis C.had C.ph C.dg a F C.prog (some (0, 0, 0))

theorem branchProb_nonneg (F : C.L → Fault) (m : C.L → Bool) : 0 ≤ C.branchProb F m :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem recDist_nonneg (F : C.L → Fault) (r : C.L → Bool) : 0 ≤ C.recDist F r :=
  Finset.sum_nonneg fun m _ => by split_ifs <;> simp [C.branchProb_nonneg]

theorem fhat_recDist (F : C.L → Fault) (a : C.L → Bool) :
    fhat (C.recDist F) a = ∑ m, chiR a (C.qrecord F m) * C.branchProb F m := by
  simp only [fhat, recDist, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single (C.qrecord F m)]
  · simp [mul_comm]
  · intro r _ hr
    simp [Ne.symm hr]
  · simp

/-- The vacuum value of an operator with phase. -/
theorem pmatO_apply_zero (W : PW C.Q) :
    pmatO W 0 0 = match W with
      | none => 0
      | some w => if w.2.1 = 0 then Pauli.phaseChar w.1 else 0 := by
  rcases W with _ | ⟨k, u, v⟩
  · simp [pmatO]
  · simp only [pmatO, pmat4, Matrix.smul_apply, pmat_apply, smul_eq_mul, zero_add,
      dotProduct_zero, F2.sign_zero]
    by_cases hu : u = 0
    · subst hu; simp
    · have h0 : ¬ (0 : C.Q → F2) = toF u := fun h => hu (toF_injective (by rw [← h, toF_zero]))
      simp [h0, hu]

/-- **The Born rule in the Heisenberg picture**: the Fourier transform of the record
distribution at the character `a` is the vacuum expectation `⟨0…0| W |0…0⟩` of the Heisenberg
evolution `W` of the identity with the character `a`. -/
theorem fourier_recDist (F : C.L → Fault) (a : C.L → Bool) :
    (fhat (C.recDist F) a : ℂ) = pmatO (C.heis F a) 0 0 := by
  have h := heis_progS C.basis C.had C.ph C.dg a F C.prog C.nodup (some (0, 0, 0))
  rw [C.toCircuit.length_prog] at h
  have h' := smul_right_injective _ (pow_ne_zero (Fintype.card C.L) (two_ne_zero : (2 : ℂ) ≠ 0)) h
  have hm : pmatO (some ((0, 0, 0) : PV C.Q)) = 1 := by
    simp only [pmatO, pmat4, AddChar.map_zero_eq_one, one_smul, toF_zero]
    exact C.pmat_zero
  simp only [hm, Matrix.mul_one] at h'
  rw [heis, ← h', fhat_recDist, Matrix.sum_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, branchProb, Matrix.mul_apply,
    Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conjTranspose_apply, Complex.star_def, Complex.normSq_eq_conj_mul_self]
  rfl

end Circuit

/-! ### The Pauli frame and the frame lemma -/

section Frame

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- The phase `i^t` added to an operator (or zero). -/
def addPh (t : ZMod 4) : PW Q → PW Q :=
  Option.map fun w => (w.1 + t, w.2.1, w.2.2)

omit [Fintype Q] [DecidableEq Q] in
@[simp] theorem addPh_none (t : ZMod 4) : addPh t (none : PW Q) = none := rfl

omit [Fintype Q] [DecidableEq Q] in
theorem addPh_zero (W : PW Q) : addPh 0 W = W := by
  rcases W with _ | ⟨k, u, v⟩ <;> simp [addPh]

omit [Fintype Q] [DecidableEq Q] in
theorem addPh_addPh (t t' : ZMod 4) (W : PW Q) : addPh t (addPh t' W) = addPh (t' + t) W := by
  rcases W with _ | ⟨k, u, v⟩ <;> simp [addPh, add_assoc]

theorem pmatO_addPh (t : ZMod 4) (W : PW Q) :
    pmatO (addPh t W) = Pauli.phaseChar t • pmatO W := by
  rcases W with _ | ⟨k, u, v⟩
  · simp [addPh, pmatO]
  · simp only [addPh, Option.map_some, pmatO, pmat4, AddChar.map_add_eq_mul, mul_smul,
      smul_comm (Pauli.phaseChar t)]

omit [Fintype Q] in
theorem sact_add (d : Bool) (q : Q) (k t : ZMod 4) (u v : Q → Bool) :
    sact d q (k + t, u, v) = ((sact d q (k, u, v)).1 + t, (sact d q (k, u, v)).2) := by
  cases d <;> simp only [sact, Bool.false_eq_true, ↓reduceIte] <;> ring_nf

omit [Fintype Q] [DecidableEq Q] in
theorem liftW_hshift (k : ZMod 4) (c : Bool) (W : HW Q) :
    liftW k (hshift c W) = addPh (sgn4 c) (liftW k W) := by
  rcases W with _ | ⟨s, u, v⟩
  · rfl
  · simp only [hshift, Option.map_some, liftW_some, addPh, sgn4_add]
    congr 1
    congr 1
    ring

omit [Fintype Q] [DecidableEq Q] in
theorem liftW_add (k t : ZMod 4) (W : HW Q) : liftW (k + t) W = addPh t (liftW k W) := by
  rcases W with _ | ⟨s, u, v⟩
  · rfl
  · simp only [liftW_some, addPh, Option.map_some]
    congr 1
    congr 1
    ring

/-- **The phase is carried along** by a location. -/
theorem sstep_addPh (β h p d c : Bool) (op : Op Q) (f : Fault) (w : PV Q) (t : ZMod 4) :
    sstep β h p d c op f (w.1 + t, w.2.1, w.2.2) = addPh t (sstep β h p d c op f w) := by
  obtain ⟨k, u, v⟩ := w
  cases op with
  | wait q =>
    cases p
    · simp only [sstep, Bool.false_eq_true, ↓reduceIte, liftW_add]
    · simp only [sstep, ↓reduceIte, addPh, Option.map_some, add_right_comm k t, sact_add]
  | _ => simp only [sstep, liftW_add]

omit [Fintype Q] in
theorem faultX_zero (op : Op Q) : faultX op (0 : Fault) = 0 := by cases op <;> simp [faultX]

omit [Fintype Q] in
theorem faultZ_zero (op : Op Q) : faultZ op (0 : Fault) = 0 := by cases op <;> simp [faultZ]

theorem fsgn_zero (β c : Bool) (op : Op Q) (w : HV Q) : fsgn β c op 0 w = false := by
  have h3 : measFlip β op (0 : Fault) = false := by cases op <;> cases β <;> rfl
  simp [fsgn, faultX_zero, faultZ_zero, h3]

/-- **A location with a fault is the location without fault and the sign of the fault.** -/
theorem sstep_fault (β h p d c : Bool) (op : Op Q) (f : Fault) (w : PV Q) :
    sstep β h p d c op f w =
      addPh (sgn4 (fsgn β c op f (false, w.2.1, w.2.2))) (sstep β h p d c op 0 w) := by
  obtain ⟨k, u, v⟩ := w
  have hns : ∀ op' : Op Q, liftW k (hstep β h c op' f (false, u, v)) =
      addPh (sgn4 (fsgn β c op' f (false, u, v)))
        (liftW k (hstep β h c op' 0 (false, u, v))) := by
    intro op'
    rw [hstep, hstep_zero, ← liftW_hshift, ← hbase_shift]
  cases op with
  | wait q =>
    cases p
    · simp only [sstep, Bool.false_eq_true, ↓reduceIte]
      exact hns _
    · simp only [sstep, ↓reduceIte, fsgn_zero, addPh, Option.map_some, sgn4, Bool.false_eq_true,
        add_zero]
      rw [sact_add]
  | _ => exact hns _

theorem sback_addPh (β had ph dg a : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (W : PW Q)
    (t : ZMod 4) : sback β had ph dg a F P (addPh t W) = addPh t (sback β had ph dg a F P W) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [sback_cons, sback_cons, ih]
    rcases sback β had ph dg a F P W with _ | ⟨k, u, v⟩
    · rfl
    · exact sstep_addPh _ _ _ _ _ _ _ (k, u, v) t

variable [DecidableEq L]

/-- The symplectic pairing of a frame with an operator. -/
def spair (s : PSt Q L × PSt Q L) (w : PV Q) : Bool :=
  s.1.v ⬝ᵥ w.2.2 + s.2.v ⬝ᵥ w.2.1

/-- **One location acting on the Pauli frame**: a phase gate on `q` adds the `X` bit of `q` to its
`Z` bit; the other locations act as in `HTower.fstep`. -/
def fstepS (β h p : Bool) (l : L) : Op Q → Fault → PSt Q L × PSt Q L → PSt Q L × PSt Q L
  | .wait q, f, s =>
    if p then (⟨Function.update s.1.v q (s.1.v q + f.1.1.1), s.1.r⟩,
      ⟨Function.update s.2.v q (s.2.v q + s.1.v q + f.2.1.1), s.2.r⟩)
    else fstep β h l (.wait q) f s
  | .prep q, f, s => fstep β h l (.prep q) f s
  | .cnot a c hac, f, s => fstep β h l (.cnot a c hac) f s
  | .meas q, f, s => fstep β h l (.meas q) f s

/-- **The Pauli frame of the faults `F`** along a program, from the state `s`. -/
def frun (β had ph : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (s : PSt Q L × PSt Q L) :
    PSt Q L × PSt Q L :=
  P.foldl (fun s x => fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2 (F x.1) s) s

omit [Fintype Q] in
theorem fstepS_of_not (β h p : Bool) (l : L) (op : Op Q) (f : Fault) (s : PSt Q L × PSt Q L)
    (hp : p = false ∨ opWait op = false) : fstepS β h p l op f s = fstep β h l op f s := by
  cases op with
  | wait q =>
    rcases hp with hp | hp
    · simp [fstepS, hp]
    · simp [opWait] at hp
  | _ => rfl

omit [Fintype Q] in
theorem frun_snoc (β had ph : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (x : L × Op Q)
    (s : PSt Q L × PSt Q L) : frun β had ph F (P ++ [x]) s =
      fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2 (F x.1) (frun β had ph F P s) := by
  simp [frun, List.foldl_append]

omit [Fintype Q] in
theorem frun_append (β had ph : L → Bool) (F : L → Fault) (A B : List (L × Op Q))
    (s : PSt Q L × PSt Q L) :
    frun β had ph F (A ++ B) s = frun β had ph F B (frun β had ph F A s) := by
  simp [frun, List.foldl_append]

omit [Fintype Q] in
theorem fstepS_r_of_ne (b h p : Bool) {l l' : L} (hl : l' ≠ l) (op : Op Q) (f : Fault)
    (s : PSt Q L × PSt Q L) : (fstepS b h p l op f s).1.r l' = s.1.r l' ∧
      (fstepS b h p l op f s).2.r l' = s.2.r l' := by
  cases op with
  | wait q =>
    cases p
    · simp only [fstepS, Bool.false_eq_true, ↓reduceIte]
      exact fstep_r_of_ne b h hl _ f s
    · exact ⟨rfl, rfl⟩
  | _ => exact fstep_r_of_ne b h hl _ f s

omit [Fintype Q] in
theorem frun_r_notMem (β had ph : L → Bool) (F : L → Fault) {P : List (L × Op Q)} {l : L}
    (hl : l ∉ P.map Prod.fst) (s : PSt Q L × PSt Q L) :
    (frun β had ph F P s).1.r l = s.1.r l ∧ (frun β had ph F P s).2.r l = s.2.r l := by
  induction P generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons x P ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hl
    obtain ⟨h1, h2⟩ := ih hl.2 (fstepS (β x.1) (had x.1) (ph x.1) x.1 x.2 (F x.1) s)
    obtain ⟨h3, h4⟩ := fstepS_r_of_ne (β x.1) (had x.1) (ph x.1) hl.1 x.2 (F x.1) s
    exact ⟨h1.trans h3, h2.trans h4⟩

variable [Fintype L]

/-- **Adjointness of the forward frame and the backward Heisenberg evolution at one location.** -/
theorem frame_localS (β : L → Bool) (h p d : Bool) (a : L → Bool) (l : L) (op : Op Q)
    (f : Fault) (Φ : PSt Q L × PSt Q L) (w w' : PV Q)
    (hw : sstep (β l) h p d (a l) op 0 w = some w') (hr1 : Φ.1.r l = false)
    (hr2 : Φ.2.r l = false) :
    a ⬝ᵥ crec β Φ + spair Φ w' + fsgn (β l) (a l) op f (false, w.2.1, w.2.2) =
      a ⬝ᵥ crec β (fstepS (β l) h p l op f Φ) + spair (fstepS (β l) h p l op f Φ) w := by
  obtain ⟨k, u, v⟩ := w
  by_cases hS : p = true ∧ opWait op = true
  · obtain ⟨hp, hwt⟩ := hS
    obtain ⟨q, rfl⟩ : ∃ q, op = .wait q := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hwt
    simp only [sstep, hp, ↓reduceIte, Option.some.injEq] at hw
    subst hw
    obtain ⟨⟨v₁, r₁⟩, ⟨v₂, r₂⟩⟩ := Φ
    simp only [fstepS, hp, ↓reduceIte, spair, sact, fsgn, faultX, faultZ, measFlip, crec_mk,
      bool_dot_update, bool_update_dot, single_dotProduct, dotProduct_single, Bool.and_false]
    simp only [bool_false_eq_zero] at *
    grind
  · have hn : p = false ∨ opWait op = false := by
      by_contra hc
      simp only [not_or, Bool.not_eq_false] at hc
      exact hS hc
    rw [sstep_of_not _ _ _ _ _ _ _ _ hn, hstep_zero] at hw
    rw [fstepS_of_not _ _ _ _ _ _ _ hn]
    cases hb : hbase (β l) h (a l) op (false, u, v) with
    | none => rw [hb] at hw; cases hw
    | some w'' =>
      rw [hb, liftW_some, Option.some.injEq] at hw
      subst hw
      exact frame_local β h a l op f Φ (false, u, v) w'' hb hr1 hr2

/-- **The frame lemma in the Heisenberg picture**: the Heisenberg evolution with the faults `F`
is the one without faults, with the sign of the record of the Pauli frame of `F` and of the
symplectic pairing of the final frame with the operator. -/
theorem sback_frame (β had ph dg a : L → Bool) (F : L → Fault) (P : List (L × Op Q))
    (hP : (P.map Prod.fst).Nodup) (w : PV Q) :
    sback β had ph dg a F P (some w) = addPh (sgn4 (a ⬝ᵥ crec β (frun β had ph F P 0) +
      spair (frun β had ph F P 0) w)) (sback β had ph dg a 0 P (some w)) := by
  induction P using List.reverseRecOn generalizing w with
  | nil =>
    simp only [sback_nil, frun, List.foldl_nil]
    have h0 : a ⬝ᵥ crec β (0 : PSt Q L × PSt Q L) + spair (0 : PSt Q L × PSt Q L) w = false := by
      have e1 : crec β (0 : PSt Q L × PSt Q L) = 0 := by funext l; simp [crec]
      rw [e1, dotProduct_zero]
      simp [spair]
      rfl
    rw [h0]
    exact (addPh_zero _).symm
  | append_singleton P x ih =>
    obtain ⟨l, op⟩ := x
    rw [List.map_append, List.nodup_append] at hP
    have hl : l ∉ P.map Prod.fst := fun h => hP.2.2 l h l List.mem_cons_self rfl
    have ih := ih hP.1
    rw [sback_append, sback_append]
    simp only [sback_cons, sback_nil, Option.bind_some, Pi.zero_apply]
    rw [sstep_fault]
    cases hw : sstep (β l) (had l) (ph l) (dg l) (a l) op 0 w with
    | none => simp only [addPh_none, sback_none]
    | some w' =>
      simp only [addPh, Option.map_some]
      rw [show (some (w'.1 + sgn4 (fsgn (β l) (a l) op (F l) (false, w.2.1, w.2.2)), w'.2.1,
          w'.2.2) : PW Q) = addPh (sgn4 (fsgn (β l) (a l) op (F l) (false, w.2.1, w.2.2)))
            (some w') from rfl, sback_addPh, ih, addPh_addPh, frun_snoc, ← sgn4_add]
      congr 2
      obtain ⟨r1, r2⟩ := frun_r_notMem β had ph F hl (0 : PSt Q L × PSt Q L)
      exact frame_localS β (had l) (ph l) (dg l) a l op (F l) _ w w' hw r1 r2

end Frame

/-! ### Faults that do nothing, and the identity -/

section Gauge

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

theorem sstep_gauge (β h p d c : Bool) (op : Op Q) (f : Fault) (x : Bool) (w : PV Q) :
    sstep β h p d c op (f + gaugeF β op x) w = sstep β h p d c op f w := by
  cases op with
  | wait q =>
    have : gaugeF β (.wait q) x = (0 : Fault) := by simp [gaugeF, isPM]
    rw [this, add_zero]
  | _ => simp only [sstep, hstep_gauge]

theorem sstep_zero_one (β h p d : Bool) (op : Op Q) :
    sstep β h p d false op 0 ((0, 0, 0) : PV Q) = some (0, 0, 0) := by
  cases op with
  | wait q =>
    cases p
    · simp only [sstep, Bool.false_eq_true, ↓reduceIte]
      rw [show ((0 : ZMod 4), (false, (0 : Q → Bool), (0 : Q → Bool)).2.1,
        (false, (0 : Q → Bool), (0 : Q → Bool)).2.2) = ((0 : ZMod 4), (0 : Q → Bool), 0) from rfl]
      rw [hstep_zero_one]
      rfl
    · simp only [sstep, ↓reduceIte, fsgn_zero, sact]
      congr 1
      ext <;> simp [sgn4, bph]
  | _ =>
    simp only [sstep]
    rw [hstep_zero_one]
    rfl

variable {L : Type}

theorem sback_congr (β had ph dg a : L → Bool) {F G : L → Fault} {P : List (L × Op Q)}
    (h : ∀ x ∈ P, ∀ w, sstep (β x.1) (had x.1) (ph x.1) (dg x.1) (a x.1) x.2 (F x.1) w =
      sstep (β x.1) (had x.1) (ph x.1) (dg x.1) (a x.1) x.2 (G x.1) w) (W : PW Q) :
    sback β had ph dg a F P W = sback β had ph dg a G P W := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [sback_cons, sback_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    rcases sback β had ph dg a G P W with _ | w
    · rfl
    · exact h x List.mem_cons_self w

theorem sback_one (β had ph dg : L → Bool) (P : List (L × Op Q)) :
    sback β had ph dg (fun _ => false) 0 P (some (0, 0, 0)) = some (0, 0, 0) := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [sback_cons, ih, Option.bind_some]
    exact sstep_zero_one _ _ _ _ _

end Gauge

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The record of the Pauli frame** of the faults `F` (the outcome flips they cause). -/
def frec (F : C.L → Fault) : C.L → Bool :=
  crec C.basis (frun C.basis C.had C.ph F C.prog 0)

/-- **The frame lemma**: with the Pauli faults `F`, the record distribution is the ideal one
shifted by the record of the Pauli frame of `F`. -/
theorem recDist_shift (F : C.L → Fault) :
    C.recDist F = fun r => C.recDist 0 (r + C.frec F) := by
  refine eq_of_fhat_eq fun a => Complex.ofReal_injective ?_
  rw [fhat_shift, Complex.ofReal_mul, C.fourier_recDist, C.fourier_recDist, heis, heis,
    sback_frame _ _ _ _ _ _ _ C.nodup, pmatO_addPh, chiR_eq_sg, phaseChar_sgn4]
  have hp : spair (frun C.basis C.had C.ph F C.prog 0) ((0, 0, 0) : PV C.Q) = false := by
    simp [spair]
    rfl
  rw [hp, Bool.add_false]
  simp only [Matrix.smul_apply, smul_eq_mul]
  rfl

/-- **Trivial faults change no probability.** -/
theorem recDist_gauge (F : C.L → Fault) (x : C.L → Bool) (op : C.L → Op C.Q)
    (hop : ∀ y ∈ C.prog, op y.1 = y.2) :
    C.recDist (fun l => F l + gaugeF (C.basis l) (op l) (x l)) = C.recDist F := by
  refine eq_of_fhat_eq fun a => Complex.ofReal_injective ?_
  have e : sback C.basis C.had C.ph C.dg a (fun l => F l + gaugeF (C.basis l) (op l) (x l))
      C.prog (some (0, 0, 0)) = sback C.basis C.had C.ph C.dg a F C.prog (some (0, 0, 0)) :=
    sback_congr C.basis C.had C.ph C.dg a (fun y hy w => by
      rw [hop y hy]
      exact sstep_gauge _ _ _ _ _ _ _ _ _) _
  rw [C.fourier_recDist, C.fourier_recDist, heis, heis, e]

theorem sum_recDist (F : C.L → Fault) : ∑ r, C.recDist F r = 1 := by
  have h := C.fourier_recDist F (fun _ => false)
  have h1 : fhat (C.recDist F) (fun _ => false) = ∑ r, C.recDist F r := by
    simp [fhat, chiR]
  rw [h1, heis, sback_frame _ _ _ _ _ _ _ C.nodup, sback_one] at h
  have hz : (fun _ => false : C.L → Bool) ⬝ᵥ crec C.basis (frun C.basis C.had C.ph F C.prog 0) +
      spair (frun C.basis C.had C.ph F C.prog 0) ((0, 0, 0) : PV C.Q) = false := by
    simp [spair, dotProduct]
  rw [hz, show sgn4 false = 0 from rfl, addPh_zero, pmatO_apply_zero] at h
  simp only [↓reduceIte, AddChar.map_zero_eq_one] at h
  exact_mod_cast h

variable [DecidableEq Out]

theorem bornLaw_nonneg (F : C.L → Fault) (x : Out) : 0 ≤ C.bornLaw F x :=
  Finset.sum_nonneg fun r _ => by split_ifs <;> simp [C.recDist_nonneg]

/-- The Born-rule outcome distribution is a probability distribution. -/
theorem isProbDist_bornLaw [Fintype Out] (F : C.L → Fault) : IsProbDist (C.bornLaw F) where
  nonneg := C.bornLaw_nonneg F
  sum_eq_one := by
    unfold bornLaw
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    exact C.sum_recDist F

theorem bornLaw_eq (F : C.L → Fault) (x : Out) :
    C.bornLaw F x = ∑ r, if C.readout r = x then C.recDist F r else 0 := rfl

end Circuit

/-! ### Waits on unprepared qubits -/

section Fix

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

theorem sstep_local {β h p d c : Bool} {op : Op Q} {f : Fault} {w w' : PV Q}
    (hw : sstep β h p d c op f w = some w') {q : Q} (hq : q ∉ op.supp) :
    w'.2.1 q = w.2.1 q ∧ w'.2.2 q = w.2.2 q := by
  obtain ⟨k, u, v⟩ := w
  by_cases hS : p = true ∧ opWait op = true
  · obtain ⟨hp, hwt⟩ := hS
    obtain ⟨q', rfl⟩ : ∃ q', op = .wait q' := by
      cases op with
      | wait q => exact ⟨q, rfl⟩
      | _ => simp [opWait] at hwt
    simp only [Op.supp, List.mem_singleton] at hq
    simp only [sstep, hp, ↓reduceIte, Option.some.injEq] at hw
    subst hw
    simp [sact, Function.update_of_ne hq]
  · have hn : p = false ∨ opWait op = false := by
      by_contra hc
      simp only [not_or, Bool.not_eq_false] at hc
      exact hS hc
    rw [sstep_of_not _ _ _ _ _ _ _ _ hn] at hw
    cases hb : hstep β h c op f (false, u, v) with
    | none => rw [hb] at hw; cases hw
    | some w'' =>
      rw [hb, liftW_some, Option.some.injEq] at hw
      subst hw
      exact hstep_local hb hq

theorem sstep_prep_clear {β h p d c : Bool} {q : Q} {f : Fault} {w w' : PV Q}
    (hw : sstep β h p d c (.prep q) f w = some w') : w'.2.1 q = false ∧ w'.2.2 q = false := by
  simp only [sstep] at hw
  cases hb : hstep β h c (.prep q) f (false, w.2.1, w.2.2) with
  | none => rw [hb] at hw; cases hw
  | some w'' =>
    rw [hb, liftW_some, Option.some.injEq] at hw
    subst hw
    exact hstep_prep_clear hb

theorem sstep_wait_plain {β d c : Bool} {q : Q} {f : Fault} {w w' : PV Q}
    (hw : sstep β false false d c (.wait q) f w = some w') : w'.2 = w.2 := by
  simp only [sstep, Bool.false_eq_true, ↓reduceIte] at hw
  cases hb : hstep β false c (.wait q) f (false, w.2.1, w.2.2) with
  | none => rw [hb] at hw; cases hw
  | some w'' =>
    rw [hb, liftW_some, Option.some.injEq] at hw
    subst hw
    exact hstep_wait_plain hb

theorem sstep_wait_eq_prep {β d c : Bool} {q : Q} {f : Fault} {w : PV Q} (hu : w.2.1 q = false)
    (hv : w.2.2 q = false) :
    sstep β false false d c (.wait q) f w = sstep β false false d c (.prep q) f w := by
  simp only [sstep, Bool.false_eq_true, ↓reduceIte]
  rw [hstep_wait_eq_prep hu hv]

variable [DecidableEq L]

omit [DecidableEq L] in
/-- **Turning the waits on unprepared qubits into preparations does not change the Heisenberg
evolution** of an operator `w₀` on the prepared qubits, which moreover acts only on the qubits
prepared before, if the Hadamard and phase gates act on prepared qubits. -/
theorem sback_fixP_apply (β had ph dg a : L → Bool) (F : L → Fault) (w₀ : PV Q) :
    ∀ (P : List (L × Op Q)) (S : Set Q) (T : Finset Q), S ⊆ ↑T →
      PrepFirstH (fun l => had l || ph l) S P →
      (∀ q ∉ S, q ∉ prepSet P → w₀.2.1 q = false ∧ w₀.2.2 q = false) →
      sback β had ph dg a F (fixP T P) (some w₀) =
        sback β had ph dg a F P (some w₀) ∧
      ∀ w, sback β had ph dg a F P (some w₀) = some w → ∀ q ∉ S,
        w.2.1 q = false ∧ w.2.2 q = false
  | [], S, T, _, _, hz => ⟨rfl, fun w hw q hq => by
      cases hw; exact hz q hq fun ⟨_, h⟩ => List.not_mem_nil h⟩
  | (l, op) :: P, S, T, hST, hP, hz => by
    have hz' : (∀ q, op ≠ .prep q) → ∀ q ∉ S, q ∉ prepSet P →
        w₀.2.1 q = false ∧ w₀.2.2 q = false := fun hop q h1 h2 => hz q h1 fun h =>
      (mem_prepSet_cons h).elim (hop q) h2
    cases op with
    | prep q =>
      obtain ⟨e, z⟩ := sback_fixP_apply β had ph dg a F w₀ P (insert q S) (insert q T)
        (by rw [Finset.coe_insert]; exact Set.insert_subset_insert hST) hP fun q' h1 h2 =>
          hz q' (fun h => h1 (Set.mem_insert_of_mem _ h)) fun h => (mem_prepSet_cons h).elim
            (fun h => h1 (by cases h; exact Set.mem_insert _ _)) h2
      refine ⟨by simp only [fixP, sback_cons, e], fun w' hw' q' hq' => ?_⟩
      rw [sback_cons] at hw'
      cases hW : sback β had ph dg a F P (some w₀) with
      | none => rw [hW] at hw'; cases hw'
      | some w =>
        rw [hW, Option.bind_some] at hw'
        by_cases hqq : q' = q
        · subst hqq; exact sstep_prep_clear hw'
        · obtain ⟨h1, h2⟩ := sstep_local hw' (by simpa [Op.supp] using hqq)
          obtain ⟨z1, z2⟩ := z w hW q' (by simp [hqq, hq'])
          exact ⟨h1.trans z1, h2.trans z2⟩
    | cnot x y hxy =>
      obtain ⟨hx, hy, hP⟩ := hP
      obtain ⟨e, z⟩ := sback_fixP_apply β had ph dg a F w₀ P S T hST hP (hz' (by simp))
      refine ⟨by simp only [fixP, sback_cons, e], fun w' hw' q' hq' => ?_⟩
      rw [sback_cons] at hw'
      cases hW : sback β had ph dg a F P (some w₀) with
      | none => rw [hW] at hw'; cases hw'
      | some w =>
        rw [hW, Option.bind_some] at hw'
        have hq2 : q' ∉ (Op.cnot x y hxy).supp := by
          simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or]
          exact ⟨fun h => hq' (h ▸ hx), fun h => hq' (h ▸ hy)⟩
        obtain ⟨h1, h2⟩ := sstep_local hw' hq2
        obtain ⟨z1, z2⟩ := z w hW q' hq'
        exact ⟨h1.trans z1, h2.trans z2⟩
    | meas q =>
      obtain ⟨hq, hP⟩ := hP
      obtain ⟨e, z⟩ := sback_fixP_apply β had ph dg a F w₀ P S T hST hP (hz' (by simp))
      refine ⟨by simp only [fixP, sback_cons, e], fun w' hw' q' hq' => ?_⟩
      rw [sback_cons] at hw'
      cases hW : sback β had ph dg a F P (some w₀) with
      | none => rw [hW] at hw'; cases hw'
      | some w =>
        rw [hW, Option.bind_some] at hw'
        obtain ⟨h1, h2⟩ := sstep_local (q := q') hw' (by
          simp only [Op.supp, List.mem_singleton]; exact fun h => hq' (h ▸ hq))
        obtain ⟨z1, z2⟩ := z w hW q' hq'
        exact ⟨h1.trans z1, h2.trans z2⟩
    | wait q =>
      obtain ⟨hH, hP⟩ := hP
      have zW : ∀ w, sback β had ph dg a F ((l, Op.wait q) :: P) (some w₀) = some w →
          ∀ q ∉ S, w.2.1 q = false ∧ w.2.2 q = false := by
        obtain ⟨-, z⟩ := sback_fixP_apply β had ph dg a F w₀ P S T hST hP (hz' (by simp))
        intro w' hw' q' hq'
        rw [sback_cons] at hw'
        cases hW : sback β had ph dg a F P (some w₀) with
        | none => rw [hW] at hw'; cases hw'
        | some w =>
          rw [hW, Option.bind_some] at hw'
          obtain ⟨z1, z2⟩ := z w hW q' hq'
          cases hh : (had l || ph l)
          · simp only [Bool.or_eq_false_iff] at hh
            rw [hh.1, hh.2] at hw'
            rw [sstep_wait_plain hw']
            exact ⟨z1, z2⟩
          · have hqS := hH hh
            obtain ⟨h1, h2⟩ := sstep_local (q := q') hw' (by
              simp only [Op.supp, List.mem_singleton]; exact fun h => hq' (h ▸ hqS))
            exact ⟨h1.trans z1, h2.trans z2⟩
      refine ⟨?_, zW⟩
      simp only [fixP]
      split_ifs with hqT
      · obtain ⟨e, -⟩ := sback_fixP_apply β had ph dg a F w₀ P S T hST hP (hz' (by simp))
        simp only [sback_cons, e]
      · obtain ⟨e, z⟩ := sback_fixP_apply β had ph dg a F w₀ P S (insert q T)
          (hST.trans (by simp)) hP (hz' (by simp))
        have hqS : q ∉ S := fun h => hqT (hST h)
        have hh : (had l || ph l) = false := by
          cases hh : (had l || ph l)
          · rfl
          · exact absurd (hH hh) hqS
        simp only [Bool.or_eq_false_iff] at hh
        simp only [sback_cons, e]
        cases hW : sback β had ph dg a F P (some w₀) with
        | none => rfl
        | some w =>
          simp only [Option.bind_some, hh.1, hh.2]
          obtain ⟨z1, z2⟩ := z w hW q hqS
          exact (sstep_wait_eq_prep z1 z2).symm

omit [DecidableEq L] in
/-- `sback_fixP_apply` for the identity. -/
theorem sback_fixP (β had ph dg a : L → Bool) (F : L → Fault) (P : List (L × Op Q)) (S : Set Q)
    (T : Finset Q) (hST : S ⊆ ↑T) (hP : PrepFirstH (fun l => had l || ph l) S P) :
    sback β had ph dg a F (fixP T P) (some (0, 0, 0)) =
        sback β had ph dg a F P (some (0, 0, 0)) ∧
      ∀ w, sback β had ph dg a F P (some (0, 0, 0)) = some w → ∀ q ∉ S,
        w.2.1 q = false ∧ w.2.2 q = false :=
  sback_fixP_apply β had ph dg a F (0, 0, 0) P S T hST hP fun _ _ _ => ⟨rfl, rfl⟩

end Fix

namespace Circuit

variable {Out : Type}

/-- The Hadamard and phase gates of a circuit (the flagged waits). -/
def gates (C : Circuit Out) (l : C.L) : Bool :=
  C.had l || C.ph l

/-- **`C` with its waits on unprepared qubits turned into preparations** (the Hadamard and phase
gates act on prepared qubits and are unchanged). -/
def fixC (C : Circuit Out) : Circuit Out where
  toCircuit := CSSTower.fixC C.toCircuit
  had := C.had
  ph := C.ph
  dg := C.dg

theorem fixC_prog (C : Circuit Out) : (fixC C).prog = fixP ∅ C.prog := rfl

/-- **Turning the waits on unprepared qubits into preparations changes no probability**, if the
Hadamard and phase gates act on prepared qubits. -/
theorem recDist_fixC (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog) (F : C.L → Fault) :
    (fixC C).recDist F = C.recDist F := by
  refine eq_of_fhat_eq fun a => Complex.ofReal_injective ?_
  have h1 := (fixC C).fourier_recDist F a
  have h2 := C.fourier_recDist F a
  refine h1.trans (Eq.trans ?_ h2.symm)
  change pmatO (sback C.basis C.had C.ph C.dg a F (fixP ∅ C.prog) (some (0, 0, 0))) 0 0 = _
  rw [(sback_fixP C.basis C.had C.ph C.dg a F C.prog ∅ ∅ (by simp) hC).1]
  rfl

theorem bornLaw_fixC [DecidableEq Out] (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    (F : C.L → Fault) : (fixC C).bornLaw F = C.bornLaw F := by
  funext x
  change (∑ r, if C.readout r = x then (fixC C).recDist F r else 0) = _
  rw [C.recDist_fixC hC]
  rfl

/-! ### Embedding CSS circuits into `STower.Circuit` -/

section Embed

variable {Out : Type}

/-- **A CSS circuit as a Clifford circuit**: no location is a Hadamard or a phase gate. It is
reducible, so that its slice of a controlled circuit unfolds. -/
abbrev ofCSS (C : CSSTower.Circuit Out) : STower.Circuit Out where
  toHCircuit := { toCircuit := C, had := fun _ => false }
  ph := fun _ => false
  dg := fun _ => false

theorem skraus_ofCSS {Q : Type} [Fintype Q] [DecidableEq Q] (β : Bool) (op : Op Q) (f : Fault)
    (m : Bool) :
    skraus β false false false op f m = kraus β op f m := by
  cases op <;> rfl

theorem skprod_ofCSS {L Q : Type} [Fintype Q] [DecidableEq Q] (β : L → Bool) (F : L → Fault)
    (P : List (L × Op Q)) (m : L → Bool) :
    skprod β (fun _ => false) (fun _ => false) (fun _ => false) F P m = kprod β F P m := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih => rw [skprod_snoc, kprod_snoc, skraus_ofCSS, ih]

theorem ofCSS_branchProb (C : CSSTower.Circuit Out) (F : C.L → Fault) (m : C.L → Bool) :
    (ofCSS C).branchProb F m = C.branchProb F m := by
  change ∑ u, Complex.normSq (skprod C.basis (fun _ => false) (fun _ => false) (fun _ => false)
    F C.prog m u 0) = ∑ u, Complex.normSq (kprod C.basis F C.prog m u 0)
  rw [skprod_ofCSS]

/-- The Born-rule outcome distribution of `ofCSS C` coincides with that of `C`. -/
theorem ofCSS_bornLaw [DecidableEq Out] (C : CSSTower.Circuit Out) (F : C.L → Fault) :
    (ofCSS C).bornLaw F = C.bornLaw F := by
  funext x
  simp only [STower.Circuit.bornLaw, STower.Circuit.recDist, CSSTower.Circuit.bornLaw,
    ofCSS_branchProb]
  change ∑ r : C.L → Bool, (if C.readout r = x then
        ∑ m : C.L → Bool, if C.qrecord F m = r then C.branchProb F m else 0 else 0) =
      ∑ m with C.readout (C.qrecord F m) = x, C.branchProb F m
  have hcomm :
      ∑ r : C.L → Bool, (if C.readout r = x then
        ∑ m : C.L → Bool, if C.qrecord F m = r then C.branchProb F m else 0 else 0) =
      ∑ m : C.L → Bool, ∑ r : C.L → Bool,
        if C.readout r = x then (if C.qrecord F m = r then C.branchProb F m else 0) else 0 := by
    rw [Finset.sum_comm]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  rw [hcomm, sum_filter]
  refine sum_congr rfl fun m _ => ?_
  rw [sum_eq_single (C.qrecord F m)]
  · simp
  · intro r _ hne
    simp [Ne.symm hne]
  · simp

end Embed

end Circuit

/-! ### The noisy circuit -/

variable {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **The noisy Clifford circuit**: a realization confined to the fault path `Φ` is a Pauli fault
at every location of `Φ`; its outcome distribution is the Born rule (`Circuit.bornLaw`); the ideal
outcome distribution is the Born rule without faults. -/
noncomputable def snoisy (C : Circuit Out) : NoisyCircuit C.L Out :=
  .ofFaults C.bornLaw C.isProbDist_bornLaw

theorem snoisy_out (C : Circuit Out) {Φ : Finset C.L} (F : (snoisy C).Real Φ) :
    (snoisy C).out F = C.bornLaw F.val := rfl

theorem snoisy_ideal (C : Circuit Out) : (snoisy C).ideal = C.bornLaw 0 := rfl

end STower
