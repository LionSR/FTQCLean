/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SteaneEncoderCircuit

/-!
# QICLean verification circuit and accepted Steane ancillas

Two banks are prepared on the same clock. The seven verifier CNOTs execute in increasing
wire order. Parallel destructive Z measurement consumes the verifier half of every site
and leaves the candidate half. Acceptance is a classical predicate on the actual record.

The physical fault address, its support and the extra Kraus factor for that address come
from `Ancilla.Location`. QICLean evaluates this fixed fault path. Choice of a fault set,
its probability and the classical decision to retry are external to this instrument.
-/

open Matrix Finset QuantumCircuit ManyBody FTQCLean.Semantics

namespace Steane713.Ancilla.QIC

noncomputable def encoder := Hclock :: encoderGates.map CXclock

noncomputable def encoderFault (b : Bool) (l : EncoderLoc) (F : l.Error) : List Clock :=
  match l with
  | .prep i => errorClock b (.prep i) F :: encoder
  | .hadamardOrWait i => Hclock :: errorClock b (.hadamardOrWait i) F :: encoderGates.map CXclock
  | .cnotOrWait n slot =>
    let k := n.val + 1
    Hclock :: ((encoderGates.take k).map CXclock ++
      errorClock b (.cnotOrWait n slot) F :: (encoderGates.drop k).map CXclock)

abbrev vacuum : Ket := Pi.single 0 1
noncomputable abbrev encoded := cnotLayer encoderGates (hadamards.col 0)

theorem encoder_run (u v : Ket) : Runs encoder (product u v)
    (product (cnotLayer encoderGates (hadamards *ᵥ u))
      (cnotLayer encoderGates (hadamards *ᵥ v))) :=
  Runs.cons (Hclock_run u v) (CX_run _ cnots_distinct _ _)

theorem prepare_zero : Runs encoder (product vacuum vacuum) (product zeroKet zeroKet) := by
  simpa only [vacuum, Matrix.mulVec_single_one, encoder_ideal] using encoder_run vacuum vacuum

private theorem cnot_split (k : ℕ) (v : Ket) :
    cnotLayer (encoderGates.drop k) (cnotLayer (encoderGates.take k) v) =
      cnotLayer encoderGates v := by
  funext x
  change v _ = v _
  exact congrArg v (by simp [before, ← List.foldr_append])

theorem encoder_fault_run (b : Bool) (l : EncoderLoc) (F : l.Error) :
    Runs (encoderFault b l F) (product vacuum vacuum)
      (if b then product encoded (damagedEncoder l F) else
        product (damagedEncoder l F) encoded) := by
  have take (k : ℕ) := CX_run (encoderGates.take k)
    (fun g hg => cnots_distinct g (List.mem_of_mem_take hg))
  have drop (k : ℕ) := CX_run (encoderGates.drop k)
    (fun g hg => cnots_distinct g (List.mem_of_mem_drop hg))
  cases l with
  | prep i =>
    cases b <;> simp only [encoderFault] <;>
      apply Runs.cons (fun j => errorClock_run _ _ F vacuum vacuum j)
    · simpa [vacuum, damagedEncoder, encoded] using encoder_run (F.val.col 0) vacuum
    · simpa [vacuum, damagedEncoder, encoded] using encoder_run vacuum (F.val.col 0)
  | hadamardOrWait i =>
    cases b <;> simp only [encoderFault] <;> apply Runs.cons (Hclock_run vacuum vacuum) <;>
      apply Runs.cons (fun j => errorClock_run _ _ F _ _ j) <;>
      simpa only [Bool.false_eq_true, ↓reduceIte, vacuum, Matrix.mulVec_single_one,
        damagedEncoder, encoded] using
        CX_run encoderGates cnots_distinct _ _
  | cnotOrWait n k =>
    let v := cnotLayer (encoderGates.take (n.val + 1)) (hadamards.col 0)
    cases b <;> simp only [encoderFault] <;> apply Runs.cons (Hclock_run vacuum vacuum) <;>
      apply Runs.append (take (n.val + 1) _ _) <;>
      apply Runs.cons (fun j => errorClock_run _ _ F _ _ j)
    · simpa [v, vacuum, damagedEncoder, encoded, cnot_split] using drop (n.val + 1) (F.val *ᵥ v) v
    · simpa [v, vacuum, damagedEncoder, encoded, cnot_split] using drop (n.val + 1) v (F.val *ᵥ v)

theorem delta_product {ι α : Type} [Fintype ι] [DecidableEq α]
    (u v : ι → α) : (∏ j, if u j = v j then (1 : ℂ) else 0) = if u = v then 1 else 0 := by
  classical
  by_cases h : u = v
  · simp [h]
  · obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

/-- Both banks initialize their physical qubits in parallel from trivial input systems. -/
noncomputable def init : Layer geometry KrausGate (fun _ => Unit) PairSystem :=
  Layer.ofOnsite (fun _ => KrausFamily.single
    (Matrix.of fun q (_ : Unit) => if q = (0 : Cell) then (1 : ℂ) else 0))

def initIndex : init.Index :=
  ⟨fun b => (Finset.notMem_empty _ b.property).elim, fun _ => ()⟩

theorem init_ket (i : init.Index) :
    (init.kraus KrausGate.ev i).col (fun _ => ()) = product vacuum vacuum := by
  unfold init at i ⊢
  rw [Layer.kraus_ofOnsite]
  funext p
  change (∏ j, if p j = (0 : Joint) j then (1 : ℂ) else 0) = _
  rw [delta_product]
  have he : p = 0 ↔ (fun j => (p j).1) = (0 : Word) ∧ (fun j => (p j).2) = (0 : Word) := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨hx,hz⟩; exact funext fun j => Prod.ext (congrFun hx j) (congrFun hz j)
  simp only [product, vacuum, Pi.single_apply, he]
  split_ifs <;> simp_all

private def bitPair (p : Cell) (b : Bool) : F2 := if b then p.2 else p.1

/-- The bridge's local Clifford CNOT, now acting across the banks within one column. -/
noncomputable def checkCX : Matrix Cell Cell ℂ :=
  let g := CliffordGate.CNOT false true Bool.false_ne_true
  ((StabGate.cliffLayer g).kraus StabGate.ev default).submatrix bitPair bitPair

theorem checkCX_entry (p q : Cell) : checkCX p q = if q = cx p then 1 else 0 := by
  simp only [checkCX, StabGate.kraus_cliffLayer, CliffordGate.toMatrix, Clifford.cnot,
    Matrix.submatrix_apply, Matrix.of_apply]
  have he : bitPair p = Function.update (bitPair q) true (q.2 + q.1) ↔ p = cx q := by
    constructor
    · intro h
      exact Prod.ext (by simpa [bitPair, cx] using congrFun h false)
        (by simpa [bitPair, cx] using congrFun h true)
    · rintro rfl
      funext b
      cases b <;> simp [bitPair, cx]
  have hi : p = cx q ↔ q = cx p := ⟨fun h => by simp [h], fun h => by simp [h]⟩
  change (if bitPair p = Function.update (bitPair q) true (q.2 + q.1) then _ else _) = _
  simp only [he, hi]

noncomputable def checkClock (i : Wire) := onsite fun j => if j = i then checkCX else 1

theorem checkClock_run (i : Wire) (v : JointKet) (k : (checkClock i).layer.Index) :
    (checkClock i).layer.kraus KrausGate.ev k *ᵥ v = couple {i} v := by
  have hm := onsite_kraus (fun j => if j = i then checkCX else 1) k
  rw [show (checkClock i).layer.kraus KrausGate.ev k = _ from hm]
  funext p
  let dst : Joint := fun j => flipAt {i} j (p j)
  have entry (q : Joint) : (Matrix.piKronecker (fun j => if j = i then checkCX else 1)) p q =
      if q = dst then 1 else 0 := by
    rw [← delta_product q dst, Matrix.piKronecker_apply]
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j = i
    · subst j; simp [dst, flipAt, checkCX_entry]
    · simp [h, dst, flipAt, Matrix.one_apply, @eq_comm _ (q j) (p j)]
  change (∑ q, _ * v q) = v dst
  simp only [entry, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

noncomputable def checks (s : Finset Wire) := (s.sort (· ≤ ·)).map checkClock

theorem checks_run (s : Finset Wire) (v : JointKet) : Runs (checks s) v (couple s v) := by
  have aux (ls : List Wire) (hn : ls.Nodup) (w : JointKet) :
      Runs (ls.map checkClock) w (couple ls.toFinset w) := by
    induction ls generalizing w with
    | nil =>
      have eq : couple ∅ w = w := by funext p; simp [couple, flipAt]
      simpa only [List.map_nil, List.toFinset_nil, eq] using Runs.nil w
    | cons i ls ih =>
      have hi := List.nodup_cons.mp hn
      have eq : couple ls.toFinset (couple {i} w) = couple (i :: ls).toFinset w := by
        funext p
        apply congrArg w
        funext j
        by_cases h : j = i
        · subst j; simp [flipAt, hi.1]
        · simp [flipAt, h]
      rw [← eq]
      exact Runs.cons (checkClock_run i w) (ih hi.2 _)
  simpa only [checks, Finset.sort_toFinset] using aux (s.sort (· ≤ ·)) (s.sort_nodup _) v

/-- A check fault is a single local Kraus factor on a candidate/verifier pair. For an
idle or readout address the other tensor factor is the identity by `CheckLoc.pairOp`. -/
noncomputable def checkError (i : Wire) (F : Matrix Cell Cell ℂ) : Clock where
  layer := Layer.single ({i} : Finset Wire) (KrausFamily.single (Matrix.of fun p q =>
    F (p ⟨i, mem_singleton_self _⟩) (q ⟨i, mem_singleton_self _⟩)))
  index := ⟨fun b => by obtain ⟨b,h⟩ := b; obtain rfl := Finset.mem_singleton.mp h; exact (),
    fun _ => ()⟩
  only p := by
    apply Prod.ext _ (funext fun _ => @Subsingleton.elim Unit _ _ _)
    funext b
    obtain ⟨b,h⟩ := b
    obtain rfl := Finset.mem_singleton.mp h
    rfl


theorem checkError_run (i : Wire) (F : Matrix Cell Cell ℂ) (v : JointKet)
    (k : (checkError i F).layer.Index) :
    (checkError i F).layer.kraus KrausGate.ev k *ᵥ v = pairAt i F v := by
  have hk := Layer.kraus_single (Γ := geometry) (X := PairSystem) KrausGate.ev {i}
    (KrausFamily.single (Matrix.of fun p q =>
      F (p ⟨i, mem_singleton_self _⟩) (q ⟨i, mem_singleton_self _⟩))) k
  funext p
  have entry (q : Joint) : (checkError i F).layer.kraus KrausGate.ev k p q =
      ∑ u : Cell, if Function.update p i u = q then F (p i) u else 0 := by
    rw [show (checkError i F).layer.kraus KrausGate.ev k = _ from hk, place_apply]
    have test (u : Cell) : Function.update p i u = q ↔ u = q i ∧ ∀ j ≠ i, p j = q j := by
      constructor
      · rintro rfl; simp +contextual [Function.update_of_ne]
      · rintro ⟨rfl,h⟩; funext j
        by_cases hj : j = i <;> simp [hj, Function.update_of_ne, h]
    split_ifs with h
    · have ht (u : Cell) : Function.update p i u = q ↔ u = q i :=
        ⟨fun he => ((test u).mp he).1, fun he => (test u).mpr
          ⟨he, fun j hn => h j (fun hj => hn (mem_singleton.mp hj))⟩⟩
      simp only [ht, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
      rfl
    · symm
      apply Finset.sum_eq_zero
      intro u _
      apply ite_eq_right
      intro he
      exact h fun j hj => ((test u).mp he).2 j (fun eq => hj (mem_singleton.mpr eq))
  change (∑ q : Joint, _ * v q) = ∑ u : Cell, F (p i) u * v (Function.update p i u)
  simp only [entry, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

noncomputable def checkFault (l : CheckLoc) (F : l.Error) : List Clock :=
  checks l.laterᶜ ++ checkError l.wire (l.pairOp F) :: checks l.later

theorem check_fault_run (l : CheckLoc) (F : l.Error) (v : JointKet) :
    Runs (checkFault l F) v (couple l.later (pairAt l.wire (l.pairOp F) (couple l.laterᶜ v))) :=
  (checks_run _ _).append (Runs.cons (checkError_run _ _ _) (checks_run _ _))

/-- The onsite instrument consumes the verifier bit by a computational-basis bra,
leaving the candidate bit on the output wire. -/
def detector : KrausFamily Cell F2 :=
  ⟨F2, fun b => Matrix.of fun a q => if q = (a,b) then 1 else 0⟩

noncomputable def measureLayer : Layer geometry KrausGate PairSystem (fun _ => F2) :=
  Layer.ofOnsite (fun _ => detector)

def raw (i : measureLayer.Index) : Word :=
  fun j => i.2 ⟨j, by simp [measureLayer, Layer.ofOnsite]⟩

def measureIndex (m : Word) : measureLayer.Index :=
  ⟨fun j => (Finset.notMem_empty _ j.property).elim, fun j => m j.val⟩

theorem measure_run (k : measureLayer.Index) (v : JointKet) :
    measureLayer.kraus KrausGate.ev k *ᵥ v = read (raw k) v := by
  have hk := Layer.kraus_ofOnsite (Γ := geometry) KrausGate.ev (fun _ => detector) k
  rw [show measureLayer.kraus KrausGate.ev k = _ from hk]
  funext x
  change (∑ q : Joint, (∏ j, if q j = config x (raw k) j then (1 : ℂ) else 0) * v q) = _
  simp only [delta_product, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
  rfl

noncomputable def clocks : Attempt → List Clock
  | .ideal => encoder ++ checks univ
  | .faulty (.encode b l) F => encoderFault b l F ++ checks univ
  | .faulty (.check l) F => encoder ++ checkFault l F

/-- The two boundary layers and seventeen ideal body layers give nineteen clock
ticks. The fault path has exactly one extra matrix factor at the charged location. -/
theorem clock_count (a : Attempt) :
    (clocks a).length + 2 = (match a with | .ideal => 19 | .faulty .. => 20) := by
  have len : encoderGates.length = 9 := rfl
  cases a with
  | ideal => simp [clocks, encoder, checks, len]
  | faulty l F =>
    cases l with
    | encode b l =>
      cases l <;> simp [clocks, encoder, encoderFault, checks, len]
      omega
    | check l =>
      have h := l.later.card_compl_add_card
      simp only [Fintype.card_fin] at h
      simp [clocks, encoder, checkFault, checks, len]
      omega

private noncomputable def beforeMeasure : Attempt → JointKet
  | .ideal => couple univ (product encoded encoded)
  | .faulty (.encode b l) F => couple univ (if b then product encoded (damagedEncoder l F)
      else product (damagedEncoder l F) encoded)
  | .faulty (.check l) F => couple l.later
      (pairAt l.wire (l.pairOp F) (couple l.laterᶜ (product encoded encoded)))

/-- The executable native circuit for a single attempted preparation, including its raw
instrument. The input has dimension one and the output consists of seven qubits. -/
noncomputable def factoryWith (cs : List Clock) : QuantumCircuit.Circuit geometry KrausGate
    (fun _ => Unit) (fun _ => F2) :=
  .step init fun _ => (schedule cs).comp (.ofLayer measureLayer)

noncomputable def rawWith (cs : List Clock) (p : (factoryWith cs).Index) : Word :=
  raw (((schedule cs).compIndexEquiv (.ofLayer measureLayer) p.2).2.1)

noncomputable def pathWith (cs : List Clock) (m : Word) : (factoryWith cs).Index :=
  ⟨initIndex, ((schedule cs).compIndexEquiv (.ofLayer measureLayer)).symm
    ⟨scheduleIndex _, ⟨measureIndex m, ()⟩⟩⟩

@[simp] theorem rawWith_pathWith (cs : List Clock) (m : Word) : rawWith cs (pathWith cs m) = m := by
  simp only [rawWith, pathWith, Equiv.apply_symm_apply]
  rfl

/-- There is precisely one path per seven-bit verifier record. In particular the
amplitude formula does not hide any multiplicity of Kraus paths. -/
noncomputable def equivWith (cs : List Clock) : (factoryWith cs).Index ≃ Word where
  toFun := rawWith cs
  invFun := pathWith cs
  right_inv := rawWith_pathWith cs
  left_inv p := by
    obtain ⟨i,p⟩ := p
    have hi : i = initIndex := Prod.ext
      (funext fun b => (Finset.notMem_empty _ b.property).elim)
      (funext fun _ => @Subsingleton.elim Unit _ _ _)
    subst i
    apply congrArg (Sigma.mk initIndex)
    apply ((schedule cs).compIndexEquiv (.ofLayer measureLayer)).injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext (scheduleIndex_unique _ _).symm
    let k := (((schedule cs).compIndexEquiv (.ofLayer measureLayer)) p).2
    change (⟨measureIndex (raw k.1), ()⟩ : (Circuit.ofLayer measureLayer).Index) = k
    obtain ⟨r,t⟩ := k
    have he : measureIndex (raw r) = r := Prod.ext
      (funext fun b => (Finset.notMem_empty _ b.property).elim) (funext fun _ => rfl)
    exact Sigma.ext he (by cases t; rfl)

/-- The noisy history and the single-location instrument use the same physical
preparation and measurement layers and the same indexing of all raw rows. -/
theorem factoryWith_kraus (cs : List Clock) (w : JointKet) (run : Runs cs (product vacuum vacuum) w)
    (p : (factoryWith cs).Index) :
    ((factoryWith cs).kraus KrausGate.ev p).col (fun _ => ()) = read (rawWith cs p) w := by
  let q := (schedule cs).compIndexEquiv (.ofLayer measureLayer) p.2
  have first := Circuit.kraus_comp KrausGate.ev (schedule cs) (.ofLayer measureLayer) p.2
  change (_ * init.kraus KrausGate.ev p.1).col _ = _
  rw [Matrix.col_mul_eq_mulVec_col, init_ket, first, ← Matrix.mulVec_mulVec,
    Circuit.kraus_ofLayer, measure_run]
  exact congrArg (read (rawWith cs p)) (run q.1)

noncomputable abbrev factory (a : Attempt) := factoryWith (clocks a)
noncomputable abbrev record (a : Attempt) := rawWith (clocks a)
noncomputable abbrev path (a : Attempt) := pathWith (clocks a)
noncomputable abbrev recordEquiv (a : Attempt) := equivWith (clocks a)

@[simp] theorem record_path (a : Attempt) (m : Word) : record a (path a m) = m :=
  rawWith_pathWith _ _

/-- Exact, unnormalized equality for every native circuit path, including rejected and
zero-amplitude records. The conditional input operator can be arbitrary at the one
specified fault location. -/
theorem factory_kraus (a : Attempt) (p : (factory a).Index) :
    ((factory a).kraus KrausGate.ev p).col (fun _ => ()) = a.output (record a p) := by
  have clean : Runs encoder (product vacuum vacuum) (product encoded encoded) := by
    simpa only [vacuum, Matrix.mulVec_single_one] using encoder_run vacuum vacuum
  trans read (record a p) (beforeMeasure a)
  · apply factoryWith_kraus (clocks a) (beforeMeasure a) _ p
    cases a with
    | ideal => exact clean.append (checks_run univ _)
    | faulty l F =>
      cases l with
      | encode b l => exact (encoder_fault_run b l F).append (checks_run univ _)
      | check l => exact clean.append (check_fault_run l F _)
  · cases a with
    | ideal => rfl
    | faulty l F => cases l with
      | encode b l => cases b <;> rfl
      | check l => rfl

theorem ideal_record (m : Word) :
    ((factory .ideal).kraus KrausGate.ev (path .ideal m)).col (fun _ => ()) =
      if accepts m then scale • zeroKet else 0 := by
  rw [factory_kraus, record_path]; exact ideal_records m

/-- A physical bit flip immediately before Z readout moves the raw record by that
bit, even for a rejected transcript. The surviving candidate retains its amplitude. -/
theorem flipped_record (i : Wire) (m : Word) :
    let F := Matrix.of fun x y : F2 => if y = x + 1 then (1 : ℂ) else 0
    let a := Attempt.faulty (.check (.readOrWait i true)) F
    ((factory a).kraus KrausGate.ev (path a m)).col (fun _ => ()) =
      zeroKet (Function.update m i (m i + 1)) • zeroKet := by
  dsimp only
  rw [factory_kraus, record_path]
  simp only [Attempt.output]
  rw [readout_amplitude]
  simp [Matrix.of_apply, ite_mul]

/-- Conditional first-order containment for the physical QICLean factory. -/
theorem accepted_fault (l : Location) (F : l.Error) (p : (factory (.faulty l F)).Index)
    (h : accepts (record (.faulty l F) p) = true) :
    ((factory (.faulty l F)).kraus KrausGate.ev p).col (fun _ => ()) ∈ oneError := by
  rw [factory_kraus]
  exact accepted_one_fault h l F

/-- Matrix blocks of a joint environment fault are contracted at one fixed address and
raw record. We keep their relative amplitudes through the native instrument. -/
theorem accepted_joint {I O : Type*} [Fintype I] {m : Word} (h : accepts m = true)
    (l : Location) (F : O → I → l.Error) (η : I → ℂ) (o : O) :
    (∑ t, η t • ((factory (.faulty l (F o t))).kraus KrausGate.ev
      (path (.faulty l (F o t)) m)).col (fun _ => ())) ∈ oneError := by
  simp only [factory_kraus, record_path]
  exact accepted_with_environment h l F η o

/-- First-success selection using the two actual QICLean paths. The retained candidate
already occupies the reported port. -/
theorem two_paths_first_success (a b : Attempt) (p : (factory a).Index) (q : (factory b).Index)
    (budget : a = .ideal ∨ b = .ideal) :
    let u := ((factory a).kraus KrausGate.ev p).col (fun _ => ())
    let v := ((factory b).kraus KrausGate.ev q).col (fun _ => ())
    product u v ≠ 0 →
      (firstAccepted (record a p) (record b q) = some false ∧ u ∈ oneError) ∨
      (firstAccepted (record a p) (record b q) = some true ∧ v ∈ oneError) := by
  simp only [factory_kraus]
  exact two_attempts_first_success a b _ _ budget

end Steane713.Ancilla.QIC
