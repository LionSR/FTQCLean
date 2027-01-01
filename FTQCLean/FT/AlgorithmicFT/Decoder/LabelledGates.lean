/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AlgorithmicFT.Decoder.Labelled

/-!
# Labelled stabilizer circuits: gate lists, measurement lists and carried operators

Computation rules for the forward propagation of `FT/AlgorithmicFT/Decoder/Labelled.lean` on the
pieces from which transversal circuits are assembled:

* lists of Clifford gates (`AFT.LOp.fwdS_gates`, `AFT.LOp.fwdR_gates`), and the action of a list
  of `CNOT`s whose controls are not targets (`AFT.LOp.apply_cnotGates`) and of a list of
  Hadamards on distinct qubits (`AFT.LOp.apply_hadGates`);
* measurements surrounded by a pair of identical faults, which flip the outcome and leave the
  state unchanged (`AFT.LOp.lflip_trips`), and bare measurements (`AFT.LOp.lflip_meass`);
* the carried operator of a deterministic parity: an invariant set
  (`AFT.LOp.fwd_of_inv`), and products of `Z`-type or `X`-type measured operators
  (`AFT.LOp.fwdR_ofZ`, `AFT.LOp.fwdR_ofX`).
-/

open Matrix Pauli

namespace AFT

namespace LOp

variable {ι Mech Lbl : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Lbl]

/-! ### Lists of gates -/

/-- A list of gates as labelled operations. -/
def gates (gs : List (CliffordGate ι)) : List (LOp ι Mech Lbl) :=
  gs.map LOp.gate

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem gates_append (gs hs : List (CliffordGate ι)) :
    (gates (gs ++ hs) : List (LOp ι Mech Lbl)) = gates gs ++ gates hs :=
  List.map_append

omit [DecidableEq Lbl] in
theorem fwdS_gates (e : Mech → F2) (gs : List (CliffordGate ι)) (P : Pauli ι) :
    fwdS e (gates gs : List (LOp ι Mech Lbl)) P.toSymp = (CliffordCircuit.apply gs P).toSymp := by
  induction gs generalizing P with
  | nil => rfl
  | cons g gs ih =>
    change fwdS e (gates gs) (g.toPauliAut.sympImage P.toSymp) = _
    rw [← sympImage_toSymp, ih, CliffordGate.toPauliAut_apply]
    rfl

theorem lflip_gates (e : Mech → F2) (gs : List (CliffordGate ι)) (s : Symp ι F2) :
    lflip e (gates gs : List (LOp ι Mech Lbl)) s = 0 := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih => exact ih _

omit [DecidableEq Lbl] in
theorem fwdR_gates (c : Lbl → F2) (gs : List (CliffordGate ι)) (R : Pauli ι) :
    fwdR c (gates gs : List (LOp ι Mech Lbl)) R = CliffordCircuit.apply gs R := by
  induction gs generalizing R with
  | nil => rfl
  | cons g gs ih =>
    change fwdR c (gates gs) (g.toPauliAut R) = _
    rw [ih, CliffordGate.toPauliAut_apply]
    rfl

omit [DecidableEq Lbl] in
theorem fwdOK_gates (c : Lbl → F2) (gs : List (CliffordGate ι)) (R : Pauli ι) :
    FwdOK c (gates gs : List (LOp ι Mech Lbl)) R := by
  induction gs generalizing R with
  | nil => trivial
  | cons g gs ih => exact ih _

theorem apply_append (gs hs : List (CliffordGate ι)) (P : Pauli ι) :
    CliffordCircuit.apply (gs ++ hs) P = CliffordCircuit.apply hs (CliffordCircuit.apply gs P) :=
  List.foldl_append

/-- The `CNOT`s of a list of (control, target) pairs; pairs with equal entries are skipped. -/
def cnotGates (l : List (ι × ι)) : List (CliffordGate ι) :=
  l.flatMap fun a => if h : a.1 ≠ a.2 then [CliffordGate.CNOT a.1 a.2 h] else []

/-- **A list of `CNOT`s whose controls are not targets** adds the `x` bits of the controls to the
targets and the `z` bits of the targets to the controls, without a sign. -/
theorem apply_cnotGates (l : List (ι × ι)) (hl : ∀ a ∈ l, ∀ b ∈ l, a.1 ≠ b.2) (P : Pauli ι) :
    CliffordCircuit.apply (cnotGates l) P =
      ⟨fun i => P.x i + (l.map fun a => if a.2 = i then P.x a.1 else 0).sum,
        fun i => P.z i + (l.map fun a => if a.1 = i then P.z a.2 else 0).sum, P.phase⟩ := by
  induction l generalizing P with
  | nil =>
    ext1 <;> simp [cnotGates, CliffordCircuit.apply]
  | cons a l ih =>
    have ha : a.1 ≠ a.2 := hl a (by simp) a (by simp)
    have hl' : ∀ a ∈ l, ∀ b ∈ l, a.1 ≠ b.2 := fun x hx y hy =>
      hl x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have hstep : cnotGates (a :: l) = [CliffordGate.CNOT a.1 a.2 ha] ++ cnotGates l := by
      simp [cnotGates, ha]
    rw [hstep, apply_append, ih hl']
    have h1 : CliffordCircuit.apply [CliffordGate.CNOT a.1 a.2 ha] P = cnotFun a.1 a.2 P := rfl
    rw [h1]
    ext1
    · funext i
      simp only [cnotFun, List.map_cons, List.sum_cons]
      have hx : ∀ b ∈ l, (if b.2 = i then Function.update P.x a.2 (P.x a.2 + P.x a.1) b.1 else 0)
          = if b.2 = i then P.x b.1 else 0 := by
        intro b hb
        have : b.1 ≠ a.2 := hl b (List.mem_cons_of_mem _ hb) a (by simp)
        simp [Function.update_of_ne this]
      rw [List.map_congr_left hx]
      by_cases hi : a.2 = i
      · subst hi
        simp only [Function.update_self, ite_true]
        abel
      · simp only [Function.update_of_ne (Ne.symm hi), hi, ite_false, zero_add]
    · funext i
      simp only [cnotFun, List.map_cons, List.sum_cons]
      have hz : ∀ b ∈ l, (if b.1 = i then Function.update P.z a.1 (P.z a.1 + P.z a.2) b.2 else 0)
          = if b.1 = i then P.z b.2 else 0 := by
        intro b hb
        have : b.2 ≠ a.1 := (hl a (by simp) b (List.mem_cons_of_mem _ hb)).symm
        simp [Function.update_of_ne this]
      rw [List.map_congr_left hz]
      by_cases hi : a.1 = i
      · subst hi
        simp only [Function.update_self, ite_true]
        abel
      · simp only [Function.update_of_ne (Ne.symm hi), hi, ite_false, zero_add]
    · rfl

/-- The Hadamards on a list of qubits. -/
def hadGates (S : List ι) : List (CliffordGate ι) :=
  S.map CliffordGate.H

/-- **Hadamards on distinct qubits** exchange the `x` and `z` bits of those qubits. -/
theorem apply_hadGates (S : List ι) (hS : S.Nodup) (P : Pauli ι) :
    CliffordCircuit.apply (hadGates S) P =
      ⟨fun i => if i ∈ S then P.z i else P.x i, fun i => if i ∈ S then P.x i else P.z i,
        P.phase + (S.map fun i => F2.toPhase (P.x i * P.z i)).sum⟩ := by
  induction S generalizing P with
  | nil => ext1 <;> simp [hadGates, CliffordCircuit.apply]
  | cons j S ih =>
    obtain ⟨hj, hS⟩ := List.nodup_cons.1 hS
    have hstep : hadGates (j :: S) = [CliffordGate.H j] ++ hadGates S := rfl
    rw [hstep, apply_append, ih hS]
    have h1 : CliffordCircuit.apply [CliffordGate.H j] P = hadamardFun j P := rfl
    rw [h1]
    have hx : ∀ i ∈ S, (hadamardFun j P).x i = P.x i := fun i hi => by
      simp [hadamardFun, Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi))]
    have hz : ∀ i ∈ S, (hadamardFun j P).z i = P.z i := fun i hi => by
      simp [hadamardFun, Function.update_of_ne (show i ≠ j from fun h => hj (h ▸ hi))]
    ext1
    · funext i
      by_cases hi : i ∈ S
      · simp [hi, hz i hi]
      · by_cases hij : i = j
        · subst hij; simp [hi, hadamardFun]
        · simp [hi, hij, hadamardFun]
    · funext i
      by_cases hi : i ∈ S
      · simp [hi, hx i hi]
      · by_cases hij : i = j
        · subst hij; simp [hi, hadamardFun]
        · simp [hi, hij, hadamardFun]
    · simp only [List.map_cons, List.sum_cons]
      rw [List.map_congr_left (fun i hi => by rw [hx i hi, hz i hi])]
      simp only [hadamardFun]
      abel

/-! ### Measurements between two identical faults, and bare measurements -/

/-- The measurement of `P` with label `ℓ`, between two copies of the fault `E` of the mechanism
`μ`: the mechanism flips the outcome when `E` anticommutes with `P` and leaves the state
unchanged. -/
def trip (ℓ : Lbl) (P : Pauli ι) (μ : Mech) (E : Pauli ι) : List (LOp ι Mech Lbl) :=
  [fault μ E, meas ℓ P, fault μ E]

/-- A family of `trip`s. -/
def trips {α : Type*} (L : List α) (f : α → Lbl × Pauli ι × Mech × Pauli ι) :
    List (LOp ι Mech Lbl) :=
  L.flatMap fun a => trip (f a).1 (f a).2.1 (f a).2.2.1 (f a).2.2.2

/-- A family of bare measurements. -/
def meass {α : Type*} (L : List α) (f : α → Lbl × Pauli ι) : List (LOp ι Mech Lbl) :=
  L.map fun a => meas (f a).1 (f a).2

omit [Fintype ι] [DecidableEq ι] in
theorem smul_add_smul_self (a : F2) (v : Symp ι F2) : a • v + a • v = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero ((a • v) i)

omit [DecidableEq Lbl] in
theorem fwdS_trips {α : Type*} (e : Mech → F2) (L : List α)
    (f : α → Lbl × Pauli ι × Mech × Pauli ι) (s : Symp ι F2) : fwdS e (trips L f) s = s := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    change fwdS e (trips L f) (s + _ + _) = s
    rw [ih, add_assoc, smul_add_smul_self, add_zero]

theorem lflip_trips {α : Type*} (e : Mech → F2) (L : List α)
    (f : α → Lbl × Pauli ι × Mech × Pauli ι) (s : Symp ι F2) :
    lflip e (trips L f) s = (L.map fun a => Pi.single (f a).1
      (Symp.form s (f a).2.1.toSymp + e (f a).2.2.1 * Symp.form (f a).2.2.2.toSymp
        (f a).2.1.toSymp)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    have h : trips (a :: L) f = trip (f a).1 (f a).2.1 (f a).2.2.1 (f a).2.2.2 ++ trips L f :=
      rfl
    have h2 : fwdS e (trip (f a).1 (f a).2.1 (f a).2.2.1 (f a).2.2.2) s = s := by
      change s + _ + _ = s
      rw [add_assoc, smul_add_smul_self, add_zero]
    rw [h, lflip_append, h2, ih]
    simp only [List.map_cons, List.sum_cons]
    congr 1
    change Pi.single _ _ + 0 = _
    rw [add_zero, LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left]

omit [DecidableEq Lbl] in
theorem fwdS_meass {α : Type*} (e : Mech → F2) (L : List α) (f : α → Lbl × Pauli ι)
    (s : Symp ι F2) : fwdS e (meass L f) s = s := by
  induction L with
  | nil => rfl
  | cons a L ih => exact ih

theorem lflip_meass {α : Type*} (e : Mech → F2) (L : List α) (f : α → Lbl × Pauli ι)
    (s : Symp ι F2) :
    lflip e (meass L f) s =
      (L.map fun a => Pi.single (f a).1 (Symp.form s (f a).2.toSymp)).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change Pi.single _ _ + lflip e (meass L f) s = _
    rw [ih]
    rfl

/-- The value at a label of a sum of single-label vectors indexed by a finset, the labels being
injective. -/
theorem sum_map_toList_single_apply {α : Type*} (s : Finset α) (lab : α → Lbl)
    (hlab : Function.Injective lab) (val : α → F2) {a : α} (ha : a ∈ s) :
    (s.toList.map fun a => (Pi.single (lab a) (val a) : Lbl → F2)).sum (lab a) = val a := by
  rw [Finset.sum_map_toList, Finset.sum_apply, Finset.sum_eq_single a]
  · exact Pi.single_eq_same _ _
  · intro b _ hb
    exact Pi.single_eq_of_ne (fun h => hb (hlab h).symm) _
  · intro hn; exact absurd ha hn

theorem sum_map_toList_single_apply_of_notMem {α : Type*} (s : Finset α) (lab : α → Lbl)
    (val : α → F2) {ℓ : Lbl} (hℓ : ∀ a ∈ s, lab a ≠ ℓ) :
    (s.toList.map fun a => (Pi.single (lab a) (val a) : Lbl → F2)).sum ℓ = 0 := by
  rw [Finset.sum_map_toList, Finset.sum_apply]
  exact Finset.sum_eq_zero fun a ha => Pi.single_eq_of_ne (fun h => hℓ a ha h.symm) _

/-! ### The carried operator of a deterministic parity -/

/-- A step of the circuit preserves the invariant set `I` of carried operators, and the carried
operators commute with the measured ones. -/
def StepOK (c : Lbl → F2) (I : Set (Pauli ι)) : LOp ι Mech Lbl → Prop
  | gate g => ∀ R ∈ I, g.toPauliAut R ∈ I
  | meas ℓ P => ∀ R ∈ I, Commute R P ∧ (if c ℓ = 1 then R * P else R) ∈ I
  | fault _ _ => True

omit [DecidableEq Lbl] in
/-- **An invariant set of carried operators.** -/
theorem fwd_of_inv (c : Lbl → F2) (I : Set (Pauli ι)) (ops : List (LOp ι Mech Lbl))
    (h : ∀ op ∈ ops, StepOK c I op) : ∀ R ∈ I, FwdOK c ops R ∧ fwdR c ops R ∈ I := by
  induction ops with
  | nil => exact fun R hR => ⟨trivial, hR⟩
  | cons op ops ih =>
    have h' := ih fun op' hop' => h op' (List.mem_cons_of_mem _ hop')
    have h0 := h op (by simp)
    intro R hR
    cases op with
    | gate g => exact h' _ (h0 R hR)
    | fault μ E => exact h' R hR
    | meas ℓ P => exact ⟨⟨(h0 R hR).1, (h' _ (h0 R hR).2).1⟩, (h' _ (h0 R hR).2).2⟩

omit [DecidableEq Lbl] in
/-- The identity is carried unchanged past labels outside the parity. -/
theorem fwd_one (c : Lbl → F2) (ops : List (LOp ι Mech Lbl))
    (hc : ∀ ℓ ∈ lbls ops, c ℓ = 0) : FwdOK c ops 1 ∧ fwdR c ops 1 = 1 := by
  have := fwd_of_inv c {1} ops (fun op hop => ?_) 1 rfl
  · exact ⟨this.1, this.2⟩
  · cases op with
    | gate g => intro R hR; rw [Set.mem_singleton_iff.1 hR, map_one]; rfl
    | fault μ E => trivial
    | meas ℓ P =>
      intro R hR
      rw [Set.mem_singleton_iff.1 hR]
      refine ⟨Commute.one_left _, ?_⟩
      have : c ℓ = 0 := hc ℓ (by
        induction ops with
        | nil => simp at hop
        | cons op' ops' ih =>
          rcases List.mem_cons.1 hop with h | h
          · subst h; simp [lbls]
          · have := ih (fun ℓ' hℓ' => hc ℓ' (by cases op' <;> simp [lbls, hℓ'])) h
            cases op' <;> simp [lbls, this])
      simp [this]

/-- The `Z` parts of the measured operators of the labels of the parity. -/
def zacc (c : Lbl → F2) : List (LOp ι Mech Lbl) → ι → F2
  | [] => 0
  | gate _ :: ops => zacc c ops
  | meas ℓ P :: ops => c ℓ • P.z + zacc c ops
  | fault _ _ :: ops => zacc c ops

/-- The `X` parts of the measured operators of the labels of the parity. -/
def xacc (c : Lbl → F2) : List (LOp ι Mech Lbl) → ι → F2
  | [] => 0
  | gate _ :: ops => xacc c ops
  | meas ℓ P :: ops => c ℓ • P.x + xacc c ops
  | fault _ _ :: ops => xacc c ops

/-- No gates. -/
def NoGate : LOp ι Mech Lbl → Prop
  | gate _ => False
  | _ => True

omit [DecidableEq Lbl] in
/-- **Products of `Z`-type measured operators**: without gates, if every measured operator of a
label of the parity is `Z`-type with trivial phase, a `Z`-type operator is carried to the
`Z`-type operator of the sum. -/
theorem fwdR_ofZ (c : Lbl → F2) (ops : List (LOp ι Mech Lbl)) (hg : ∀ op ∈ ops, NoGate op)
    (hP : ∀ ℓ P, meas ℓ P ∈ ops → c ℓ = 1 → P = GenPauli.ofZ P.z) (r : ι → F2) :
    fwdR c ops (GenPauli.ofZ r) = GenPauli.ofZ (r + zacc c ops) := by
  induction ops generalizing r with
  | nil => simp [fwdR, zacc]
  | cons op ops ih =>
    have hg' := fun op' h => hg op' (List.mem_cons_of_mem _ h)
    have hP' := fun ℓ P h => hP ℓ P (List.mem_cons_of_mem _ h)
    cases op with
    | gate g => exact (hg (gate g) (by simp)).elim
    | fault μ E => exact ih hg' hP' r
    | meas ℓ P =>
      change fwdR c ops (if c ℓ = 1 then _ else _) = GenPauli.ofZ (r + (c ℓ • P.z + zacc c ops))
      rcases F2.eq_zero_or_eq_one (c ℓ) with h0 | h0
      · simp [h0, ih hg' hP']
      · rw [hP ℓ P (by simp) h0, h0]
        simp only [↓reduceIte]
        rw [← GenPauli.ofZ_add, ih hg' hP', one_smul,
          GenPauli.ofZ_z, add_assoc]

omit [DecidableEq Lbl] in
/-- The `X`-type analogue of `fwdR_ofZ`. -/
theorem fwdR_ofX (c : Lbl → F2) (ops : List (LOp ι Mech Lbl)) (hg : ∀ op ∈ ops, NoGate op)
    (hP : ∀ ℓ P, meas ℓ P ∈ ops → c ℓ = 1 → P = GenPauli.ofX P.x) (r : ι → F2) :
    fwdR c ops (GenPauli.ofX r) = GenPauli.ofX (r + xacc c ops) := by
  induction ops generalizing r with
  | nil => simp [fwdR, xacc]
  | cons op ops ih =>
    have hg' := fun op' h => hg op' (List.mem_cons_of_mem _ h)
    have hP' := fun ℓ P h => hP ℓ P (List.mem_cons_of_mem _ h)
    cases op with
    | gate g => exact (hg (gate g) (by simp)).elim
    | fault μ E => exact ih hg' hP' r
    | meas ℓ P =>
      change fwdR c ops (if c ℓ = 1 then _ else _) = GenPauli.ofX (r + (c ℓ • P.x + xacc c ops))
      rcases F2.eq_zero_or_eq_one (c ℓ) with h0 | h0
      · simp [h0, ih hg' hP']
      · rw [hP ℓ P (by simp) h0, h0]
        simp only [↓reduceIte]
        rw [← GenPauli.ofX_add, ih hg' hP', one_smul,
          GenPauli.ofX_x, add_assoc]

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem zacc_trips {α : Type*} (c : Lbl → F2) (L : List α)
    (f : α → Lbl × Pauli ι × Mech × Pauli ι) :
    zacc c (trips L f) = (L.map fun a => c (f a).1 • (f a).2.1.z).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change c _ • _ + zacc c (trips L f) = _
    rw [ih]
    rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem xacc_trips {α : Type*} (c : Lbl → F2) (L : List α)
    (f : α → Lbl × Pauli ι × Mech × Pauli ι) :
    xacc c (trips L f) = (L.map fun a => c (f a).1 • (f a).2.1.x).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change c _ • _ + xacc c (trips L f) = _
    rw [ih]
    rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem zacc_meass {α : Type*} (c : Lbl → F2) (L : List α) (f : α → Lbl × Pauli ι) :
    zacc c (meass L f : List (LOp ι Mech Lbl)) = (L.map fun a => c (f a).1 • (f a).2.z).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change c _ • _ + zacc c (meass L f) = _
    rw [ih]
    rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem mem_trips {α : Type*} {L : List α} {f : α → Lbl × Pauli ι × Mech × Pauli ι}
    {op : LOp ι Mech Lbl} (h : op ∈ trips L f) :
    ∃ a ∈ L, op = fault (f a).2.2.1 (f a).2.2.2 ∨ op = meas (f a).1 (f a).2.1 := by
  obtain ⟨a, ha, hop⟩ := List.mem_flatMap.1 h
  refine ⟨a, ha, ?_⟩
  simp only [trip, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with h | h | h <;> simp [h]

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem mem_meass {α : Type*} {L : List α} {f : α → Lbl × Pauli ι}
    {op : LOp ι Mech Lbl} (h : op ∈ meass L f) : ∃ a ∈ L, op = meas (f a).1 (f a).2 := by
  obtain ⟨a, ha, hop⟩ := List.mem_map.1 h
  exact ⟨a, ha, hop.symm⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem mem_gates {gs : List (CliffordGate ι)} {op : LOp ι Mech Lbl} (h : op ∈ gates gs) :
    ∃ g ∈ gs, op = gate g := by
  obtain ⟨g, hg, hop⟩ := List.mem_map.1 h
  exact ⟨g, hg, hop.symm⟩

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem lbls_gates (gs : List (CliffordGate ι)) : lbls (gates gs : List (LOp ι Mech Lbl)) = [] := by
  induction gs with
  | nil => rfl
  | cons g gs ih => exact ih

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem lbls_trips {α : Type*} (L : List α) (f : α → Lbl × Pauli ι × Mech × Pauli ι) :
    lbls (trips L f) = L.map fun a => (f a).1 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (f a).1 :: lbls (trips L f) = _
    rw [ih]
    rfl

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem lbls_meass {α : Type*} (L : List α) (f : α → Lbl × Pauli ι) :
    lbls (meass L f : List (LOp ι Mech Lbl)) = L.map fun a => (f a).1 := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change (f a).1 :: lbls (meass L f) = _
    rw [ih]
    rfl

omit [DecidableEq ι] in
/-- Commutation of a `Z`-type and an `X`-type operator. -/
theorem commute_ofZ_ofX (a b : ι → F2) (h : a ⬝ᵥ b = 0) :
    Commute (GenPauli.ofZ a : Pauli ι) (GenPauli.ofX b) := by
  rw [Pauli.commute_iff, Symp.form_eq_add]
  simp [GenPauli.toSymp, dotProduct_comm b a, h]

omit [DecidableEq ι] in
theorem commute_ofZ_ofZ (a b : ι → F2) :
    Commute (GenPauli.ofZ a : Pauli ι) (GenPauli.ofZ b) := by
  rw [Pauli.commute_iff, Symp.form_eq_add]
  simp [GenPauli.toSymp]

omit [DecidableEq ι] in
theorem commute_ofX_ofX (a b : ι → F2) :
    Commute (GenPauli.ofX a : Pauli ι) (GenPauli.ofX b) := by
  rw [Pauli.commute_iff, Symp.form_eq_add]
  simp [GenPauli.toSymp]

/-! ### Lists of faults -/

/-- A family of fault locations. -/
def faults {α : Type*} (L : List α) (f : α → Mech × Pauli ι) : List (LOp ι Mech Lbl) :=
  L.map fun a => fault (f a).1 (f a).2

omit [DecidableEq Lbl] in
theorem fwdS_faults {α : Type*} (e : Mech → F2) (L : List α) (f : α → Mech × Pauli ι)
    (s : Symp ι F2) :
    fwdS e (faults L f : List (LOp ι Mech Lbl)) s =
      s + (L.map fun a => e (f a).1 • (f a).2.toSymp).sum := by
  induction L generalizing s with
  | nil => simp [faults, fwdS]
  | cons a L ih =>
    change fwdS e (faults L f) (s + _) = _
    rw [ih]
    simp only [List.map_cons, List.sum_cons, add_assoc]

theorem lflip_faults {α : Type*} (e : Mech → F2) (L : List α) (f : α → Mech × Pauli ι)
    (s : Symp ι F2) : lflip e (faults L f : List (LOp ι Mech Lbl)) s = 0 := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih => exact ih _

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem lbls_faults {α : Type*} (L : List α) (f : α → Mech × Pauli ι) :
    lbls (faults L f : List (LOp ι Mech Lbl)) = [] := by
  induction L with
  | nil => rfl
  | cons a L ih => exact ih

omit [Fintype ι] [DecidableEq ι] [DecidableEq Lbl] in
theorem mem_faults {α : Type*} {L : List α} {f : α → Mech × Pauli ι}
    {op : LOp ι Mech Lbl} (h : op ∈ faults L f) : ∃ a ∈ L, op = fault (f a).1 (f a).2 := by
  obtain ⟨a, ha, hop⟩ := List.mem_map.1 h
  exact ⟨a, ha, hop.symm⟩

/-- The forward propagation depends on the fault configuration only through the mechanisms of
the fault locations of the circuit. -/
theorem lflip_congr {e e' : Mech → F2} (ops : List (LOp ι Mech Lbl))
    (h : ∀ μ E, fault μ E ∈ ops → e μ = e' μ) (s : Symp ι F2) :
    lflip e ops s = lflip e' ops s ∧ fwdS e ops s = fwdS e' ops s := by
  induction ops generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons op ops ih =>
    have h' := fun μ E hm => h μ E (List.mem_cons_of_mem _ hm)
    cases op with
    | gate g => exact ih h' _
    | meas ℓ P =>
      refine ⟨?_, (ih h' s).2⟩
      change Pi.single _ _ + _ = Pi.single _ _ + _
      rw [(ih h' s).1]
    | fault μ E =>
      have hμ := h μ E (by simp)
      change lflip e ops _ = lflip e' ops _ ∧ fwdS e ops _ = fwdS e' ops _
      rw [hμ]
      exact ih h' _

omit [DecidableEq ι] [DecidableEq Lbl] in
/-- The measured operators of a circuit are Hermitian. -/
theorem measHerm_circ (ops : List (LOp ι Mech Lbl))
    (h : ∀ ℓ P, meas ℓ P ∈ ops → P.IsHermitian) : FOp.MeasHerm (circ ops) := by
  induction ops with
  | nil => trivial
  | cons op ops ih =>
    have h' := fun ℓ P hm => h ℓ P (List.mem_cons_of_mem _ hm)
    cases op with
    | gate g => exact ih h'
    | fault μ E => exact ih h'
    | meas ℓ P => exact ⟨h ℓ P (by simp), ih h'⟩

omit [DecidableEq ι] in
theorem Pauli.isHermitian_ofZ (w : ι → F2) : (GenPauli.ofZ w : Pauli ι).IsHermitian := by
  rw [isHermitian_iff_phase]
  simp

omit [DecidableEq ι] in
theorem isHermitian_ofX (w : ι → F2) : (GenPauli.ofX w : Pauli ι).IsHermitian := by
  rw [isHermitian_iff_phase]
  simp

end LOp

end AFT
