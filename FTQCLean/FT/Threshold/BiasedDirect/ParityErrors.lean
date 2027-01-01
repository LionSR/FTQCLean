/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.LocalSites
import FTQCLean.FT.Threshold.BiasedDirect.ParityRun
import FTQCLean.FT.Threshold.BiasedRep.Errors

/-!
# The errors of repeated parity measurements

The faults of a circuit of parity measurements (`BiasedDirect.parCirc`) are of two kinds: at a
`CPHASE` gate a fault without `X` part is a dephasing fault, every other one is of the second kind;
at a preparation or a measurement all faults count as dephasing (`BiasedDirect.opK`).

* A block with a fault of the second kind at one of its couplings is marked
  (`BiasedDirect.Mark`). Without marks no value of a block changes in the X picture, and no bit of
  the ancilla changes in the Z picture.
* The majority of the `2 u + 1` records of a parity is the sum of the values of its blocks and of an
  error (`BiasedDirect.voteX`). The error needs a marked block of the parity, or `u + 1` rounds with
  a dephasing fault.
* The majority of the `2 t + 1` records of a measured block is its value and an error
  (`BiasedDirect.failZ`). The error needs a mark, or `t + 1` qubits that are flipped, each before
  the circuit or by a dephasing fault at one of its own locations.

## Main statements

* `BiasedDirect.place_x`, `BiasedDirect.place_z`: the decoded records and the output of the circuit
  in the two pictures.
* `BiasedDirect.locDom_mark`, `BiasedDirect.locDom_bad`, `BiasedDirect.locDom_errZ`,
  `BiasedDirect.locDom_vote`: the weights of these events.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section III and Appendix D; D. Gottesman, *Surviving as a Quantum Computer in a
Classical World* (draft of 31 March 2026), Section 15.5.
-/

open Finset WeightedCover
open scoped ENNReal

namespace BiasedDirect

open CSSTower FibonacciScheme

/-! ### The kinds of faults -/

/-- **The two kinds of faults of a `CPHASE` gate**: the dephasing faults for `false`, all others
for `true`. The control is a qubit of a block, the target the ancilla with its Hadamard. -/
def cplK (k : Bool) : Set Fault :=
  {f | f ≠ 0 ∧ (k = false ↔ (f.1.1.1 = 0 ∧ f.2.1.2 = 0))}

/-- The kinds of faults of the other locations: all faults are of the kind `false`. -/
def endK (k : Bool) : Set Fault := {f | f ≠ 0 ∧ k = false}

/-- **The two kinds of faults of a wait** on a qubit outside the frame: the dephasing faults for
`false`, all others for `true`. -/
def waitK (k : Bool) : Set Fault := {f | f ≠ 0 ∧ (k = false ↔ f.1.1.1 = 0)}

/-- **The kinds of faults of a location.** -/
def opK {Q : Type} : Op Q → Bool → Set Fault
  | .cnot _ _ _ => cplK
  | .wait _ => waitK
  | _ => endK

theorem endK_of_ne {f : Fault} (h : f ≠ 0) : f ∈ endK false := ⟨h, rfl⟩

theorem cplK_true {f : Fault} (h : ¬(f.1.1.1 = 0 ∧ f.2.1.2 = 0)) : f ∈ cplK true :=
  ⟨fun hf => h (by rw [hf]; exact ⟨rfl, rfl⟩), by simpa using h⟩

theorem cplK_false {f : Fault} (h : f ≠ 0) (h' : f ∉ cplK true) : f ∈ cplK false :=
  ⟨h, by simpa using not_imp_comm.mp cplK_true h'⟩

variable {β κ : Type} {n r : ℕ}

/-- **The kinds of faults of the locations of a circuit of parity measurements.** -/
def parK (S : κ → β → Bool) (fr mxd : β → Bool) (l : Lab β κ n r) : Bool → Set Fault :=
  opK (parOp S fr mxd l)

section Kinds

variable {S : κ → β → Bool} {fr mxd : β → Bool}

theorem parK_cpl {z : κ} {b : β} (h : S z b = true) (k : Fin r) (i : Fin n) :
    parK S fr mxd (.cpl z k b i) = cplK := by rw [parK, parOp_cpl_pos h]; rfl

theorem parK_anc (z : κ) (k : Fin r) : parK S fr mxd (.anc z k : Lab β κ n r) = endK := rfl

theorem parK_read (z : κ) (k : Fin r) : parK S fr mxd (.read z k : Lab β κ n r) = endK := rfl

theorem parK_fresh (b : β) (i : Fin n) : parK S fr mxd (.fresh b i : Lab β κ n r) = endK := by
  cases h : fr b <;> simp [parK, parOp, h, opK]

theorem parK_mx (b : β) (i : Fin n) : parK S fr mxd (.mx b i : Lab β κ n r) = endK := by
  cases h : mxd b <;> simp [parK, parOp, h, opK]

end Kinds

/-! ### The errors at one place -/

section Errors

/-- **The block `b` is marked**: one of its couplings has a fault that is not dephasing. -/
def Mark (S : κ → β → Bool) (F : Lab β κ n r → Fault) (b : β) : Prop :=
  ∃ z k i, S z b = true ∧ F (.cpl z k b i) ∈ cplK true

theorem apply_of_not_mark {S : κ → β → Bool} {F : Lab β κ n r → Fault} {b : β}
    (h : ¬Mark S F b) {z : κ} (hz : S z b = true) (k : Fin r) (i : Fin n) :
    (F (.cpl z k b i)).1.1.1 = 0 ∧ (F (.cpl z k b i)).2.1.2 = 0 := by
  by_contra hc
  exact h ⟨z, k, i, hz, cplK_true hc⟩

variable [Fintype κ]

open scoped Classical in
/-- **The errors of a block after the parity measurements** in the Z picture, from its errors `e`
before them. -/
noncomputable def errZ (S : κ → β → Bool) (fr : β → Bool) (F : Lab β κ n r → Fault) (b : β)
    (e : LErr n) : LErr n :=
  (e.1 || decide (Mark S F b),
    fun i => (if fr b then (F (.fresh b i)).2.1.1 else e.2 i) + devZ S F b i)

/-- **The error of the majority of the records of a measured block.** -/
noncomputable def failZ {t : ℕ} (S : κ → β → Bool) (fr : β → Bool)
    (F : Lab β κ (2 * t + 1) r → Fault) (b : β) (e : LErr (2 * t + 1)) : Bool :=
  BitTower.maj t fun i => (errZ S fr F b e).2 i + (F (.mx b i)).2.2

/-- The error of the round `k` of the parity `z` in the X picture. -/
noncomputable def roundX [DecidableEq κ] [Fintype β] (S : κ → β → Bool)
    (F : Lab β κ n r → Fault) (z : κ) (k : Fin r) : Bool :=
  ∑ b, S z b * flipX S F (z, k) b + ancX S F (z, k)

/-- **The error of the majority of the records of a parity.** -/
noncomputable def voteX [DecidableEq κ] [Fintype β] {u : ℕ} (S : κ → β → Bool)
    (F : Lab β κ n (2 * u + 1) → Fault) (z : κ) : Bool :=
  BitTower.maj u fun k => roundX S F z k

end Errors

/-! ### The decoded records and the output -/

section Place

variable [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {S : κ → β → Bool}
  {fr mxd : β → Bool} {ord : List β} (hn : ord.Nodup) (ho : ∀ b, b ∈ ord)
  (F : Lab β κ n r → Fault) (ω : Lab β κ n r → Bool) (x : Qb β n → Bool)

/-- The value of a block before the parity measurements, in the X picture. -/
def valX (fr : β → Bool) (F : Lab β κ n r → Fault) (ω : Lab β κ n r → Bool)
    (x : Qb β n → Bool) (b : β) : Bool :=
  ∑ i, if fr b then ω (.fresh b i) + (F (.fresh b i)).1.1.1 else x (.data b i)

/-- The bit that the parity measurements add to the block `b`, in the Z picture. -/
def shiftZ (S : κ → β → Bool) (ord : List β) (F : Lab β κ n r → Fault) (ω : Lab β κ n r → Bool)
    (b : β) : Bool :=
  ∑ z, S z b * (tapeZ F ω z + pre (ancZ S F z) ord b)

/-- **The records of the parities and the output** in the X picture. -/
theorem place_x :
    (∀ z k, (picRun (parCirc n r S fr mxd ord hn ho) false F ω x).r (.read z k) =
      ∑ b, S z b * valX fr F ω x b + roundX S F z k) ∧
    ∀ b, mxd b = false →
      ∑ i, (picRun (parCirc n r S fr mxd ord hn ho) false F ω x).v (.data b i) =
        valX fr F ω x b + outX S F b := by
  obtain ⟨h1, h2⟩ := picRun_parCirc_x (S := S) (fr := fr) (mxd := mxd) (ω := ω) hn ho F x
  refine ⟨fun z k => (h1 (z, k)).trans ?_, h2⟩
  rw [roundX, ← add_assoc, ← sum_add_distrib]
  refine congrArg (· + _) (sum_congr rfl fun b _ => ?_)
  rw [valX, mul_add]

/-- **The records of the qubits of the measured blocks** in the Z picture, for blocks with the
values `w` and the errors `e`. -/
theorem place_mx {w : β → Bool} {e : β → LErr n} (hw : ∀ b, fr b = true → w b = 0)
    (hx : ∀ b, fr b = false → ∀ i, x (.data b i) = w b + (e b).2 i) {b : β} (hb : mxd b = true)
    (i : Fin n) : (picRun (parCirc n r S fr mxd ord hn ho) true F ω x).r (.mx b i) =
      w b + shiftZ S ord F ω b + ((errZ S fr F b (e b)).2 i + (F (.mx b i)).2.2) := by
  obtain ⟨v, h1, h2, -⟩ := picRun_parCirc_z (S := S) (fr := fr) (mxd := mxd) (ω := ω) hn ho F x
  rw [h2 b i hb, h1, errZ, shiftZ]
  cases hb : fr b
  · simp only [Bool.false_eq_true, ite_false, hx b hb]
    ring
  · simp only [ite_true, hw b hb]
    ring

/-- **The records of the measured blocks and the output** in the Z picture, for blocks with the
values `w` and the errors `e`. -/
theorem place_z {t : ℕ} (F : Lab β κ (2 * t + 1) r → Fault) (ω : Lab β κ (2 * t + 1) r → Bool)
    (x : Qb β (2 * t + 1) → Bool) {w : β → Bool} {e : β → LErr (2 * t + 1)}
    (hw : ∀ b, fr b = true → w b = 0)
    (hx : ∀ b, fr b = false → ∀ i, x (.data b i) = w b + (e b).2 i) :
    (∀ b, mxd b = true → (BitTower.maj t fun i =>
      (picRun (parCirc (2 * t + 1) r S fr mxd ord hn ho) true F ω x).r (.mx b i)) =
        w b + shiftZ S ord F ω b + failZ S fr F b (e b)) ∧
    ∀ b, mxd b = false → ∀ i,
      (picRun (parCirc (2 * t + 1) r S fr mxd ord hn ho) true F ω x).v (.data b i) =
        w b + shiftZ S ord F ω b + (errZ S fr F b (e b)).2 i := by
  obtain ⟨v, h1, h2, h3⟩ := picRun_parCirc_z (S := S) (fr := fr) (mxd := mxd) (ω := ω) hn ho F x
  have h4 : ∀ b i, v b i = w b + shiftZ S ord F ω b + (errZ S fr F b (e b)).2 i := fun b i => by
    rw [h1, errZ, shiftZ]
    cases hb : fr b
    · simp only [Bool.false_eq_true, ite_false, hx b hb]
      ring
    · simp only [ite_true, hw b hb]
      ring
  refine ⟨fun b hb => ?_, fun b hb i => (h3 b i hb).trans (h4 b i)⟩
  rw [failZ, ← BiasedRep.maj_const_add]
  refine congrArg (BitTower.maj t) (funext fun i => ?_)
  rw [h2 b i hb, h4, add_assoc]

/-! ### Causes of the errors -/

omit [Fintype β] [DecidableEq β] [DecidableEq κ] in
/-- Without a mark the value of a block does not change in the X picture. -/
theorem outX_eq_zero {b : β} (h : ¬Mark S F b) : outX S F b = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun z _ => ?_
  cases hz : S z b
  · rfl
  · rw [sum_eq_zero fun k _ => (apply_of_not_mark h hz k i).1]
    rfl

omit [Fintype β] [DecidableEq β] in
theorem flipX_eq_zero {b : β} (h : ¬Mark S F b) (w : κ × Fin r) : flipX S F w b = 0 := by
  refine sum_eq_zero fun i _ => pre_eq_zero (fun w _ => ?_) _
  cases hz : S w.1 b
  · rfl
  · rw [(apply_of_not_mark h hz w.2 i).1]
    rfl

omit [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] in
/-- Without a mark the block does not change the bit of the ancilla in the Z picture. -/
theorem ancZ_eq_zero {b : β} (h : ¬Mark S F b) (z : κ) : ancZ S F z b = 0 := by
  rw [ancZ]
  cases hz : S z b
  · rfl
  · rw [sum_eq_zero fun k _ => sum_eq_zero fun i _ => (apply_of_not_mark h hz k i).2]
    rfl

omit [Fintype β] [DecidableEq β] [DecidableEq κ] in
/-- **A flipped qubit of a block without mark** has a dephasing fault at one of its couplings. -/
theorem exists_of_devZ {b : β} (h : ¬Mark S F b) {i : Fin n} (hi : devZ S F b i = true) :
    ∃ z k, S z b = true ∧ F (.cpl z k b i) ∈ cplK false := by
  by_contra! hc
  refine Bool.false_ne_true (Eq.trans (Eq.symm ?_) hi)
  refine sum_eq_zero fun z _ => ?_
  cases hz : S z b
  · rfl
  · rw [sum_eq_zero fun k _ => ?_]
    · rfl
    have h1 : F (.cpl z k b i) = 0 := by
      by_contra h1
      exact hc z k hz (cplK_false h1 fun h2 => h ⟨z, k, i, hz, h2⟩)
    rw [h1, pre_eq_zero fun i _ => (apply_of_not_mark h hz k i).2]
    rfl

/-- **A round with a dephasing fault** at the ancilla or at one of the couplings. -/
def Hit (S : κ → β → Bool) (F : Lab β κ n r → Fault) (z : κ) (k : Fin r) : Prop :=
  F (.anc z k) ∈ endK false ∨ F (.read z k) ∈ endK false ∨
    ∃ b i, S z b = true ∧ F (.cpl z k b i) ∈ cplK false

omit [DecidableEq β] in
/-- **A wrong round of a parity without marked blocks** has a dephasing fault. -/
theorem hit_of_roundX {z : κ} (h : ∀ b, S z b = true → ¬Mark S F b) {k : Fin r}
    (hk : roundX S F z k = true) : Hit S F z k := by
  by_contra hc
  simp only [Hit, not_or, not_exists, not_and] at hc
  obtain ⟨h1, h2, h3⟩ := hc
  refine Bool.false_ne_true (Eq.trans (Eq.symm ?_) hk)
  have h1' : F (.anc z k) = 0 := by_contra fun hf => h1 (endK_of_ne hf)
  have h2' : F (.read z k) = 0 := by_contra fun hf => h2 (endK_of_ne hf)
  rw [roundX, sum_eq_zero fun b _ => ?_, ancX, h1', h2', sum_eq_zero fun b _ => ?_]
  · rfl
  · cases hz : S z b
    · rfl
    · rw [sum_eq_zero fun i _ => ?_]
      · rfl
      have h4 : F (.cpl z k b i) = 0 := by_contra fun hf =>
        h3 b i hz (cplK_false hf fun hf' => h b hz ⟨z, k, i, hz, hf'⟩)
      rw [h4]
      rfl
  · cases hz : S z b
    · rfl
    · rw [flipX_eq_zero F (h b hz)]
      rfl

open scoped Classical in
omit [DecidableEq β] in
/-- **A wrong majority** has a marked block, or a majority of rounds with a dephasing fault. -/
theorem exists_of_voteX {u : ℕ} {F : Lab β κ n (2 * u + 1) → Fault} {z : κ}
    (h : voteX S F z = true) :
    (∃ b, S z b = true ∧ Mark S F b) ∨ u + 1 ≤ #{k | Hit S F z k} := by
  by_cases hm : ∃ b, S z b = true ∧ Mark S F b
  · exact Or.inl hm
  · right
    push Not at hm
    refine (BiasedRep.le_card_of_maj_ne (v := fun k => roundX S F z k) (by
      intro h0
      exact Bool.false_ne_true (h0.symm.trans h))).trans (card_le_card fun k hk => ?_)
    rw [mem_filter] at hk ⊢
    exact ⟨hk.1, hit_of_roundX F hm ((Bool.not_eq_false _).mp hk.2)⟩

end Place

/-! ### Weights at one place -/

section Counts

/-- The number of parities with the block `b`. -/
def cntB [Fintype κ] (S : κ → β → Bool) (b : β) : ℕ := #{z | S z b = true}

/-- The number of blocks of the parity `z`. -/
def cntZ [Fintype β] (S : κ → β → Bool) (z : κ) : ℕ := #{b | S z b = true}

/-- The locations of the parity `z`: those of its ancilla, and the couplings. -/
def siteZ (z : κ) : Fin r × (Bool ⊕ (β × Fin n)) → Lab β κ n r
  | (k, .inl false) => .anc z k
  | (k, .inl true) => .read z k
  | (k, .inr (b, i)) => .cpl z k b i

theorem siteZ_injective {z z' : κ} {y y' : Fin r × (Bool ⊕ (β × Fin n))}
    (h : siteZ z y = siteZ z' y') : z = z' ∧ y = y' := by
  obtain ⟨k, a | ⟨b, i⟩⟩ := y <;> obtain ⟨k', a' | ⟨b', i'⟩⟩ := y'
  · cases a <;> cases a' <;> simp_all [siteZ]
  · cases a <;> simp_all [siteZ]
  · cases a' <;> simp_all [siteZ]
  · simp_all [siteZ]

/-- The labels of the locations of a block: its couplings, and for every qubit a preparation
(`false`) and a measurement (`true`). -/
abbrev BSite (κ : Type) (n r : ℕ) : Type := (κ × Fin r × Fin n) ⊕ (Bool × Fin n)

/-- The locations of the block `b`. -/
def siteB (b : β) : BSite κ n r → Lab β κ n r
  | .inl (z, k, i) => .cpl z k b i
  | .inr (false, i) => .fresh b i
  | .inr (true, i) => .mx b i

theorem siteB_injective {b b' : β} {y y' : BSite κ n r} (h : siteB b y = siteB b' y') :
    b = b' ∧ y = y' := by
  obtain ⟨z, k, i⟩ | ⟨a, i⟩ := y <;> obtain ⟨z', k', i'⟩ | ⟨a', i'⟩ := y'
  · simp_all [siteB]
  · cases a' <;> simp_all [siteB]
  · cases a <;> simp_all [siteB]
  · cases a <;> cases a' <;> simp_all [siteB]

/-- **The sites at which the qubit `i` of the block `b` is flipped** by a dephasing fault; the
measurement is one of them if `m` holds. -/
def flipSite [Fintype κ] (S : κ → β → Bool) (fr : β → Bool) (b : β) (m : Bool) (i : Fin n) :
    Finset (BSite κ n r × Bool) :=
  ((({z | S z b = true} : Finset κ) ×ˢ (univ : Finset (Fin r))).map
      ⟨fun y => (.inl (y.1, y.2, i), false), fun y y' h => by
        simpa [Prod.ext_iff] using h⟩).disjUnion
    ((({a | (bif a then m else fr b) = true} : Finset Bool)).map
      ⟨fun a => (.inr (a, i), false), fun y y' h => by simpa [Prod.ext_iff] using h⟩) (by
        rw [disjoint_left]
        intro y hy hy'
        obtain ⟨_, -, rfl⟩ := mem_map.mp hy
        obtain ⟨_, -, h⟩ := mem_map.mp hy'
        exact Sum.inr_ne_inl (Prod.ext_iff.mp h).1)

variable [Fintype κ] {S : κ → β → Bool} {fr : β → Bool}

theorem mem_flipSite {b : β} {m : Bool} {i : Fin n} {y : BSite κ n r × Bool} :
    y ∈ flipSite S fr b m i ↔ (∃ z k, S z b = true ∧ y = (.inl (z, k, i), false)) ∨
      ∃ a, (bif a then m else fr b) = true ∧ y = (.inr (a, i), false) := by
  simp only [flipSite, mem_disjUnion, mem_map, mem_product, mem_filter, mem_univ, true_and,
    and_true, Prod.exists]
  exact or_congr (exists_congr fun z => exists_congr fun k => and_congr_right fun _ => eq_comm)
    (exists_congr fun a => and_congr_right fun _ => eq_comm)

theorem flipSite_disjoint (b : β) (m : Bool) {i j : Fin n} (h : i ≠ j) :
    Disjoint (flipSite (r := r) S fr b m i) (flipSite S fr b m j) := by
  rw [disjoint_left]
  intro y hy hy'
  rw [mem_flipSite] at hy hy'
  rcases hy with ⟨_, _, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rcases hy' with ⟨_, _, -, hy⟩ | ⟨_, -, hy⟩
  · exact h (congrArg (fun y => y.2.2) (Sum.inl_injective (Prod.ext_iff.mp hy).1))
  · exact Sum.inl_ne_inr (Prod.ext_iff.mp hy).1
  · exact Sum.inr_ne_inl (Prod.ext_iff.mp hy).1
  · exact h (congrArg Prod.snd (Sum.inr_injective (Prod.ext_iff.mp hy).1))

/-- The number of sites at which a qubit of the block `b` is flipped. -/
def cntF (S : κ → β → Bool) (fr : β → Bool) (r : ℕ) (b : β) (m : Bool) : ℕ :=
  cntB S b * r + ((bif m then 1 else 0) + bif fr b then 1 else 0)

theorem card_flipSite (b : β) (m : Bool) (i : Fin n) :
    #(flipSite (r := r) S fr b m i) = cntF S fr r b m := by
  rw [flipSite, card_disjUnion, card_map, card_map, card_product, card_univ, Fintype.card_fin,
    cntF, cntB]
  refine congrArg (#{z | S z b = true} * r + ·) ?_
  generalize fr b = f
  cases m <;> cases f <;> rfl

end Counts

section Weights

variable {S : κ → β → Bool} {fr mxd : β → Bool} {Ω P : Type*} {pt : P → Set Ω} {W : P → ℝ≥0∞}
  {q' : Bool → ℝ≥0∞} {F : Ω → Lab β κ n r → Fault}

variable {σ : Type*} {on : σ → Set Ω} {q : σ → ℝ≥0∞}

/-- The weight of `m` rounds of the parity `z` with a dephasing fault. -/
noncomputable def voteW [Fintype β] (S : κ → β → Bool) (n r : ℕ) (q' : Bool → ℝ≥0∞) (m : ℕ)
    (z : κ) : ℝ≥0∞ :=
  (r.choose m : ℕ) * (((cntZ S z * n + 2 : ℕ) : ℝ≥0∞) * q' false) ^ m

open scoped Classical in
/-- **The weight of `m` rounds with a dephasing fault.** -/
theorem locDom_vote [Fintype β] {p₀ : P} (hp : pt p₀ = Set.univ) (hW : W p₀ = 1) (z : κ)
    (g : Fin r × (Bool ⊕ (β × Fin n)) ↪ σ)
    (hon : ∀ y ω, F ω (siteZ z y) ∈ parK S fr mxd (siteZ z y) false → ω ∈ on (g y))
    (hq : ∀ y, q (g y) = q' false) (m : ℕ) :
    LocDom pt W on q {ω | m ≤ #{k | Hit S (F ω) z k}} (voteW S n r q' m z) := by
  let G : Finset (Bool ⊕ (β × Fin n)) :=
    (univ : Finset Bool).disjSum (({b | S z b = true} : Finset β) ×ˢ (univ : Finset (Fin n)))
  let f : Fin r → (Bool ⊕ (β × Fin n)) ↪ σ := fun k =>
    ⟨fun y => g (k, y), fun y y' h => (Prod.ext_iff.mp (g.injective h)).2⟩
  have h := locDom_card (pt := pt) (W := W) (on := on) (q := q) hp hW m
    (h := ((cntZ S z * n + 2 : ℕ) : ℝ≥0∞) * q' false) (fun k : Fin r => G.map (f k))
    (fun k k' hk => ?_) (fun k => le_of_eq ?_) (v := fun ω k => Hit S (F ω) z k)
    fun ω k hω => ?_
  · rwa [Fintype.card_fin] at h
  · rw [disjoint_left]
    intro y hy hy'
    obtain ⟨_, -, rfl⟩ := mem_map.mp hy
    obtain ⟨_, -, h⟩ := mem_map.mp hy'
    exact hk (Prod.ext_iff.mp (g.injective h)).1.symm
  · rw [sum_map]
    refine (sum_congr rfl fun y _ => hq (k, y)).trans ?_
    rw [sum_const, card_disjSum, card_product, card_univ, card_univ, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, cntZ, add_comm 2]
  · have key : ∀ y ∈ G, F ω (siteZ z (k, y)) ∈ parK S fr mxd (siteZ z (k, y)) false →
        ∃ t ∈ G.map (f k), ω ∈ on t :=
      fun y hy h => ⟨f k y, mem_map_of_mem _ hy, hon (k, y) ω h⟩
    rcases hω with h | h | ⟨b, i, hz, h⟩
    · exact key (.inl false) (inl_mem_disjSum.mpr (mem_univ _)) h
    · exact key (.inl true) (inl_mem_disjSum.mpr (mem_univ _)) h
    · refine key (.inr (b, i)) (inr_mem_disjSum.mpr (mem_product.mpr
        ⟨mem_filter.mpr ⟨mem_univ b, hz⟩, mem_univ i⟩)) ?_
      change F ω (.cpl z k b i) ∈ parK S fr mxd (.cpl z k b i) false
      rw [parK_cpl hz]
      exact h

variable [Fintype κ]

/-- The weight of a mark. -/
noncomputable def markW (S : κ → β → Bool) (n r : ℕ) (q' : Bool → ℝ≥0∞) (b : β) : ℝ≥0∞ :=
  (cntB S b * r * n : ℕ) * q' true

/-- **The weight of a mark.** -/
theorem locDom_mark {p₀ : P} (hp : pt p₀ = Set.univ) (hW : W p₀ = 1) (b : β)
    (g : κ × Fin r × Fin n ↪ σ) (hon : ∀ y ω, F ω (.cpl y.1 y.2.1 b y.2.2) ∈
      parK S fr mxd (.cpl y.1 y.2.1 b y.2.2 : Lab β κ n r) true → ω ∈ on (g y))
    (hq : ∀ y, q (g y) = q' true) :
    LocDom pt W on q {ω | Mark S (F ω) b} (markW S n r q' b) := by
  classical
  refine Dom.mono (locDom_site hp hW ((({z | S z b = true} : Finset κ) ×ˢ
    (univ : Finset (Fin r × Fin n))).map g)) (fun ω hω => ?_) (le_of_eq ?_)
  · obtain ⟨z, k, i, hz, h⟩ := hω
    refine ⟨g (z, k, i), mem_map_of_mem _ (mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_univ z, hz⟩, mem_univ _⟩), hon (z, k, i) ω ?_⟩
    change F ω (.cpl z k b i) ∈ parK S fr mxd (.cpl z k b i) true
    rw [parK_cpl hz]
    exact h
  · rw [sum_map, sum_congr rfl fun y _ => hq y, sum_const, card_product, card_univ,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, markW, cntB, mul_assoc]

variable {on : BSite κ n r × Bool → Set Ω}

/-- The sites of the marks of a block. -/
def markSite : κ × Fin r × Fin n ↪ BSite κ n r × Bool :=
  ⟨fun y => (.inl y, true), fun _ _ h => Sum.inl_injective (Prod.ext_iff.mp h).1⟩

/-- **A flipped qubit of a block without mark** was flipped before, or it has a dephasing
fault. -/
theorem exists_flipSite {b : β} (hon : ∀ y k ω, F ω (siteB b y) ∈ parK S fr mxd (siteB b y) k →
    ω ∈ on (y, k)) {ω : Ω} {e : LErr n} (hm : ¬Mark S (F ω) b) (m : Bool) {i : Fin n}
    (h : (errZ S fr (F ω) b e).2 i + (bif m then (F ω (.mx b i)).2.2 else 0) = true) :
    e.2 i = true ∨ ∃ y ∈ flipSite S fr b m i, ω ∈ on y := by
  have h0 : ∀ (a : Bool), (bif a then m else fr b) = true →
      F ω (siteB b (.inr (a, i))) ≠ 0 → ∃ y ∈ flipSite S fr b m i, ω ∈ on y := fun a ha hf => by
    refine ⟨(.inr (a, i), false), mem_flipSite.mpr (Or.inr ⟨a, ha, rfl⟩), hon _ _ _ ?_⟩
    have h1 : parK S fr mxd (siteB b (.inr (a, i)) : Lab β κ n r) = endK := by
      cases a
      · exact parK_fresh b i
      · exact parK_mx b i
    rw [h1]
    exact endK_of_ne hf
  by_cases h1 : (bif m then (F ω (.mx b i)).2.2 else 0) = true
  · cases m
    · exact absurd h1 Bool.false_ne_true
    · refine Or.inr (h0 true rfl fun hf => Bool.false_ne_true (Eq.trans (Eq.symm ?_) h1))
      change (F ω (siteB b (.inr (true, i)))).2.2 = false
      rw [hf]
      rfl
  · rw [Bool.not_eq_true] at h1
    rw [h1] at h
    have h2 : (if fr b then (F ω (.fresh b i)).2.1.1 else e.2 i) + devZ S (F ω) b i = true :=
      (add_zero _).symm.trans h
    by_cases h3 : devZ S (F ω) b i = true
    · obtain ⟨z, k, hz, hf⟩ := exists_of_devZ (F ω) hm h3
      refine Or.inr ⟨(.inl (z, k, i), false), mem_flipSite.mpr (Or.inl ⟨z, k, hz, rfl⟩),
        hon _ _ _ ?_⟩
      change F ω (.cpl z k b i) ∈ parK S fr mxd (.cpl z k b i) false
      rw [parK_cpl hz]
      exact hf
    · rw [Bool.not_eq_true] at h3
      rw [h3] at h2
      have h4 := (add_zero _).symm.trans h2
      cases hb : fr b
      · rw [hb] at h4
        exact Or.inl h4
      · rw [hb] at h4
        refine Or.inr (h0 false hb fun hf => Bool.false_ne_true (Eq.trans (Eq.symm ?_) h4))
        change (F ω (siteB b (.inr (false, i)))).2.1.1 = false
        rw [hf]
        rfl

variable {β₀ g lam : ℝ≥0∞} {e : Ω → LErr n}

/-- The rate at which a qubit of the block `b` is flipped. -/
noncomputable def flipW (S : κ → β → Bool) (fr : β → Bool) (r : ℕ) (q' : Bool → ℝ≥0∞) (b : β)
    (m : Bool) : ℝ≥0∞ := (cntF S fr r b m : ℕ) * q' false

/-- **Every qubit of `K` of a block without mark is flipped** at the end. -/
theorem locDom_errs (hg : 1 ≤ g) (b : β)
    (hon : ∀ y k ω, F ω (siteB b y) ∈ parK S fr mxd (siteB b y) k → ω ∈ on (y, k)) (m : Bool)
    (K : Finset (Fin n)) :
    LocDom (fun p : LPat n => {ω | p.Match (e ω)}) (LPat.wt β₀ g lam) on (fun y => q' y.2)
      {ω | (e ω).1 = false ∧ ¬Mark S (F ω) b ∧
        ∀ i ∈ K, (errZ S fr (F ω) b (e ω)).2 i + (bif m then (F ω (.mx b i)).2.2 else 0) = true}
      (g * (lam + flipW S fr r q' b m) ^ #K) := by
  refine (locDom_flips hg K (fun i => flipSite S fr b m i)
    (fun i _ j _ h => flipSite_disjoint b m h) fun i _ => le_of_eq ?_).mono (fun ω hω i hi => ?_)
      le_rfl
  · rw [flipW, ← card_flipSite b m i, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun y hy => ?_
    rcases mem_flipSite.mp hy with ⟨_, _, -, rfl⟩ | ⟨_, -, rfl⟩ <;> rfl
  · rcases exists_flipSite hon hω.2.1 m (hω.2.2 i hi) with h | h
    · exact Or.inl ⟨hω.1, h⟩
    · exact Or.inr h

/-- **The errors of a block after the parity measurements** match a pattern. -/
theorem locDom_errZ (hg : 1 ≤ g) (b : β)
    (hon : ∀ y k ω, F ω (siteB b y) ∈ parK S fr mxd (siteB b y) k → ω ∈ on (y, k)) (s : LPat n) :
    LocDom (fun p : LPat n => {ω | p.Match (e ω)}) (LPat.wt β₀ g lam) on (fun y => q' y.2)
      {ω | s.Match (errZ S fr (F ω) b (e ω))}
      (s.wt (β₀ + markW S n r q' b) g (lam + flipW S fr r q' b false)) := by
  classical
  let pt : LPat n → Set Ω := fun p => {ω | p.Match (e ω)}
  have h1 : pt (some ∅) = Set.univ := Set.eq_univ_of_forall fun ω => LPat.match_empty (e ω)
  rcases s with _ | s
  · refine ((locDom_pat (none : LPat n)).union (locDom_mark (pt := pt) (W := LPat.wt β₀ g lam)
      (q' := q') h1 LPat.wt_empty b markSite (fun y ω => hon (.inl y) true ω) fun _ => rfl)).mono
      (fun ω hω => ?_) le_rfl
    rcases Bool.or_eq_true_iff.mp hω with h | h
    · exact Or.inl h
    · exact Or.inr (of_decide_eq_true h)
  · by_cases hs : s = ∅
    · subst hs
      rw [LPat.wt_empty]
      exact (locDom_univ (pt := pt) (W := LPat.wt β₀ g lam) h1 LPat.wt_empty).mono
        (Set.subset_univ _) le_rfl
    · simp only [LPat.wt, hs, ite_false]
      refine (locDom_errs hg b hon false s).mono (fun ω hω => ?_) le_rfl
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hs
      have h2 := Bool.or_eq_false_iff.mp (hω i hi).1
      exact ⟨h2.1, of_decide_eq_false h2.2, fun i hi => (add_zero _).trans (hω i hi).2⟩

/-- **A measured block is bad** if it is marked or its majority is wrong. -/
def Bad {t : ℕ} (S : κ → β → Bool) (fr : β → Bool) (F : Lab β κ (2 * t + 1) r → Fault) (b : β)
    (e : LErr (2 * t + 1)) : Prop := e.1 = true ∨ Mark S F b ∨ failZ S fr F b e = true

/-- The weight of a bad block. -/
noncomputable def badW (t : ℕ) (S : κ → β → Bool) (fr : β → Bool) (r : ℕ) (q' : Bool → ℝ≥0∞)
    (β₀ g lam : ℝ≥0∞) (b : β) : ℝ≥0∞ :=
  β₀ + (markW S (2 * t + 1) r q' b +
    ((2 * t + 1).choose (t + 1) : ℕ) * (g * (lam + flipW S fr r q' b true) ^ (t + 1)))

/-- **The weight of a bad block.** -/
theorem locDom_bad {t : ℕ} {on : BSite κ (2 * t + 1) r × Bool → Set Ω}
    {F : Ω → Lab β κ (2 * t + 1) r → Fault} {e : Ω → LErr (2 * t + 1)} (hg : 1 ≤ g) (b : β)
    (hon : ∀ y k ω, F ω (siteB b y) ∈ parK S fr mxd (siteB b y) k → ω ∈ on (y, k)) :
    LocDom (fun p : LPat (2 * t + 1) => {ω | p.Match (e ω)}) (LPat.wt β₀ g lam) on
      (fun y => q' y.2) {ω | Bad S fr (F ω) b (e ω)} (badW t S fr r q' β₀ g lam b) := by
  classical
  let pt : LPat (2 * t + 1) → Set Ω := fun p => {ω | p.Match (e ω)}
  have h1 : pt (some ∅) = Set.univ := Set.eq_univ_of_forall fun ω => LPat.match_empty (e ω)
  refine ((locDom_pat (none : LPat (2 * t + 1))).union
    ((locDom_mark (pt := pt) (W := LPat.wt β₀ g lam) (q' := q') h1 LPat.wt_empty b markSite
      (fun y ω => hon (.inl y) true ω) fun _ => rfl).union
      (Dom.biUnion (powersetCard (t + 1) (univ : Finset (Fin (2 * t + 1))))
        (v := fun _ => g * (lam + flipW S fr r q' b true) ^ (t + 1)) fun K hK =>
          (locDom_errs (β₀ := β₀) (lam := lam) (e := e) (F := F) (q' := q') hg b hon true
            K).mono le_rfl (by rw [(mem_powersetCard.mp hK).2])))).mono (fun ω hω => ?_)
              (le_of_eq ?_)
  · by_cases h2 : (e ω).1 = true
    · exact Or.inl h2
    · by_cases h3 : Mark S (F ω) b
      · exact Or.inr (Or.inl h3)
      · refine Or.inr (Or.inr ?_)
        have h4 : failZ S fr (F ω) b (e ω) = true := (hω.resolve_left h2).resolve_left h3
        obtain ⟨K, hK, hc⟩ := exists_subset_card_eq (BiasedRep.le_card_of_maj_ne
          (v := fun i => (errZ S fr (F ω) b (e ω)).2 i + (F ω (.mx b i)).2.2) (fun h0 =>
            Bool.false_ne_true (h0.symm.trans h4)))
        refine Set.mem_iUnion₂.mpr ⟨K, mem_powersetCard.mpr ⟨subset_univ K, hc⟩,
          Bool.not_eq_true _ ▸ h2, h3, fun i hi => ?_⟩
        have h5 := (mem_filter.mp (hK hi)).2
        exact (Bool.not_eq_false _).mp h5
  · rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rfl

end Weights

end BiasedDirect
