/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParSched

/-!
# Faulty wait locations are faults of the location they precede

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.3 (storage
errors at wait locations), Section 15.5.1 (a gate preceded by wait locations is a gate with a
larger error rate), with Definitions 10.2 and 14.1 for the noise.

In the filled circuit `QSpec.wfill` the wait locations before a location `j` act on the qubits
of `j` and directly precede it. A realization of the filled circuit with block-local CP faults
seeing the selected gate is therefore a realization of the circuit itself: the location `j`
of the circuit is the composition of its waits and of `j`, faulty when one of them is. Under
adversarial noise the rate of `j` becomes at most the sum of the rates of its group.

No hypothesis on the schedule is needed.

## Main statements

* `QK.gate_idle`: the ideal wait location is the identity.
* `QSpec.exists_real_wfill`: a realization of the filled circuit with faults confined to `F'`
  has the outcome distribution of a realization of the circuit with faults confined to the
  locations a location of `F'` is attributed to.
* `QSpec.exists_advNoise_wfill`: the same for adversarial noise, with the rates added over
  each group.
* `QSpec.profileReduces_wfill`: with groups of at most `D` locations, the rate of an injection
  is unchanged and the rate of the other locations is multiplied by at most `D`.
-/

open Finset
open scoped Kronecker Matrix

/-! ### Families acting on the environment only -/

namespace HilbertStrip

namespace KFam

variable {X L R : Type} [DecidableEq L] [Fintype R] [DecidableEq R]

/-- **The composition of a list of families**, the first member of the list applied first. -/
def ofList [Fintype X] [DecidableEq X] : List (KFam X) → KFam X
  | [] => one
  | F :: l => (ofList l).comp F

/-- The action of a composition of a list of families is the composition of their actions. -/
theorem app_ofList [Fintype X] [DecidableEq X] (l : List (KFam X)) (ρ : Matrix X X ℂ) :
    (ofList l).app ρ = HilbertStrip.listComp (fun F => F.app) l ρ := by
  induction l generalizing ρ with
  | nil => exact app_one ρ
  | cons F l ih => exact (app_comp _ _ ρ).trans (ih _)

/-- A composition of trace-preserving families is trace preserving. -/
theorem isTP_ofList [Fintype X] [DecidableEq X] :
    ∀ {l : List (KFam X)}, (∀ F ∈ l, F.IsTP) → (ofList l).IsTP
  | [], _ => isTP_one
  | F :: _, h => (isTP_ofList fun G hG => h G (List.mem_cons_of_mem F hG)).comp
      (h F List.mem_cons_self)

/-- **A trace-preserving family acting on the environment only**: every Kraus operator is
`1 ⊗ A k`, with `∑ (A k)† A k = 1`. -/
def IsEnvTP (K : KFam (L × R)) : Prop :=
  ∃ A : K.idx → Matrix R R ℂ, (∀ k, K.op k = 1 ⊗ₖ A k) ∧ ∑ k, (A k)ᴴ * A k = 1

/-- The identity acts on the environment only. -/
theorem isEnvTP_one : (one : KFam (L × R)).IsEnvTP :=
  ⟨fun _ => 1, fun _ => Matrix.one_kronecker_one.symm, by
    change ∑ _k : Unit, (1 : Matrix R R ℂ)ᴴ * 1 = 1
    simp⟩

/-- Families acting on the environment only compose to such a family. -/
theorem IsEnvTP.comp [Fintype L] {F G : KFam (L × R)} (hF : F.IsEnvTP) (hG : G.IsEnvTP) :
    (F.comp G).IsEnvTP := by
  obtain ⟨A, hA, hsA⟩ := hF
  obtain ⟨B, hB, hsB⟩ := hG
  refine ⟨fun p => A p.2 * B p.1, fun p => ?_, ?_⟩
  · change F.op p.2 * G.op p.1 = _
    rw [hA, hB, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · rw [sum_comp_idx]
    calc ∑ g, ∑ k, (A k * B g)ᴴ * (A k * B g) = ∑ g, (B g)ᴴ * (∑ k, (A k)ᴴ * A k) * B g := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp only [hsA, Matrix.mul_one, hsB]

/-- A composition of a list of families acting on the environment only acts on the environment
only. -/
theorem isEnvTP_ofList [Fintype L] :
    ∀ {l : List (KFam (L × R))}, (∀ F ∈ l, F.IsEnvTP) → (ofList l).IsEnvTP
  | [], _ => isEnvTP_one
  | F :: _, h => (isEnvTP_ofList fun G hG => h G (List.mem_cons_of_mem F hG)).comp
      (h F List.mem_cons_self)

end KFam

/-- **An ideal location followed by a family acting on the environment only** (applied first) is
an ideal location of the same instrument, reporting the same outcomes. -/
theorem IdealCM.comp_isEnvTP {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    {G : KFam L} {F E : KFam (L × R)} {cl : F.idx → G.idx} (h : IdealCM G F cl)
    (hE : E.IsEnvTP) : IdealCM G (F.comp E) fun p => cl p.2 := by
  classical
  obtain ⟨A, hA, hs⟩ := h
  obtain ⟨B, hB, hsB⟩ := hE
  refine ⟨fun p => A p.2 * B p.1, fun p => ?_, fun a => ?_⟩
  · change F.op p.2 * E.op p.1 = _
    rw [hA, hB, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  · have ha := hs a
    rw [Finset.sum_filter] at ha ⊢
    rw [KFam.sum_comp_idx]
    calc ∑ g, ∑ k, (if cl k = a then (A k * B g)ᴴ * (A k * B g) else 0)
        = ∑ g, (B g)ᴴ * (∑ k, if cl k = a then (A k)ᴴ * A k else 0) * B g := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          split_ifs <;> simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by simp only [ha, Matrix.mul_one, hsB]

end HilbertStrip

/-- **Block-locality on a larger set of blocks.** -/
theorem HilbertMB.IsBlockLocal.mono {B Lb Eb : Type}
    {M : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ} {S T : Finset B}
    (h : HilbertMB.IsBlockLocal M S) (hST : S ⊆ T) : HilbertMB.IsBlockLocal M T :=
  Matrix.IsSupportedOn.mono h hST

/-- **A composition of a list of block-local families is block-local.** -/
theorem HilbertStrip.KFam.isBlockLocal_ofList {B Lb Eb : Type} [Fintype B] [DecidableEq B]
    [Fintype Lb] [DecidableEq Lb] [Fintype Eb] [DecidableEq Eb] {S : Finset B} :
    ∀ {l : List (KFam ((B → Lb) × (B → Eb)))}, (∀ F ∈ l, ∀ k, HilbertMB.IsBlockLocal (F.op k) S) →
      ∀ k, HilbertMB.IsBlockLocal ((ofList l).op k) S
  | [], _, _ => HilbertMB.MemTower.isBlockLocal_one' S
  | F :: _, h, k => (isBlockLocal_ofList (fun G hG => h G (List.mem_cons_of_mem F hG)) k.2).mul
      (h F List.mem_cons_self k.1)

/-- **The run of a realization is the composition of the steps of its locations.** -/
theorem HilbertStrip.CMCircuit.Realization.step_chain_eq {n : ℕ} {L M Out R : Type} [Fintype L]
    [DecidableEq L] {C : CMCircuit n L M Out} [Fintype R] [DecidableEq R]
    {F : Finset (Fin (n + 2))} (r : C.Realization R F) :
    (CKFam.chain r.locN 0 (n + 2)).step =
      listComp (fun y => (r.loc y).step) (List.finRange (n + 2)) := by
  rw [CKFam.step_chain_eq_listComp, ← List.range_eq_range', ← List.map_coe_finRange_eq_range,
    listComp_map]
  congr 1
  funext y
  simp [Realization.locN, y.isLt]

namespace HilbertMB

namespace MemTower

open HilbertStrip

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- **The ideal wait location is the identity**, whatever the memory. -/
theorem QK.gate_idle (q : Q) (m : Q → F2) (o : (QK.idle q).op.O) :
    (QK.idle q).op.gate m o = 1 := by
  change BlockCode.place1 q (MemEC.phaseM 0) = 1
  have : MemEC.phaseM 0 = 1 := by
    rw [MemEC.phaseM, ← Matrix.diagonal_one]
    congr 1
    funext b
    simp
  rw [this, BlockCode.place1, Function.update_eq_self_iff.2 rfl]
  exact Matrix.piKron_one

namespace QK

/-- **The outcome of a location read as an outcome of an equal location.** -/
def oCast {a b : QK Q} (h : a = b) (o : a.op.O) : b.op.O :=
  cast (congrArg (fun c : QK Q => c.op.O) h) o

/-- **An instrument of a location read as an instrument of an equal location.** -/
def gCast {X : Type} {a b : QK Q} (h : a = b) (g : b.op.O → X) : a.op.O → X :=
  fun o => g (oCast h o)

/-- The ideal instrument of a location, read along an equality of locations. -/
theorem gCast_gate {a b : QK Q} (h : a = b) (m : Q → F2) :
    gCast h (b.op.gate m) = a.op.gate m := by
  subst h
  rfl

omit [Fintype Q] in
/-- The memory update of a location, read along an equality of locations. -/
theorem upd_oCast {a b : QK Q} (h : a = b) (m : Q → F2) (o : a.op.O) :
    b.op.upd m (oCast h o) = a.op.upd m o := by
  subst h
  rfl

/-- The ideal instrument of a location equal to a wait location is the identity. -/
theorem gate_eq_one_of_eq_idle {a : QK Q} {q : Q} (h : a = QK.idle q) (m : Q → F2) :
    a.op.gate m = fun _ => 1 := by
  subst h
  funext o
  exact gate_idle q m o

omit [Fintype Q] in
/-- A location equal to a wait location leaves the memory unchanged. -/
theorem upd_eq_of_eq_idle {a : QK Q} {q : Q} (h : a = QK.idle q) (m : Q → F2) (o : a.op.O) :
    a.op.upd m o = m := by
  subst h
  rfl

omit [Fintype Q] in
/-- The qubits of a location, as a list, are its qubits. -/
theorem mem_supp_of_mem_qs {a : QK Q} {q : Q} (h : q ∈ a.qs) : q ∈ a.supp := by
  cases a <;> simp_all [QK.qs, QK.supp, QK.op, MemEC.QOp.supp]

/-- **An ideal wait location acts on the environment only.** -/
theorem isEnvTP_of_idealCM_idle {R : Type} [Fintype R] [DecidableEq R] {a : QK Q} {q : Q}
    (h : a = QK.idle q) {m : Q → F2} {K : KFam ((Q → F2) × R)} {cl : K.idx → a.op.O}
    (hK : IdealCM ⟨a.op.O, a.op.gate m⟩ K cl) : K.IsEnvTP := by
  subst h
  obtain ⟨B, hB, hs⟩ := hK
  refine ⟨B, fun k => by rw [hB k]; exact congrArg (· ⊗ₖ B k) (gate_idle q m (cl k)), ?_⟩
  have h1 := hs ()
  convert h1 using 2
  ext k
  simp only [Finset.mem_univ, Finset.mem_filter, true_and, true_iff]
  rfl

/-- **Ideal locations of equal locations.** -/
theorem idealCM_cast {R : Type} [Fintype R] [DecidableEq R] {a b : QK Q} (h : a = b)
    (m : Q → F2) {I : Type} [Fintype I]
    (op : (a.op.O → Matrix (Q → F2) (Q → F2) ℂ) → I → Matrix ((Q → F2) × R) ((Q → F2) × R) ℂ)
    (outc : (a.op.O → Matrix (Q → F2) (Q → F2) ℂ) → I → a.op.O)
    (hi : IdealCM ⟨a.op.O, a.op.gate m⟩ ⟨I, op (a.op.gate m)⟩ (outc (a.op.gate m))) :
    IdealCM ⟨b.op.O, b.op.gate m⟩ ⟨I, op (gCast h (b.op.gate m))⟩
      fun k => oCast h (outc (gCast h (b.op.gate m)) k) := by
  subst h
  exact hi

end QK

namespace QSpec

/-! ### The groups of the filled circuit -/

omit [Fintype Q] [DecidableEq Q] in
/-- The maps of `0, …, c` applied in order: those of `0, …, c - 1`, then that of `c`. -/
theorem listComp_finRange_succ {α : Type*} {c : ℕ} (T : Fin (c + 1) → α → α) :
    listComp T (List.finRange (c + 1)) =
      T (Fin.last c) ∘ listComp (T ∘ Fin.castSucc) (List.finRange c) := by
  rw [List.finRange_succ_last, listComp_append, listComp_map]
  rfl

section Group

variable (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ)

/-- **The wait location `t` before the location `j`** in the filled circuit. -/
def wy (j : Fin (n + 2)) (t : Fin (A.wcells τ j).length) : Fin (A.wn τ + 2) :=
  A.wEq τ ⟨j, Fin.castSucc t⟩

/-- **The location `j` in the filled circuit**, the last of its group. -/
abbrev wl (j : Fin (n + 2)) : Fin (A.wn τ + 2) :=
  A.wEq τ ⟨j, A.wlast τ j⟩

/-- The wait locations before `j` are wait locations on qubits of `j`. -/
theorem wfill_kind_wy (j : Fin (n + 2)) (t : Fin (A.wcells τ j).length) :
    (A.wfill τ).kind (A.wy τ j t) = QK.idle (A.wcells τ j)[t.val].1 :=
  A.wfill_kind_wait τ j _ t.isLt

/-- The instrument selected at a wait location is the identity, whatever the memory. -/
theorem gate_wy (j : Fin (n + 2)) (t : Fin (A.wcells τ j).length) (m : Q → F2) :
    (A.wfill τ).circuit.gate (A.wy τ j t) m = fun _ => 1 :=
  QK.gate_eq_one_of_eq_idle (A.wfill_kind_wy τ j t) m

/-- A wait location leaves the memory unchanged. -/
theorem upd_wy (j : Fin (n + 2)) (t : Fin (A.wcells τ j).length) (m : Q → F2)
    (o : (A.wfill τ).circuit.O (A.wy τ j t)) : (A.wfill τ).circuit.upd (A.wy τ j t) m o = m :=
  QK.upd_eq_of_eq_idle (A.wfill_kind_wy τ j t) m o

/-- The instrument selected at `j` in the filled circuit is that of `j` in the circuit. -/
theorem gCast_gate_wl (j : Fin (n + 2)) (m : Q → F2) :
    QK.gCast (A.wfill_kind_last τ j) (A.circuit.gate j m) =
      (A.wfill τ).circuit.gate (A.wl τ j) m :=
  QK.gCast_gate _ m

/-- The memory update of `j` in the filled circuit is that of `j` in the circuit. -/
theorem upd_wl (j : Fin (n + 2)) (m : Q → F2) (o : (A.wfill τ).circuit.O (A.wl τ j)) :
    A.circuit.upd j m (QK.oCast (A.wfill_kind_last τ j) o) =
      (A.wfill τ).circuit.upd (A.wl τ j) m o :=
  QK.upd_oCast _ m o

/-- The location `j` acts on the same qubits in the filled circuit. -/
theorem blk_wl (j : Fin (n + 2)) : (A.wfill τ).blk (A.wl τ j) = A.blk j := by
  unfold QSpec.blk wl
  rw [A.wfill_kind_last]

/-- The wait locations before `j` act on qubits of `j`. -/
theorem blk_wy_subset (j : Fin (n + 2)) (t : Fin (A.wcells τ j).length) :
    (A.wfill τ).blk (A.wy τ j t) ⊆ A.blk j := by
  unfold QSpec.blk
  rw [A.wfill_kind_wy]
  intro x hx
  have hx' : x = (A.wcells τ j)[t.val].1 := by
    simpa [QK.idle, QK.supp, QK.op, MemEC.QOp.supp] using hx
  subst hx'
  apply QK.mem_supp_of_mem_qs
  have hm := List.getElem_mem t.isLt
  simp only [wcells, List.mem_flatMap, List.mem_map] at hm
  obtain ⟨q, hq, s, -, hs⟩ := hm
  have h' : (A.wcells τ j)[t.val] = (q, τ j - A.gap τ j q + s) := hs.symm
  rw [h']
  exact hq

/-- The position in the filled circuit of the first location of the group of `k`. -/
def offN (k : ℕ) : ℕ :=
  ∑ i ∈ range k, if h : i < n + 2 then A.wlen τ ⟨i, h⟩ else 0

/-- The position of the location `t` of the group of `j` in the filled circuit. -/
theorem val_wEq (j : Fin (n + 2)) (t : Fin (A.wlen τ j)) :
    (A.wEq τ ⟨j, t⟩).val = A.offN τ j.val + t.val := by
  simp only [wEq, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  rw [offN, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left_of_eq_true (eq_true (i.isLt.trans j.isLt))]
  rfl

/-- The first positions of the groups increase. -/
theorem offN_mono {k k' : ℕ} (h : k ≤ k') : A.offN τ k ≤ A.offN τ k' :=
  Finset.sum_le_sum_of_subset (range_subset_range.2 h)

/-- The group of `j + 1` starts after the `wlen τ j` locations of the group of `j`. -/
theorem offN_succ (j : Fin (n + 2)) : A.offN τ (j.val + 1) = A.offN τ j.val + A.wlen τ j := by
  rw [offN, sum_range_succ, dite_eq_left_of_eq_true (eq_true j.isLt)]
  rfl

/-- **The attribution is monotone**: the groups follow each other in the filled circuit. -/
theorem wattr_mono {a b : Fin (A.wn τ + 2)} (h : a ≤ b) : A.wattr τ a ≤ A.wattr τ b := by
  obtain ⟨⟨ja, ta⟩, rfl⟩ := (A.wEq τ).surjective a
  obtain ⟨⟨jb, tb⟩, rfl⟩ := (A.wEq τ).surjective b
  rw [wattr_wEq, wattr_wEq]
  by_contra hlt
  have hlt' : jb.val + 1 ≤ ja.val := by
    have := not_le.1 hlt
    rw [Fin.lt_def] at this
    omega
  have h0 : (A.wEq τ ⟨ja, ta⟩).val ≤ (A.wEq τ ⟨jb, tb⟩).val := h
  have h3 := A.offN_mono τ hlt'
  have h4 := A.offN_succ τ jb
  have h5 := tb.isLt
  rw [val_wEq, val_wEq] at h0
  omega

/-- **The locations of the filled circuit attributed to `j`**, in order, are its group. -/
theorem filter_wattr (j : Fin (n + 2)) :
    ((List.finRange (A.wn τ + 2)).filter fun y => (A.wattr τ y).val = j.val) =
      (List.finRange (A.wlen τ j)).map fun t => A.wEq τ ⟨j, t⟩ := by
  have hinj : Function.Injective fun t : Fin (A.wlen τ j) => A.wEq τ ⟨j, t⟩ := fun s t h => by
    have h' := congrArg Fin.val h
    simp only [val_wEq] at h'
    exact Fin.ext (by omega)
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => absurd (h1.trans h2)
    (lt_irrefl a)) ((List.pairwise_lt_finRange _).filter _) ?_ ?_
  · rw [List.pairwise_map]
    refine (List.pairwise_lt_finRange _).imp fun {s t} hst => ?_
    rw [Fin.lt_def, val_wEq, val_wEq]
    rw [Fin.lt_def] at hst
    omega
  · refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
      ((List.nodup_finRange _).map hinj)).2 fun y => ?_
    simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map, decide_eq_true_eq]
    constructor
    · intro h
      obtain ⟨⟨j', t⟩, rfl⟩ := (A.wEq τ).surjective y
      rw [wattr_wEq] at h
      obtain rfl := Fin.ext h
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      rw [wattr_wEq]

end Group

/-! ### The realization of the circuit from a realization of the filled circuit -/

section Real

variable {A : QSpec Q n Out} {τ : Fin (n + 2) → ℕ} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  {F' : Finset (Fin (A.wn τ + 2))}
  (rr : (A.wfill τ).circuit.ViewLocalRealization (A.wfill τ).blk Eb F')

/-- **The wait location `t` before `j`** as a family of Kraus operators, its selected
instrument being the identity. -/
noncomputable def waitK (j : Fin (n + 2)) (t : Fin (A.wcells τ j).length) :
    KFam ((Q → F2) × (Q → Eb)) :=
  ⟨rr.I (A.wy τ j t), rr.op (A.wy τ j t) fun _ => 1⟩

/-- **The wait locations before `j`**, applied in order, as one family of Kraus operators. -/
noncomputable def waitFam (j : Fin (n + 2)) : KFam ((Q → F2) × (Q → Eb)) :=
  KFam.ofList ((List.finRange _).map (waitK rr j))

/-- **The group of `j`**: its wait locations, then `j` with the selected instrument `g`. -/
noncomputable def groupK (j : Fin (n + 2)) (g : A.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ) :
    KFam ((Q → F2) × (Q → Eb)) :=
  KFam.comp ⟨rr.I (A.wl τ j), rr.op (A.wl τ j) (QK.gCast (A.wfill_kind_last τ j) g)⟩
    (waitFam rr j)

/-- The wait locations before `j` are trace preserving. -/
theorem isTP_waitFam (j : Fin (n + 2)) : (waitFam rr j).IsTP := by
  refine KFam.isTP_ofList fun F hF => ?_
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  have h := rr.tp (A.wy τ j t) 0
  rw [A.gate_wy] at h
  exact h

/-- The group of `j` is trace preserving. -/
theorem isTP_groupK (j : Fin (n + 2)) (m : Q → F2) : (groupK rr j (A.circuit.gate j m)).IsTP := by
  refine KFam.IsTP.comp ?_ (isTP_waitFam rr j)
  have h := rr.tp (A.wl τ j) m
  rw [← A.gCast_gate_wl] at h
  exact h

/-- A group without faulty location is an ideal location of the instrument of `j`. -/
theorem idealCM_groupK {j : Fin (n + 2)} (hj : j ∉ F'.image (A.wattr τ)) (m : Q → F2) :
    IdealCM (A.circuit.gateK j m) (groupK rr j (A.circuit.gate j m)) fun p =>
      QK.oCast (A.wfill_kind_last τ j)
        (rr.outc (A.wl τ j) (QK.gCast (A.wfill_kind_last τ j) (A.circuit.gate j m)) p.2) := by
  have hl : A.wl τ j ∉ F' := fun h => hj (mem_image.2 ⟨_, h, A.wattr_wEq τ j _⟩)
  have h1 := QK.idealCM_cast (A.wfill_kind_last τ j) m (rr.op (A.wl τ j)) (rr.outc (A.wl τ j))
    (rr.ideal _ hl m)
  refine h1.comp_isEnvTP (KFam.isEnvTP_ofList fun F hF => ?_)
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
  have ht : A.wy τ j t ∉ F' := fun h => hj (mem_image.2 ⟨_, h, A.wattr_wEq τ j _⟩)
  have h2 := QK.isEnvTP_of_idealCM_idle (A.wfill_kind_wy τ j t) (rr.ideal _ ht 0)
  rw [A.gate_wy] at h2
  exact h2

/-- The group of `j` acts on the qubits of `j` and their environments. -/
theorem isBlockLocal_groupK (j : Fin (n + 2)) (m : Q → F2)
    (p : (groupK rr j (A.circuit.gate j m)).idx) :
    IsBlockLocal ((groupK rr j (A.circuit.gate j m)).op p) (A.blk j) := by
  change IsBlockLocal (rr.op (A.wl τ j) (QK.gCast _ (A.circuit.gate j m)) p.2 *
    (waitFam rr j).op p.1) _
  refine IsBlockLocal.mul ?_ (KFam.isBlockLocal_ofList (fun F hF k => ?_) p.1)
  · have h := rr.loc_local (A.wl τ j) m p.2
    rw [← A.gCast_gate_wl, A.blk_wl] at h
    exact h
  · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hF
    have h := rr.loc_local (A.wy τ j t) 0 k
    rw [A.gate_wy] at h
    exact h.mono (A.blk_wy_subset τ j t)

/-- **The realization of the circuit whose location `j` is the group of `j`** in the filled
circuit: same environment, the Kraus operators of the waits and then of `j`. -/
noncomputable def wReal : A.circuit.ViewLocalRealization A.blk Eb (F'.image (A.wattr τ)) where
  env := rr.env
  env_psd := rr.env_psd
  env_trace := rr.env_trace
  I j := (waitFam rr j).idx × rr.I (A.wl τ j)
  instFintypeI _ := inferInstance
  instDecEqI _ := Classical.decEq _
  op j g := (groupK rr j g).op
  outc j g p := QK.oCast (A.wfill_kind_last τ j)
    (rr.outc (A.wl τ j) (QK.gCast (A.wfill_kind_last τ j) g) p.2)
  tp j m := isTP_groupK rr j m
  ideal _ hj m := idealCM_groupK rr hj m
  loc_local j m p := isBlockLocal_groupK rr j m p

/-- A wait location acts on every branch of the memory by its Kraus operators. -/
theorem step_wy (j : Fin (n + 2)) (t : Fin (A.wcells τ j).length)
    (ρ : (Q → F2) → Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ) :
    (rr.toViewRealization.loc (A.wy τ j t)).step ρ = fun m => (waitK rr j t).app (ρ m) := by
  funext m'
  simp only [CKFam.step, CMCircuit.ViewRealization.loc, A.gate_wy, A.upd_wy]
  rw [Finset.sum_eq_single m' (fun m _ hm => Finset.sum_eq_zero fun k _ => ite_eq_right hm)
    (fun h => absurd (mem_univ _) h)]
  exact Finset.sum_congr rfl fun k _ => ite_eq_left rfl

/-- Wait locations applied in order act on every branch of the memory by the composition of their
families. -/
theorem listComp_step_wy (j : Fin (n + 2)) :
    ∀ (l : List (Fin (A.wcells τ j).length))
      (ρ : (Q → F2) → Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ),
      listComp (fun t => (rr.toViewRealization.loc (A.wy τ j t)).step) l ρ =
        fun m => (KFam.ofList (l.map (waitK rr j))).app (ρ m)
  | [], ρ => funext fun m => (KFam.app_one (ρ m)).symm
  | t :: l, ρ => by
    rw [listComp_cons, Function.comp_apply, step_wy, listComp_step_wy j l]
    funext m
    exact (KFam.app_comp _ _ _).symm

/-- The location `j` of the realization of the circuit is its wait locations, then `j`. -/
theorem step_wReal (j : Fin (n + 2))
    (ρ : (Q → F2) → Matrix ((Q → F2) × (Q → Eb)) ((Q → F2) × (Q → Eb)) ℂ) :
    ((wReal rr).toViewRealization.loc j).step ρ =
      (rr.toViewRealization.loc (A.wl τ j)).step fun m => (waitFam rr j).app (ρ m) := by
  funext m'
  simp only [CKFam.step, CMCircuit.ViewRealization.loc, wReal, groupK, KFam.comp_op,
    A.upd_wl]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hg := A.gCast_gate_wl τ j m
  refine (Fintype.sum_prod_type _).trans ?_
  rw [Finset.sum_comm, hg]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hc : (A.wfill τ).circuit.upd (A.wl τ j) m
    (rr.outc (A.wl τ j) ((A.wfill τ).circuit.gate (A.wl τ j) m) k) = m'
  · simp only [hc, ↓reduceIte, KFam.app, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc]
  · simp only [hc, ↓reduceIte, Finset.sum_const_zero]

/-- The steps of the group of `j` in the filled circuit compose to the step of `j`. -/
theorem listComp_group (j : Fin (n + 2)) :
    listComp (fun y => (rr.toViewRealization.loc y).step)
      ((List.finRange (A.wlen τ j)).map fun t => A.wEq τ ⟨j, t⟩) =
      ((wReal rr).toViewRealization.loc j).step := by
  rw [listComp_map]
  refine (listComp_finRange_succ (c := (A.wcells τ j).length)
    ((fun y => (rr.toViewRealization.loc y).step) ∘ fun t => A.wEq τ ⟨j, t⟩)).trans ?_
  funext ρ
  rw [step_wReal]
  exact congrArg (rr.toViewRealization.loc (A.wl τ j)).step (listComp_step_wy rr j _ ρ)

/-- The final state of the realization of the circuit is that of the filled circuit. -/
theorem state_wReal : (wReal rr).toViewRealization.toRealization.state (n + 2) =
    rr.toViewRealization.toRealization.state (A.wn τ + 2) := by
  unfold CMCircuit.Realization.state
  rw [CMCircuit.Realization.step_chain_eq, CMCircuit.Realization.step_chain_eq,
    listComp_finRange_regroup _ (fun y => (A.wattr τ y).val) (fun y => (A.wattr τ y).isLt)
      fun a b hab hba => absurd hba (not_lt.2 (A.wattr_mono τ hab.le)),
    ← List.map_coe_finRange_eq_range, listComp_map]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [A.filter_wattr τ j]
  exact (listComp_group rr j).symm

end Real

variable [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
/-- **Lemma 14.5 for wait locations**: a realization of the filled circuit with block-local CP
faults seeing the selected gate, confined to `F'`, has the outcome distribution of a
realization of the circuit in the same class, with faults confined to the locations to which
the locations of `F'` are attributed. -/
theorem exists_real_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ)
    {F' : Finset (Fin (A.wn τ + 2))}
    (r : (A.wfill τ).circuit.AnyViewRealization (A.wfill τ).blk F') :
    ∃ r0 : A.circuit.AnyViewRealization A.blk (F'.image (A.wattr τ)),
      r0.real.toViewRealization.out = r.real.toViewRealization.out := by
  refine ⟨⟨r.Eb, wReal r.real⟩, funext fun o => ?_⟩
  change (wReal r.real).toViewRealization.toRealization.out o =
    r.real.toViewRealization.toRealization.out o
  unfold CMCircuit.Realization.out
  rw [state_wReal]
  rfl

/-- **Adversarial noise on the filled circuit is adversarial noise on the circuit**: same
outcome distribution, the rate of a location at most the sum of the rates of its group
(its wait locations and itself). -/
theorem exists_advNoise_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise ((A.wfill τ).circuit.noisyViewAny (A.wfill τ).layout.blk) I) :
    ∃ ν₀ : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ ∑ y with A.wattr τ y = L, ν.rate y := by
  let R : LevelReduction ((A.wfill τ).circuit.noisyViewAny (A.wfill τ).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) :=
    { bad := fun Φ => Φ.image (A.wattr τ)
      malignant := fun L => (univ.filter fun y => A.wattr τ y = L).map
        ⟨fun y => {y}, singleton_injective⟩
      sim := fun r => A.exists_real_wfill τ r
      exists_disjoint_witness := fun Φ => by
        refine ⟨fun L => if h : ∃ y ∈ Φ, A.wattr τ y = L then {h.choose} else ∅,
          fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
        · have h : ∃ y ∈ Φ, A.wattr τ y = L := by simpa using hL
          simp only [h, ↓reduceDIte]
          exact ⟨mem_map.2 ⟨h.choose, mem_filter.2 ⟨mem_univ _, h.choose_spec.2⟩, rfl⟩,
            singleton_subset_iff.2 h.choose_spec.1⟩
        · have h : ∃ y ∈ Φ, A.wattr τ y = L := by simpa using hL
          have h' : ∃ y ∈ Φ, A.wattr τ y = L' := by simpa using hL'
          simp only [h, h', ↓reduceDIte, disjoint_singleton]
          intro he
          exact hne (h.choose_spec.2.symm.trans ((congrArg _ he).trans h'.choose_spec.2)) }
  refine ⟨R.reduce ν, R.reduce_out ν, fun L => le_of_eq ?_⟩
  rw [LevelReduction.reduce_rate]
  change ∑ S ∈ (univ.filter fun y => A.wattr τ y = L).map _, ∏ l ∈ S, ν.rate l = _
  rw [sum_map]
  simp

/-- **The two rates after absorbing the wait locations**: if every location is preceded by
fewer than `D` wait locations, noise with the rates `r` on the filled circuit is noise on the
circuit with the rate `r true` at the injections (they are preceded by no wait location) and
`D r false` at the other locations. -/
theorem profileReduces_wfill (A : QSpec Q n Out) (τ : Fin (n + 2) → ℕ) {D : ℕ}
    (hD : ∀ j, A.wlen τ j ≤ D) (I : Type) [Fintype I] {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((A.wfill τ).circuit.noisyViewAny (A.wfill τ).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) (A.wfill τ).injKind A.injKind r
      (fun b => if b then r true else D * r false) := by
  intro ν hν
  obtain ⟨ν₀, ho, hr0⟩ := A.exists_advNoise_wfill τ ν
  refine ⟨ν₀, ho, fun L => (hr0 L).trans ?_⟩
  have h1 : ∑ y with A.wattr τ y = L, ν.rate y ≤ ∑ y with A.wattr τ y = L, r (A.injKind L) :=
    Finset.sum_le_sum fun y hy => by
      have := hν y
      rwa [A.injKind_wfill, (Finset.mem_filter.1 hy).2] at this
  rw [Finset.sum_const, A.card_fibre_wattr, nsmul_eq_mul] at h1
  refine h1.trans ?_
  cases hL : A.injKind L
  · simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hD L)) (hr false)
  · have hR : (A.kind L).IsReset := QK.IsInj.isReset (by simpa [injKind] using hL)
    simp [A.wlen_of_isReset τ hR]

end QSpec

end MemTower

end HilbertMB
