/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.LayoutCircuit

/-!
# Decoding of a circuit with a layout that changes in time

The circuit of `LayoutCircuit.lean` for an arbitrary layout. A vertex of the matching graph is a
detector if its indicator function has a region (`Layout.IsLayoutFun`), and all other vertices are
boundary vertices. The same statement holds for both bases.

* `Layout.faultSign_eq`: the sign of a fault for a function on the vertices.
* `Layout.rate_le`: every link has at most `5/2` times its rate in the memory experiment.
* `Layout.fail_sum_le`: **the failure probability of an observable**, for every layout and every
  `p < 1/2450`, by the distances of its boundary vertices to the other boundary vertices.

The factor `5/2` holds for every operation separately: a waiting qubit has an error of a given type
with probability `2/3 p`, in the place of `4/15 p` for one qubit of a gate, and a preparation or a
measurement with probability `p`, in the place of `2/3 p` for a waiting qubit. For the layouts of
`StripGadget.lean` the threshold `1/1150` holds.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

/-- **The sign of a fault is the region at its wire.** -/
theorem TimedCircuit.IsRegionV.faultSign_eq {ι : Type} [DecidableEq ι] [Fintype ι]
    {C : TimedCircuit ι} {φ : ℕ → ι → CheckBasis} {u : ℕ → ι → F2} {R : ℕ → ι → F2}
    (h : C.IsRegionV φ u R) (μ : C.Mech) :
    C.faultSign φ R μ = (C.wire φ μ).elim 0 fun w => R w.1 w.2 := by
  obtain ⟨n, op, e₁, e₂⟩ := μ
  have h0 : ∀ b : CheckBasis, b.flips (0, 0) = 0 := by decide
  by_cases hop : op ∈ C.ops n
  swap
  · simp [faultSign, faultModel, wire, hop, h0]
  have hpauli : C.faultModel.pauli (n, op, e₁, e₂) = op.error (e₁, e₂) := ite_eq_left hop
  unfold faultSign
  rw [hpauli]
  simp only [wire, hop, ite_true]
  have hpull := h.pull n n.isLt op hop
  have hone : ∀ (b : CheckBasis) (x : F2), b.flips (0, 0) * x = 0 := fun b x => by
    rw [h0, zero_mul]
  have hsingle : ∀ (ψ : ι → CheckBasis) (r : ι → F2) (q : ι),
      ∑ i, (ψ i).flips ((Pi.single q e₁.1 : ι → F2) i, (Pi.single q e₁.2 : ι → F2) i) * r i =
        (ψ q).flips e₁ * r q := by
    intro ψ r q
    refine (sum_eq_single q (fun i _ hi => ?_) (by simp)).trans ?_
    · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi]
      exact hone _ _
    · rw [Pi.single_eq_same, Pi.single_eq_same]
  have hval : ∀ (x y : F2) (w : ℕ × ι), y = R w.1 w.2 →
      x * y = (if x = 1 then some w else none).elim 0 fun w => R w.1 w.2 := by
    intro x y w hy
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp [hy]
  cases op with
  | cnot c t =>
    have hct := C.cnot_ne n c t hop
    obtain ⟨-, -, h3, h4, h5⟩ := hpull
    have hE : ∑ i, (φ (n + 1) i).flips ((TimedOp.error (e₁, e₂) (.cnot c t) : Pauli ι).x i,
        (TimedOp.error (e₁, e₂) (.cnot c t) : Pauli ι).z i) * R (n + 1) i =
        (φ (n + 1) c).flips e₁ * R (n + 1) c + (φ (n + 1) c).flips e₂ * R (n + 1) t := by
      rw [← sum_subset (subset_univ {c, t}), sum_pair hct, ← h3]
      · simp [TimedOp.error, hct, hct.symm]
      · intro i _ hi
        simp only [mem_insert, mem_singleton, not_or] at hi
        simp [TimedOp.error, hi.1, hi.2, hone]
    refine hE.trans ?_
    simp only [TimedOp.wire]
    rcases F2.eq_zero_or_eq_one ((φ (n + 1) c).flips e₁) with a | a <;>
      rcases F2.eq_zero_or_eq_one ((φ (n + 1) c).flips e₂) with b | b <;>
      simp only [a, b, zero_mul, one_mul, zero_add, add_zero, zero_ne_one, ite_true, ite_false,
        Option.elim_none, Option.elim_some]
    split_ifs with hz
    · rw [h4, ite_eq_left hz]
    · rw [h5, ite_eq_right hz, add_comm]
  | meas b q => exact (hsingle _ _ q).trans (hval _ _ (↑n, q) rfl)
  | _ => exact (hsingle _ _ _).trans (hval _ _ (↑n + 1, _) rfl)

namespace FowlerCircuit

variable {m T : ℕ} {a : CheckBasis}

namespace Layout

variable {L : Layout m T} {R : Type} {A : Set (ℤ × ℤ × ℤ)}

/-- **The sign of a fault for a function on the vertices** is the sum of the function over the ends
of the link of the fault. -/
theorem faultSign_eq {f : ℤ × ℤ × ℤ → F2} (hf : L.IsLayoutFun a f) (μ : L.circuit.Mech) :
    L.circuit.faultSign (L.frame a) (L.region a f) μ = (L.lab a μ).elim 0 (endSum f) := by
  rw [(isRegionV hf).faultSign_eq, wire_eq]
  unfold lab
  cases hw : L.circuit.wire (FowlerCircuit.frame a) μ with
  | none => rfl
  | some w =>
    rw [Option.elim_some, Option.bind_some]
    refine Eq.trans ?_ (show potential a f w.1 (w.2.role a) = _ from rfl)
    unfold TimedCircuit.wire at hw
    split_ifs at hw with h
    obtain ⟨n, op, P⟩ := μ
    have hA := fun q hq => (mem_ops.1 h).elim fun o ho => not_absent_of_convert (q := q) ho.2 hq
    obtain ⟨hq, hn⟩ := TimedOp.wire_mem hw
    rcases hn with hn | ⟨hn, hm⟩
    · rw [hn]
      exact region_eq (hA _ hq) fun _ => by
        have h1 : (n : ℕ) < 8 * T + 8 := n.isLt
        change (n : ℕ) ≤ 8 * T + 7
        omega
    · rw [hn]
      obtain ⟨h1, h2⟩ := on_of_mem h hm hq
      exact region_succ_eq (hA _ hq) h1 h2

/-! ### Rates -/

/-- The link of a data qubit does not change in the last step of a round. -/
theorem link_data {n : ℕ} {q : Qubit m T} (hd : IsData q) (h7 : n % 8 = 7)
    (hT : n + 1 ≤ 8 * T + 7) : link a n (q.role a) = link a (n + 1) (q.role a) := by
  have hl := lag_mem a
  have hd' := (isData_role a q).2 hd
  generalize q.role a = q' at hd'
  cases q' with
  | h X Y =>
    simp only [link, ite_eq_left hT, ite_eq_left (show n ≤ 8 * T + 7 by omega)]
    rw [show (n + lag a) / 8 = (n + 1 + lag a) / 8 by omega,
      show (n + (7 - lag a)) / 8 = (n + 1 + (7 - lag a)) / 8 by omega]
  | v i Y =>
    simp only [link, ite_eq_left hT, ite_eq_left (show n ≤ 8 * T + 7 by omega)]
    rw [show (n + (5 - lag a)) / 8 = (n + 1 + (5 - lag a)) / 8 by omega,
      show (n + (2 + lag a)) / 8 = (n + 1 + (2 + lag a)) / 8 by omega]
  | _ => exact hd'.elim

/-- **One operation of the new circuit** has at most `5/2` times the rate of the operation in the
memory experiment. -/
theorem opRate_convert_le {n : ℕ} (e : Sym2 (ℤ × ℤ × ℤ)) {op : TimedOp (Qubit m T)}
    (hop : HasOp .Z n op) : (L.convert n op).elim 0 (opRate a n e) ≤
      5 / 2 * opRate a n e (rebase a op) := by
  have h0 := opRate_nonneg (a := a) n e (rebase a op)
  have hnone : (none : Option (TimedOp (Qubit m T))).elim 0 (opRate a n e) ≤
      5 / 2 * opRate a n e (rebase a op) := by
    rw [Option.elim_none]
    positivity
  have hsame : ∀ {op'}, op' = rebase a op → opRate a n e op' ≤
      5 / 2 * opRate a n e (rebase a op) := by
    rintro _ rfl
    linarith
  cases op with
  | prep b' q =>
    simp only [convert]
    split_ifs with h1 hd
    · exact hnone
    · have hr : rebase a (.prep b' q) = .prep a q := by cases q <;> first | rfl | exact hd.elim
      rw [Option.elim_some, hr, opRate_prep, frame_of_isData hd, ite_eq_left rfl, opRate_idle]
      split_ifs <;> norm_num
    · refine hsame ?_
      cases q <;> first | rfl | exact (hd trivial).elim
  | idle q =>
    have hidle : opRate a n e (rebase a (.idle q)) =
        if link a (n + 1) (q.role a) = some e then 2 / 3 else 0 := opRate_idle n e q
    simp only [convert]
    split_ifs with h1 h2 h3
    · exact hnone
    · rw [Option.elim_some, hidle, opRate_prep]
      split_ifs <;> norm_num
    · rw [Option.elim_some, hidle, opRate_meas, link_data h3.1 h3.2.2.1 (by have := h3.2.1; omega)]
      split_ifs <;> norm_num
    · exact hsame rfl
  | had q =>
    simp only [convert]
    split_ifs
    · exact hnone
    · exact hsame rfl
  | cnot c t =>
    have hct : c ≠ t := HasCNOT.ne (n := n) hop
    have hx : ∀ q : Qubit m T, q = c ∨ q = t →
        opRate a n e (.idle q) ≤ 5 / 2 * opRate a n e (rebase a (.cnot c t)) := by
      intro q hq
      have h2 : _ ≤ opRate a n e (rebase a (.cnot c t)) := le_opRate_cnot (a := a) (e := e) hct hq
      rw [opRate_idle]
      split_ifs at h2 ⊢ <;> linarith
    simp only [convert]
    split_ifs
    · exact hnone
    · exact hx t (Or.inr rfl)
    · exact hx c (Or.inl rfl)
    · exact hsame rfl
  | meas b' q =>
    simp only [convert]
    split_ifs with h1 hd
    · exact hnone
    · exact hnone
    · refine hsame ?_
      cases q <;> first | rfl | exact (hd trivial).elim

theorem sum_ops {n : ℕ} (g : TimedOp (Qubit m T) → ℝ) : ∑ op ∈ L.circuit.ops n, g op =
    ∑ op ∈ (FowlerCircuit.circuit .Z m T).ops n, (L.convert n op).elim 0 g := by
  classical
  refine (sum_biUnion fun op hop op' hop' hne => ?_).trans (sum_congr rfl fun op _ => ?_)
  · refine disjoint_left.2 fun x hx hx' => hne ?_
    rw [Option.mem_toFinset, Option.mem_def] at hx hx'
    obtain ⟨q, hq⟩ : x.support.Nonempty := by cases x <;> simp [TimedOp.support]
    exact (FowlerCircuit.mem_ops.1 hop).eq_of_mem_support (FowlerCircuit.mem_ops.1 hop')
      (support_convert hx hq) (support_convert hx' hq)
  · cases L.convert n op <;> simp

theorem lineRate_scale (c p : ℝ) (e : Sym2 (ℤ × ℤ × ℤ)) :
    lineRate a m (c * p) (c * p) e = c * lineRate a m p p e := by
  induction e with
  | _ u v =>
    rw [lineRate_mk, lineRate_mk]
    unfold dirRate
    split_ifs <;> ring

/-- **The rates of the links** for every layout: at most `5/2` times those of the memory
experiment. -/
theorem linkRate_le {p : ℝ} (hp : 0 ≤ p) (e : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate (L.lab a) (L.circuit.faultRate (strength p p)) e ≤ 5 / 2 * rate a m T p p e := by
  have hs : strength p p = fun _ => p := funext fun n => by unfold strength; split_ifs <;> rfl
  have h1 := linkRate_eq_sum_opRate (a := a) L.circuit p e
  have h2 := linkRate_eq_sum_opRate (a := a) (FowlerCircuit.circuit a m T) p e
  have h3 : rate a m T p p e = ∑ n : Fin (8 * T + 8), ∑ op ∈ (FowlerCircuit.circuit .Z m T).ops n,
      p * opRate a n e (rebase a op) := by
    unfold rate
    rw [hs]
    refine Eq.trans h2 (sum_congr rfl fun n _ => ?_)
    refine (sum_bij' (fun op _ => rebase a op) (fun op _ => rebase .Z op) ?_ ?_ ?_ ?_ ?_).symm
    · exact fun op h => FowlerCircuit.mem_ops.2 ((FowlerCircuit.mem_ops.1 h).rebase a)
    · exact fun op h => FowlerCircuit.mem_ops.2 ((FowlerCircuit.mem_ops.1 h).rebase .Z)
    · exact fun op h => FowlerCircuit.rebase_rebase (FowlerCircuit.mem_ops.1 h)
    · exact fun op h => FowlerCircuit.rebase_rebase (FowlerCircuit.mem_ops.1 h)
    · exact fun _ _ => rfl
  rw [h3, hs, mul_sum]
  refine (le_of_eq h1).trans (sum_le_sum fun n _ => ?_)
  rw [sum_ops, mul_sum]
  refine sum_le_sum fun op hop => ?_
  have h5 := mul_le_mul_of_nonneg_left (opRate_convert_le (a := a) (L := L)
    e (FowlerCircuit.mem_ops.1 hop)) hp
  have h6 : ((L.convert n op).elim 0 fun op => p * opRate a n e op) =
      p * (L.convert n op).elim 0 (opRate a n e) := by
    cases L.convert n op <;> simp
  rw [h6]
  refine h5.trans_eq ?_
  ring

/-! ### Detectors and boundary vertices -/

/-- **The detectors of a layout**: the vertices whose indicator function has a region. -/
abbrev LayoutDet (L : Layout m T) (a : CheckBasis) : Type :=
  {d : Det m T // L.IsLayoutFun a (vertexFun {detPos d})}

noncomputable instance : Fintype (LayoutDet L a) := by
  classical
  exact Subtype.fintype _

/-- The boundary vertices: all vertices that are not detectors. -/
def boundary (L : Layout m T) (a : CheckBasis) : Set (ℤ × ℤ × ℤ) :=
  {v | ∀ d : L.LayoutDet a, detPos d.val ≠ v}

theorem mem_box_of_lab {μ : L.circuit.Mech} {e : Sym2 (ℤ × ℤ × ℤ)}
    (h : L.lab a μ = some e) {x : ℤ × ℤ × ℤ} (hx : x ∈ e) :
    (0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ m := by
  obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 h
  exact mem_box_of_link he hx

theorem sub_mem_directions_of_lab {μ : L.circuit.Mech} {u v : ℤ × ℤ × ℤ}
    (h : L.lab a μ = some s(u, v)) : v - u ∈ directions a := by
  obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact seam_sub_mem_directions_of_link h

open Classical in
/-- **The decoding problem of a layout.** A fault flips the detectors and the observables at the
ends of its link. The observable `j` is read on the vertices in `A j`. -/
noncomputable def problem [Fintype R] (L : Layout m T) (a : CheckBasis)
    (A : R → Set (ℤ × ℤ × ℤ)) : DistProblem (L.LayoutDet a) R L.circuit.Mech where
  H := of fun d μ => (L.lab a μ).elim 0 (Sym2.incidence {detPos d.val})
  L := of fun j μ => (L.lab a μ).elim 0 (Sym2.incidence (A j))

/-- **The matching graph of a layout** for an observable on boundary vertices. -/
noncomputable def graph (L : Layout m T) (a : CheckBasis) (hA : A ⊆ L.boundary a) :
    MatchingGraph (L.problem a fun _ : Fin 1 => A) (ℤ × ℤ × ℤ) where
  pos d := detPos d.val
  A := A
  B := L.boundary a \ A
  lab := L.lab a
  H_eq d μ := by
    classical
    change (L.lab a μ).elim 0 _ = _
    congr!
  L_eq o μ := by
    classical
    change (L.lab a μ).elim 0 _ = _
    congr!
  interior μ e he x hx hA hB := by
    have hno : x ∉ L.boundary a := fun h => hB ⟨h, hA⟩
    by_contra h
    exact hno fun d hd => h ⟨d, hd⟩
  pos_notMem d := by
    have h5 : detPos d.val ∉ L.boundary a := fun h => h d rfl
    rintro (h | h)
    · exact h5 (hA h)
    · exact h5 h.1

/-- A matching decoder, with the costs of the memory experiment for the noise strength `5/2 p`. -/
def IsLayoutDecoder [Fintype R] {A : R → Set (ℤ × ℤ × ℤ)} (p : ℝ)
    (dec : Decoder (L.problem a A)) : Prop :=
  dec.IsMinCost fun μ => (L.lab a μ).elim 0 fun e =>
    -Real.log (lineRate a m (5 / 2 * p) (5 / 2 * p) e)

theorem exists_isLayoutDecoder [Fintype R] {A : R → Set (ℤ × ℤ × ℤ)} (p : ℝ) :
    ∃ dec : Decoder (L.problem a A), IsLayoutDecoder p dec :=
  ⟨_, (L.problem a A).isMinCost_minCostDecoder _⟩

/-! ### Observables and boundary vertices -/

open Classical in
/-- A set of vertices is the union of its boundary vertices and of detectors. -/
theorem vertexFun_eq (A : Set (ℤ × ℤ × ℤ)) (v : ℤ × ℤ × ℤ) :
    vertexFun A v = vertexFun (A ∩ L.boundary a) v +
      ∑ d : L.LayoutDet a with detPos d.val ∈ A, vertexFun {detPos d.val} v := by
  by_cases hB : v ∈ L.boundary a
  · rw [sum_eq_zero, add_zero]
    · unfold vertexFun
      simp only [Set.mem_inter_iff, hB, and_true]
    · exact fun d _ => ite_eq_right fun h => hB d (Set.mem_singleton_iff.1 h).symm
  · have h0 : vertexFun (A ∩ L.boundary a) v = 0 := ite_eq_right fun h => hB h.2
    rw [h0, zero_add]
    obtain ⟨d, hd⟩ : ∃ d : L.LayoutDet a, detPos d.val = v := by
      by_contra h
      exact hB fun d hd => h ⟨d, hd⟩
    have h1 : ∀ d' : L.LayoutDet a, vertexFun {detPos d'.val} v = if d' = d then 1 else 0 := by
      intro d'
      have h2 : v ∈ ({detPos d'.val} : Set (ℤ × ℤ × ℤ)) ↔ d' = d := by
        rw [Set.mem_singleton_iff, ← hd]
        exact ⟨fun h => Subtype.ext (by
          rcases d with ⟨⟨t₁, i₁, Y₁⟩, _⟩; rcases d' with ⟨⟨t₂, i₂, Y₂⟩, _⟩
          simp only [detPos, Prod.mk.injEq] at h
          simp only [Prod.mk.injEq, Fin.ext_iff]
          omega), fun h => by rw [h]⟩
      by_cases h3 : d' = d
      · rw [ite_eq_left h3]
        exact ite_eq_left (h2.2 h3)
      · rw [ite_eq_right h3]
        exact ite_eq_right (mt h2.1 h3)
    simp only [h1]
    rw [sum_ite_eq']
    unfold vertexFun
    simp only [mem_filter, mem_univ, true_and, hd]

open Classical in
/-- **Only the boundary vertices of an observable matter** for errors without syndrome. -/
theorem mulVec_eq_of_syndrome [Fintype R] {A : R → Set (ℤ × ℤ × ℤ)}
    {x : L.circuit.Mech → F2} (hx : (L.problem a A).H *ᵥ x = 0) (j : R) :
    ((L.problem a A).L *ᵥ x) j =
      ((L.problem a fun _ : Fin 1 => A j ∩ L.boundary a).L *ᵥ x) 0 := by
  have h1 : ∀ μ, (L.problem a A).L j μ =
      (L.problem a fun _ : Fin 1 => A j ∩ L.boundary a).L 0 μ +
        ∑ d : L.LayoutDet a with detPos d.val ∈ A j, (L.problem a A).H d μ := by
    intro μ
    change (L.lab a μ).elim 0 _ = (L.lab a μ).elim 0 _ +
      ∑ d : L.LayoutDet a with detPos d.val ∈ A j, (L.lab a μ).elim 0 _
    cases he : L.lab a μ with
    | none => simp
    | some e =>
      simp only [Option.elim_some]
      induction e with
      | _ u v =>
        have h4 := vertexFun_eq (L := L) (a := a) (A j) u
        have h5 := vertexFun_eq (L := L) (a := a) (A j) v
        have h6 : ∀ B : Set (ℤ × ℤ × ℤ), Sym2.incidence B s(u, v) =
          vertexFun B u + vertexFun B v := fun B => rfl
        simp only [h6]
        rw [h4, h5, sum_add_distrib]
        abel
  have h2 : ∀ d, ∑ μ, (L.problem a A).H d μ * x μ = 0 := fun d => congrFun hx d
  change ∑ μ, (L.problem a A).L j μ * x μ = ∑ μ, _ * x μ
  simp only [h1, add_mul, sum_mul]
  rw [sum_add_distrib, sum_comm (s := univ), sum_eq_zero fun d _ => h2 d, add_zero]

/-! ### The failure probability -/

theorem rate_le (hm : 1 ≤ m) (hA : A ⊆ L.boundary a) {p : ℝ} (hp : 0 ≤ p)
    (e : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate (L.graph a hA).lab (L.circuit.faultRate (strength p p)) e ≤
      (L.graph a hA).boundaryFactor 2 e * lineRate a m (5 / 2 * p) (5 / 2 * p) e := by
  have h0 := lineRate_nonneg (b := a) (m := m) hp hp e
  have h1 : (matchingGraph a m T).boundaryFactor 2 e ≤ (L.graph a hA).boundaryFactor 2 e := by
    unfold MatchingGraph.boundaryFactor
    split_ifs with h4 h5 h5
    · exact le_rfl
    · obtain ⟨y, hy, hy1⟩ := h4
      refine absurd ⟨y, hy, ?_⟩ h5
      have h6 : y ∈ L.boundary a := fun d hd => (matchingGraph a m T).pos_notMem d.val (by
        change detPos d.val ∈ _
        rw [hd]
        exact hy1)
      by_cases hA : y ∈ A
      · exact Or.inl hA
      · exact Or.inr ⟨h6, hA⟩
    · exact one_le_two
    · exact le_rfl
  rw [lineRate_scale]
  have h2 := FowlerCircuit.rate_le (b := a) (T := T) hp hp hm e
  have h3 := mul_le_mul_of_nonneg_right h1 h0
  refine (linkRate_le hp e).trans ?_
  linarith

/-- **The failure probability of an observable** for every layout, in both bases, and for every
local stochastic distribution `w` of the faults with the rates of the circuit. The set `S` contains
the boundary vertices of the observable, and `D v` is at most the distance of `v` to the other
boundary vertices. The threshold of the proof is `1/2450`. -/
theorem fail_sum_le [Fintype R] (hm : 1 ≤ m)
    {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 2450) {w : Finset L.circuit.Mech → ℝ}
    (hw : IsLocalStochastic w (L.circuit.faultRate (strength p p)))
    {A : R → Set (ℤ × ℤ × ℤ)} {dec : Decoder (L.problem a A)}
    (hdec : IsLayoutDecoder p dec) (j : R) {S : Finset (ℤ × ℤ × ℤ)}
    (hS : ∀ x ∈ A j ∩ L.boundary a, 0 ≤ x.1 ∧ x.1 ≤ T + 1 → 0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1 →
      0 ≤ x.2.2 ∧ x.2.2 ≤ m → x ∈ S)
    {D : ℤ × ℤ × ℤ → ℕ} (hD1 : ∀ v ∈ S, 1 ≤ D v)
    (hD : ∀ x ∈ S, ∀ l : List (ℤ × ℤ × ℤ), (∀ y ∈ l, y ∈ directions a) →
      x + l.sum ∈ L.boundary a → x + l.sum ∉ A j → D x ≤ l.length) :
    (eventProb w fun Φ => ((L.problem a A).L *ᵥ (F2.indicator Φ +
      dec.decode ((L.problem a A).H *ᵥ F2.indicator Φ))) j ≠ 0) ≤
      ∑ v ∈ S, 5 * √(p * 2450) ^ D v / (1 - √(p * 2450)) := by
  classical
  set ρ := √(p * 2450) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have hρ2 : ρ ^ 2 = 2450 * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have s₁ := step_term_le (ε := (52 * (5 / 2 * p) + 20 * (5 / 2 * p)) / 15) hρ0
      (by norm_num : (0 : ℝ) ≤ 0.13998)
    (by rw [hρ2]; linarith)
  have s₂ := step_term_le (ε := (28 * (5 / 2 * p) + 20 * (5 / 2 * p)) / 15) hρ0
      (by norm_num : (0 : ℝ) ≤ 0.11429)
    (by rw [hρ2]; linarith)
  have s₃ := step_term_le (ε := 16 * (5 / 2 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.06599)
    (by rw [hρ2]; linarith)
  have s₄ := step_term_le (ε := 8 * (5 / 2 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.04666)
    (by rw [hρ2]; linarith)
  have s₅ := step_term_le (ε := 22 * (5 / 2 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.0774)
    (by rw [hρ2]; linarith)
  have hK : ∀ e, ρ + 2 * √(lineRate a m (5 / 2 * p) (5 / 2 * p) e) ≤ 5 / 4 * ρ := by
    intro e
    have h1 : √(lineRate a m (5 / 2 * p) (5 / 2 * p) e) ≤
        √((52 * (5 / 2 * p) + 20 * (5 / 2 * p)) / 15) :=
      Real.sqrt_le_sqrt ((injLineRate_le (by positivity) e).trans (by linarith))
    linarith [s₁.1]
  have hsum := sum_lineRate_le (b := a) (m := m) (p := 5 / 2 * p) (h := 5 / 2 * p) (ρ := 1)
    (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) (by simp) (by positivity) (by positivity) (by positivity)
    (by positivity) s₁.2 s₂.2 s₃.2 s₄.2 s₅.2 (by norm_num) (by norm_num)
  have hA : A j ∩ L.boundary a ⊆ L.boundary a := Set.inter_subset_right
  let dec' : Decoder (L.problem a fun _ : Fin 1 => A j ∩ L.boundary a) :=
    ⟨dec.decode⟩
  have hdec' : dec'.IsMinCost ((L.graph a hA).linkCost
      (lineRate a m (5 / 2 * p) (5 / 2 * p))) := hdec
  have hpos : ∀ μ e, L.lab a μ = some e → 0 < lineRate a m (5 / 2 * p) (5 / 2 * p) e := by
    intro μ e he
    obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 he
    exact lt_of_lt_of_le (by positivity) (lineRate_ge (by positivity) he)
  have key := (L.graph a hA).prob_and_logicalFail_le (ε := lineRate a m (5 / 2 * p) (5 / 2 * p))
    (steps := directions a) (S := S)
    (D := D) (M := 1)
    (Acc := fun _ => True) (Bad := fun _ => False)
    (κ := 2) (ρ := ρ) (K := 5 / 4 * ρ) neg_mem_directions
    (fun μ u v h => sub_mem_directions_of_lab h) hpos (fun v h1 h2 => h2.2 h1)
    (fun x hx μ e he hxe => by
      obtain ⟨h1, h2, h3⟩ := mem_box_of_lab he hxe
      exact hS x hx h1 h2 h3)
    (fun x hx l hl hend => hD x hx l hl hend.1 fun h => hend.2 ⟨h, hend.1⟩) le_rfl
    (fun Φ _ a _ l _ hlt h => absurd h.pos (by omega)) hdec' hw
    one_le_two (rate_le hm hA hp.le) hρ0 hρ1 hsum (by positivity)
    (fun u x _ => hK _)
  rw [eventProb_eq_zero (R := fun _ => False) fun _ => not_false, zero_add] at key
  refine (eventProb_mono hw.nonneg fun Φ h => ⟨trivial, fun h0 => h ?_⟩).trans
    (key.trans_eq (sum_congr rfl fun v hv => ?_))
  · obtain ⟨n, hn⟩ : ∃ n, D v = n + 1 := ⟨_, (Nat.sub_add_cancel (hD1 v hv)).symm⟩
    rw [hn, max_eq_left (by omega), Nat.add_sub_cancel, pow_succ]
    ring
  · refine (mulVec_eq_of_syndrome ?_ j).trans (congrFun h0 0)
    rw [mulVec_add, hdec.1]
    exact F2.vec_add_self _

/-! ### The memory experiment as a layout -/

/-- The layout in which the whole patch is used in every round. -/
def full (m T : ℕ) : Layout m T where
  on _ _ := True
  run _ := True
  kind _ := .Z

/-- For the whole patch, a function has a region if it is constant on the two sides, as for the
memory experiment. -/
theorem isLayoutFun_full {f : ℤ × ℤ × ℤ → F2} (hl : ∃ c, ∀ t Y, f (t, 0, Y) = c)
    (hr : ∃ c, ∀ t Y, f (t, (m : ℤ) + 1, Y) = c) : (full m T).IsLayoutFun a f := by
  have h : ∀ n (q : Qubit m T), ¬ (full m T).Absent n q := fun n q h =>
    h.elim (fun h => h.2 trivial) fun h => h.2 trivial
  exact ⟨hl, hr, fun _ n _ t _ _ h' => absurd h' (h n t), fun _ n c _ _ h' => absurd h' (h n c),
    fun _ _ _ _ _ h' => absurd trivial h', fun _ _ _ _ _ _ h' => absurd trivial h'⟩

/-- **The boundary of the whole patch** in the volume of the circuit consists of the two sides. -/
theorem side_of_mem_boundary_full {v : ℤ × ℤ × ℤ} (hv : v ∈ (full m T).boundary a)
    (ht : 0 ≤ v.1 ∧ v.1 ≤ T + 1) (hX : 0 ≤ v.2.1 ∧ v.2.1 ≤ m + 1) (hY : 0 ≤ v.2.2 ∧ v.2.2 ≤ m) :
    v.2.1 = 0 ∨ v.2.1 = m + 1 := by
  by_contra h
  push Not at h
  obtain ⟨d, hd⟩ := exists_detPos ht hX hY h.1 h.2
  have hs := vertexFun_det_side d
  exact hv ⟨d, isLayoutFun_full ⟨_, hs.1⟩ ⟨_, hs.2⟩⟩ hd

end Layout

end FowlerCircuit
