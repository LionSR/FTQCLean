/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Output.Tower
import FTQCLean.FT.ConstantOverhead.Protocol.Space

/-!
# The noise and the size of several factories

A protocol uses many factories, and one noise acts on all of them and on the rest of the protocol.

## Main statements

* `STower.isNearLS_parts`: one noise on several parts of a protocol, stated for families of sets of
  faults.
* `STower.OutCircuit.isNearLS_factories`: under one local stochastic law of rate `p` on all
  locations, the places of the protocol with an error are local stochastic of rate
  `(c + 2 nears w) p`, up to the sum of the failure weights of the factories. The factories need
  not be independent.
* `STower.OutCircuit.errPlaces`, `STower.OutCircuit.isNearLS_errPlaces`: the largest set of such
  places, and its law.
* `STower.exists_levels`: for circuits of at most `K n ^ b` locations there is a number of levels
  with failure weight at most `ε₀` and at most `C n ^ b (log (n / ε₀)) ^ a` qubits.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 5 and 6. The power `b = 2` or `3` instead of `1` comes from
circuits whose gates act one after another.
-/

open Finset ConstantOverheadTeleport DecodingNoise

namespace STower

section Families

variable {τ X R : Type} {L J : τ → Type} [Fintype τ] [DecidableEq τ] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R] [∀ t, Fintype (L t)] [∀ t, DecidableEq (L t)]

/-- The faults of `Φ` in the part `t` of a protocol. -/
noncomputable def inPart (Φ : Finset (X ⊕ Σ t, L t)) (t : τ) : Finset (L t) :=
  univ.filter fun s => Sum.inr ⟨t, s⟩ ∈ Φ

omit [Fintype τ] [Fintype X] in
theorem image_subset_iff_inPart {Φ : Finset (X ⊕ Σ t, L t)} {t : τ} {M : Finset (L t)} :
    (M.image fun s => (Sum.inr ⟨t, s⟩ : X ⊕ Σ t, L t)) ⊆ Φ ↔ M ⊆ inPart Φ t := by
  rw [image_subset_iff]
  exact ⟨fun h s hs => mem_filter.2 ⟨mem_univ _, h s hs⟩, fun h s hs => (mem_filter.1 (h hs)).2⟩

open Classical in
/-- **One noise on several parts of a protocol**, for example factories, **and on the rest `X`**.
The noise `μ` is one local stochastic law of rate `p`. The errors of the protocol sit at places `R`.
A place `r` has an error only if one of the at most `c` locations `x` with `d x = r` is faulty, or
if one of the at most `a` outputs `j` with `f j = r` is in a part whose faults contain a set of
`wit j`, unless some part fails (`com`). The sets of `wit t j` are in the region `reg t j`, and the
regions of different outputs are disjoint. Then the places with an error are local stochastic of
rate `c p + a ρ`, up to the sum of the masses `ε t` of the failures. The parts need not be
independent. -/
theorem isNearLS_parts [∀ t, Fintype (J t)]
    (com : ∀ t, Finset (Finset (L t))) (wit : ∀ t, J t → Finset (Finset (L t)))
    (reg : ∀ t, J t → Set (L t)) (hdis : ∀ t j j', j ≠ j' → Disjoint (reg t j) (reg t j'))
    (hsub : ∀ t j, ∀ M ∈ wit t j, ∀ s ∈ M, s ∈ reg t j)
    {μ : Finset (X ⊕ Σ t, L t) → ℝ} {p ρ : ℝ} {ε : τ → ℝ} (hw : IsLocalStochastic μ fun _ => p)
    (hp0 : 0 ≤ p) (hρ : 0 ≤ ρ) (hcom : ∀ t, familyWeight (fun _ => p) (com t) ≤ ε t)
    (hwit : ∀ t j, familyWeight (fun _ => p) (wit t j) ≤ ρ)
    (d : X → R) {c : ℕ} (hd : ∀ r, #{x | d x = r} ≤ c) {f : (Σ t, J t) → R}
    {a : ℕ} (hf : ∀ r, #{j | f j = r} ≤ a) (out : Finset (X ⊕ Σ t, L t) → Finset R)
    (hout : ∀ Φ, (∀ t, ∀ M ∈ com t, ¬ M ⊆ inPart Φ t) → ∀ r ∈ out Φ,
      (∃ x, d x = r ∧ Sum.inl x ∈ Φ) ∨
        ∃ j, f j = r ∧ ∃ M ∈ wit j.1 j.2, M ⊆ inPart Φ j.1) :
    IsNearLS (fiberWeight out μ) (fun _ => c * p + a * ρ) (∑ t, ε t) := by
  let emb : ∀ t, L t → X ⊕ Σ t, L t := fun t s => Sum.inr ⟨t, s⟩
  have hemb : ∀ t, Function.Injective (emb t) := fun t =>
    Sum.inr_injective.comp (sigma_mk_injective (i := t))
  let com' : Finset (Finset (X ⊕ Σ t, L t)) :=
    univ.biUnion fun t => (com t).image fun M => M.image (emb t)
  let W : R → Finset (Finset (X ⊕ Σ t, L t)) := fun r =>
    (univ.filter fun x => d x = r).image (fun x => {Sum.inl x}) ∪
      (univ.filter fun j => f j = r).biUnion fun j =>
        (wit j.1 j.2).image fun M => M.image (emb j.1)
  let Reg : R → Finset (X ⊕ Σ t, L t) := fun r => univ.filter fun s =>
    Sum.elim (fun x => d x = r)
      (fun s => ∃ j : J s.1, f ⟨s.1, j⟩ = r ∧ s.2 ∈ reg s.1 j) s
  have hE : ∑ Φ with ∃ M ∈ com', M ⊆ Φ, μ Φ ≤
      ∑ t, ε t := by
    refine (hw.sum_exists_le com').trans ((familyWeight_biUnion_le (fun _ => hp0) _ _).trans
      (sum_le_sum fun t _ => ?_))
    rw [familyWeight_image (hemb t)]
    exact hcom t
  refine (isNearLS_of_region hw out W Reg (fun r r' hr => ?_) (fun r M hM s hs => ?_)
    (fun Φ => ∃ M ∈ com', M ⊆ Φ) hE fun Φ hΦ r hr => ?_).mono (fun r => ?_) le_rfl
  · refine disjoint_left.2 fun s hs hs' => ?_
    have h1 := (mem_filter.1 hs).2
    have h2 := (mem_filter.1 hs').2
    rcases s with x | ⟨t, s⟩
    · exact hr ((show d x = r from h1).symm.trans h2)
    · obtain ⟨j, rfl, h1⟩ := h1
      obtain ⟨j', rfl, h2⟩ := h2
      refine Set.disjoint_left.1 (hdis t j j' fun h => hr ?_) h1 h2
      rw [h]
  · refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases mem_union.1 hM with hM | hM
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hM
      rw [mem_singleton.1 hs]
      exact (mem_filter.1 hx).2
    · obtain ⟨⟨t, j⟩, hj, hM⟩ := mem_biUnion.1 hM
      obtain ⟨N, hN, rfl⟩ := mem_image.1 hM
      obtain ⟨s', hs', rfl⟩ := mem_image.1 hs
      exact ⟨j, (mem_filter.1 hj).2, hsub t j N hN s' hs'⟩
  · rcases hout Φ (fun t M hM hs => hΦ ⟨M.image (emb t), mem_biUnion.2 ⟨t, mem_univ _,
      mem_image_of_mem _ hM⟩, image_subset_iff_inPart.2 hs⟩) r hr with
      ⟨x, hx, hs⟩ | ⟨j, hj, M, hM, hs⟩
    · exact ⟨{Sum.inl x}, mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hx⟩)),
        singleton_subset_iff.2 hs⟩
    · exact ⟨M.image (emb j.1), mem_union_right _ (mem_biUnion.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩,
        mem_image_of_mem _ hM⟩), image_subset_iff_inPart.2 hs⟩
  · refine (familyWeight_union_le (fun _ => hp0) _ _).trans ((add_le_add ?_ ?_).trans le_rfl)
    · refine (sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => hp0).trans ?_
      simp only [prod_singleton, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hd r)) hp0
    · refine (familyWeight_biUnion_le (fun _ => hp0) _ _).trans ?_
      refine (sum_le_card_nsmul _ _ ρ fun j _ => ?_).trans ?_
      · rw [familyWeight_image (hemb j.1)]
        exact hwit j.1 j.2
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hf r)) hρ

end Families

namespace OutCircuit

variable {Out τ X R : Type} {J : τ → Type} [Fintype τ] [DecidableEq τ] [Fintype X] [DecidableEq X]
  [Fintype R] [DecidableEq R] [∀ t, Fintype (J t)] [∀ t, DecidableEq (J t)]

/-- **The locations of the factories `T t` with `k` levels and of the rest `X` of a protocol.** -/
abbrev FacLoc (T : ∀ t, OutCircuit Out (J t)) (w k : ℕ) (X : Type) : Type :=
  X ⊕ Σ t, ((T t).tower w k).C.L

/-- The faults of `Φ` in the factory `t`. -/
noncomputable abbrev inFac {T : ∀ t, OutCircuit Out (J t)} {w k : ℕ} (Φ : Finset (FacLoc T w k X))
    (t : τ) : Finset ((T t).tower w k).C.L := inPart Φ t

open Classical in
/-- **One noise on several factories and on the rest of a protocol** (Gottesman `1310.2984v3`,
Sections 5 and 6). The noise `μ` is one local stochastic law of rate `p` on all locations: those of
the factories `T t`, with `k` levels each, and the other locations `X`. The errors of the protocol
sit at places `R`. A place `r` has an error only if one of the at most `c` locations `x` with
`d x = r` is faulty, or if it holds the output `j` of a factory (`f j = r`) and the faults of that
factory contain a set of `wit j`, unless some factory fails (`common`). Then the places with an
error are local stochastic of rate `(c + 2 nears w) p`, up to the sum of the failure weights of the
factories. No independence of the factories is assumed. -/
theorem isNearLS_factories (T : ∀ t, OutCircuit Out (J t)) (w k : ℕ)
    {μ : Finset (FacLoc T w k X) → ℝ}
    {p : ℝ} (hw : IsLocalStochastic μ fun _ => p) (hp0 : 0 ≤ p) (hp : 2 * (pairs w * p) ≤ 1)
    (d : X → R) {c : ℕ} (hd : ∀ r, #{x | d x = r} ≤ c) {f : (Σ t, J t) → R}
    (hf : Function.Injective f) (out : Finset (FacLoc T w k X) → Finset R)
    (hout : ∀ Φ, (∀ t, ∀ M ∈ (T t).common w k, ¬ M ⊆ inFac Φ t) → ∀ r ∈ out Φ,
      (∃ x, d x = r ∧ Sum.inl x ∈ Φ) ∨
        ∃ j, f j = r ∧ ∃ M ∈ (T j.1).wit w j.2 k, M ⊆ inFac Φ j.1) :
    IsNearLS (fiberWeight out μ) (fun _ => (c + 2 * nears w) * p)
      (∑ t, Fintype.card (T t).C.L * ((pairs w * p) ^ 2 ^ k / pairs w)) := by
  exact (isNearLS_parts (fun t => (T t).common w k) (fun t j => (T t).wit w j k)
    (fun t j => ((T t).tower w k).regs.reg j) (fun t => ((T t).tower w k).regs.disjoint)
    (fun t j => (T t).wit_subset w j k) (ρ := 2 * nears w * p) hw hp0 (by positivity)
    (fun t => (T t).mass_common_le w k hp0) (fun t j => (T t).mass_wit_le w j k hp0 hp) d hd
    (a := 1) (fun r => card_le_one.2 fun j hj j' hj' =>
      hf ((mem_filter.1 hj).2.trans (mem_filter.1 hj').2.symm)) out
    hout).mono (fun _ => by rw [Nat.cast_one, one_mul, add_mul]) le_rfl

open Classical in
/-- **The places that can have an error**, for the faults `Φ`: those charged with a faulty location
outside the factories, and the outputs of a factory whose faults contain a witness. If a factory
fails, that is, its faults contain a set of `common`, nothing is known about its outputs, and every
place can have an error. -/
noncomputable def errPlaces (T : ∀ t, OutCircuit Out (J t)) (w k : ℕ) (d : X → R)
    (f : (Σ t, J t) → R) (Φ : Finset (FacLoc T w k X)) : Finset R :=
  univ.filter fun r => (∃ t, ∃ M ∈ (T t).common w k, M ⊆ inFac Φ t) ∨
    (∃ x, d x = r ∧ Sum.inl x ∈ Φ) ∨ ∃ j, f j = r ∧ ∃ M ∈ (T j.1).wit w j.2 k, M ⊆ inFac Φ j.1

/-- The noise of `errPlaces`: see `isNearLS_factories`. -/
theorem isNearLS_errPlaces (T : ∀ t, OutCircuit Out (J t)) (w k : ℕ)
    {μ : Finset (FacLoc T w k X) → ℝ} {p : ℝ} (hw : IsLocalStochastic μ fun _ => p) (hp0 : 0 ≤ p)
    (hp : 2 * (pairs w * p) ≤ 1) (d : X → R) {c : ℕ} (hd : ∀ r, #{x | d x = r} ≤ c)
    {f : (Σ t, J t) → R} (hf : Function.Injective f) :
    IsNearLS (fiberWeight (errPlaces T w k d f) μ) (fun _ => (c + 2 * nears w) * p)
      (∑ t, Fintype.card (T t).C.L * ((pairs w * p) ^ 2 ^ k / pairs w)) :=
  isNearLS_factories T w k hw hp0 hp d hd hf _ fun _ hΦ _ hr =>
    (mem_filter.1 hr).2.resolve_left fun ⟨t, M, hM, hs⟩ => hΦ t M hM hs

end OutCircuit

/-! ### The size of a factory -/

open OutCircuit (pairs pairs_pos)

/-- The qubits on which a location of a circuit acts. -/
def Circuit.used {Out : Type} (C : Circuit Out) : Finset C.Q :=
  univ.filter fun q => ∃ y ∈ C.prog, q ∈ y.2.supp

/-- A circuit uses at most two qubits for each location. -/
theorem Circuit.card_used_le {Out : Type} (C : Circuit Out) :
    #C.used ≤ 2 * Fintype.card C.L := by
  classical
  have h1 : C.used ⊆ C.prog.toFinset.biUnion fun y => y.2.supp.toFinset := fun q hq => by
    obtain ⟨y, hy, h⟩ := (mem_filter.1 hq).2
    exact mem_biUnion.2 ⟨y, List.mem_toFinset.2 hy, List.mem_toFinset.2 h⟩
  have h2 : ∀ op : CSSTower.Op C.Q, #op.supp.toFinset ≤ 2 := fun op =>
    (List.toFinset_card_le _).trans (by cases op <;> simp [CSSTower.Op.supp])
  have h3 : C.prog.length ≤ Fintype.card C.L := by
    rw [← List.length_map (f := Prod.fst)]
    exact C.nodup.length_le_card
  calc #C.used ≤ #C.prog.toFinset * 2 :=
        (card_le_card h1).trans (card_biUnion_le_card_mul _ _ 2 fun y _ => h2 y.2)
    _ ≤ Fintype.card C.L * 2 := Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans h3)
    _ = 2 * Fintype.card C.L := mul_comm _ _

/-- The power of the logarithm in the size of a factory. -/
noncomputable def facExp (w : ℕ) : ℝ := Real.log (462 * (2 * w + 1) : ℕ) / Real.log 2

/-- The constant in the size of a factory whose circuit has at most `K n ^ b` locations. -/
noncomputable def facConst (w b K : ℕ) : ℝ :=
  2 * K * (2 * (Real.log (2 * K) / Real.log 2 + b) / Real.log 2) ^ facExp w

theorem facExp_nonneg (w : ℕ) : 0 ≤ facExp w :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_nonneg (by norm_num))

theorem facConst_nonneg (w b : ℕ) {K : ℕ} (hK : 1 ≤ K) : 0 ≤ facConst w b K := by
  have h1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h2 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
  have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold facConst
  positivity

/-- **The number of levels of a factory** (Gottesman `1310.2984v3`, Section 6). For circuits of at
most `K n ^ b` locations and the target `ε₀ ≤ 1/2` there is a number `k` of levels such that the
failure weight is at most `ε₀` at every rate `p ≤ 1 / (2 pairs w)`, and the factory has at most
`facConst w b K · n ^ b (log (n / ε₀)) ^ facExp w` qubits. -/
theorem exists_levels (w : ℕ) {b K n : ℕ} (hb : 1 ≤ b) (hK : 1 ≤ K) (hn : 1 ≤ n) {ε₀ : ℝ}
    (h0 : 0 < ε₀) (h1 : ε₀ ≤ 1 / 2) : ∃ k : ℕ,
      (∀ p : ℝ, 0 ≤ p → 2 * (pairs w * p) ≤ 1 →
        ((K * n ^ b : ℕ) : ℝ) * ((pairs w * p) ^ 2 ^ k / pairs w) ≤ ε₀) ∧
      2 * (((462 * (2 * w + 1) : ℕ) : ℝ) ^ k * ((K * n ^ b : ℕ) : ℝ)) ≤
        facQubits (facConst w b K) b (facExp w) n ε₀ := by
  set N : ℕ := K * n ^ b with hN
  set S : ℕ := 462 * (2 * w + 1) with hS
  have hN1 : 1 ≤ N := Nat.mul_pos hK (pow_pos hn b)
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC1 : (1 : ℝ) ≤ pairs w := by exact_mod_cast pairs_pos w
  have hC : (0 : ℝ) < pairs w := one_pos.trans_le hC1
  generalize (pairs w : ℝ) = C at hC hC1 ⊢
  have e1 : (N : ℝ) / (C * (ε₀ / (2 * C))) = 2 * N / ε₀ := by field_simp
  have e2 : (1 : ℝ) / (C * (1 / (2 * C))) = 2 := by field_simp
  have e3 : C * (1 / (2 * C)) = 1 / 2 := by field_simp
  obtain ⟨k, hk1, hk2⟩ := concat_factory_le (N := N) (S := S) (ε₀ := ε₀ / (2 * C))
    (C := C) (p := 1 / (2 * C)) (w := N) hN1 (by positivity) hC (by omega)
    (by positivity) (by
      rw [inv_eq_one_div]
      exact one_div_lt_one_div_of_lt hC (by linarith)) (by positivity) (by
      rw [e1, e2, le_div_iff₀ h0]
      linarith)
  rw [e1, e2] at hk2
  refine ⟨k, fun p hp0 hp => ?_, ?_⟩
  · rw [ConcatThreshold.levelErr_two_eq hC.ne'] at hk1
    have h2 : (C * p) ^ 2 ^ k ≤ (C * (1 / (2 * C))) ^ 2 ^ k :=
      pow_le_pow_left₀ (by positivity) (by rw [e3]; linarith) _
    calc (N : ℝ) * ((C * p) ^ 2 ^ k / C)
        ≤ N * (C⁻¹ * (C * (1 / (2 * C))) ^ 2 ^ k) := by
          rw [div_eq_inv_mul]
          gcongr
      _ ≤ ε₀ / (2 * C) := hk1
      _ ≤ ε₀ := div_le_self h0.le (by linarith)
  · have hx : Real.log 2 ≤ Real.log (n / ε₀) := by
      refine Real.log_le_log (by norm_num) ((le_div_iff₀ h0).2 ?_)
      linarith
    have hL : Real.log (2 * N / ε₀) ≤
        (Real.log (2 * K) / Real.log 2 + b) * Real.log (n / ε₀) := by
      have h3 : 2 * (N : ℝ) / ε₀ ≤ 2 * K * (n / ε₀) ^ b := by
        rw [hN]
        push_cast
        rw [div_pow, mul_div_assoc', div_le_div_iff₀ h0 (by positivity)]
        have : ε₀ ^ b ≤ ε₀ := pow_le_of_le_one h0.le (by linarith) (by omega)
        calc 2 * (↑K * (n : ℝ) ^ b) * ε₀ ^ b ≤ 2 * (↑K * (n : ℝ) ^ b) * ε₀ := by gcongr
          _ = 2 * ↑K * (n : ℝ) ^ b * ε₀ := by ring
      have h4 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
      have h5 : Real.log (2 * K) ≤ Real.log (2 * K) / Real.log 2 * Real.log (n / ε₀) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ l2]
        gcongr
      calc Real.log (2 * N / ε₀) ≤ Real.log (2 * K * (n / ε₀) ^ b) :=
            Real.log_le_log (by positivity) h3
        _ = Real.log (2 * K) + b * Real.log (n / ε₀) := by
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
        _ ≤ _ := by rw [add_mul]; linarith
    have hl0 : 0 ≤ Real.log (2 * N / ε₀) := Real.log_nonneg ((one_le_div h0).2 (by linarith))
    have hB : 0 ≤ 2 * (Real.log (2 * K) / Real.log 2 + b) / Real.log 2 := by
      have h4 : 0 ≤ Real.log (2 * K) := Real.log_nonneg (by linarith)
      positivity
    have h6 : (2 * Real.log (2 * N / ε₀) / Real.log 2) ^ facExp w ≤
        (2 * (Real.log (2 * K) / Real.log 2 + b) / Real.log 2) ^ facExp w *
          Real.log (n / ε₀) ^ facExp w := by
      rw [← Real.mul_rpow hB (l2.le.trans hx)]
      refine Real.rpow_le_rpow (by positivity) ?_ (facExp_nonneg w)
      rw [div_mul_eq_mul_div, mul_assoc]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) l2.le
    have h7 : (n : ℝ) ^ (b : ℝ) = (n : ℝ) ^ b := Real.rpow_natCast _ _
    have h8 : (N : ℝ) = K * (n : ℝ) ^ b := by rw [hN]; push_cast; ring
    have hk3 : (N : ℝ) * (S : ℝ) ^ k ≤
        N * (2 * Real.log (2 * N / ε₀) / Real.log 2) ^ facExp w := hk2
    calc 2 * ((S : ℝ) ^ k * N) = 2 * (N * (S : ℝ) ^ k) := by ring
      _ ≤ 2 * (N * ((2 * (Real.log (2 * K) / Real.log 2 + b) / Real.log 2) ^ facExp w *
          Real.log (n / ε₀) ^ facExp w)) := by
        exact mul_le_mul_of_nonneg_left
          (hk3.trans (mul_le_mul_of_nonneg_left h6 (Nat.cast_nonneg _))) (by norm_num)
      _ = facQubits (facConst w b K) b (facExp w) n ε₀ := by
        rw [facQubits, facConst, h7, h8]
        ring

end STower
