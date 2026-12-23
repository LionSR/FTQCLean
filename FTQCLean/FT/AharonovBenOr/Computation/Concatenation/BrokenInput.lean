/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.LevelReduction
import FTQCLean.FT.AharonovBenOr.Computation.Code.CorrelatedInput

/-!
# Level reduction when some input blocks are arbitrary

The recursive comparison assumes that every input block of the
simulated network is a code block. Here a set of input wires is marked,
and the blocks of the marked wires may be in any joint state. The
simulated network then runs with arbitrary operators on the marked
wires, and its own marked locations are the same as before.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q X A B C S : Ports}

/-- First any operators on the wires marked by `δ`, then an operator of `U`. -/
def damaged (U : Space Q B A) (δ : A → Bool) : Space Q B A :=
  Submodule.span ℂ {T | ∃ G ∈ U, ∃ N : A → Mat Q Q, Allows Scalar δ N ∧ T = G * bank N}

theorem span_between {I J K L : Type} [Fintype J] [Fintype K]
    {V : Submodule ℂ (Matrix I L ℂ)} {W : Set (Matrix J K ℂ)} {M : Matrix I J ℂ}
    {N : Matrix K L ℂ} (h : ∀ T ∈ W, M * T * N ∈ V) {T : Matrix J K ℂ}
    (ht : T ∈ Submodule.span ℂ W) : M * T * N ∈ V := by
  refine Submodule.span_induction (p := fun T _ => M * T * N ∈ V) h ?_ ?_ ?_ ht
  · rw [Matrix.mul_zero, Matrix.zero_mul]
    exact V.zero_mem
  · intro S T _ _ hs ht
    rw [Matrix.mul_add, Matrix.add_mul]
    exact V.add_mem hs ht
  intro z T _ ht
  rw [Matrix.mul_smul, Matrix.smul_mul]
  exact V.smul_mem z ht

theorem span_after {I J K : Type} [Fintype J] {V : Submodule ℂ (Matrix I K ℂ)}
    {W : Set (Matrix J K ℂ)} {M : Matrix I J ℂ} (h : ∀ T ∈ W, M * T ∈ V) {T : Matrix J K ℂ}
    (ht : T ∈ Submodule.span ℂ W) : M * T ∈ V := by
  refine Submodule.span_induction (p := fun T _ => M * T ∈ V) h ?_ ?_ ?_ ht
  · rw [Matrix.mul_zero]
    exact V.zero_mem
  · intro S T _ _ hs ht
    rw [Matrix.mul_add]
    exact V.add_mem hs ht
  intro z T _ ht
  rw [Matrix.mul_smul]
  exact V.smul_mem z ht

theorem damaged_mem {U : Space Q B A} {δ : A → Bool} {G : Act Q B A} (hg : G ∈ U)
    {N : A → Mat Q Q} (hn : Allows Scalar δ N) : G * bank N ∈ damaged U δ :=
  Submodule.subset_span ⟨G, hg, N, hn, rfl⟩

theorem Fits.remove_broken {b : Boundary Q X} {U : Space Q B A} {V : Space X B A}
    (h : Fits b U V) {δ : A → Bool} {L : B → Mat Q X} {R : A → Mat X Q}
    (hl : ∀ j, b.read (L j)) (hr : Allows b.write δ R) {T : Act X B A} (ht : T ∈ V) :
    bank L * T * bank R ∈ damaged U δ := by
  refine span_between ?_ (h.inside ht)
  rintro _ ⟨D, E, G, hd, he, hg, rfl⟩
  obtain ⟨a, m, ha, hm, hom⟩ := b.splice (Allows.clean hl) he
  obtain ⟨n, c, hn, hc, him⟩ := b.splice hd hr
  obtain ⟨x, hx⟩ := scalar_bank ha
  have e : bank L * (bank E * G * bank D) * bank R =
      (x • (bank m * G * bank n)) * bank c := by
    calc
      _ = (bank L * bank E) * G * (bank D * bank R) := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hom, him, hx]
        simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul]
  rw [e]
  exact damaged_mem (U.smul_mem x (h.before (h.after hg hm) hn)) hc

namespace ComputationCode

variable {G H : Alphabet Q} {J : Type} {m k q ρ : ℕ}
variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

/-- Inputs to `r` levels: code blocks with at most `ρ` wrong sites each,
except that the blocks of the marked wires are arbitrary. -/
def blockInput (c : Code Q S) (ρ : ℕ) :
    (r : ℕ) → (A : Ports) → (A → Bool) → Space Q (region S r A) A
  | 0, A, δ => Submodule.span ℂ {T | ∃ N : A → Mat Q Q, Allows Scalar δ N ∧ T = bank N}
  | r + 1, A, δ => Submodule.span ℂ {T | ∃ M ∈ blockInput c ρ r (grid A S) (δ ∘ Prod.fst),
      ∃ N : A → Mat (words S Q) Q, Allows (cut c ρ).write δ N ∧
        T = M * flattenOutputs (bank N)}

/-- The sites of the marked blocks. -/
def marked : (r : ℕ) → (A : Ports) → (A → Bool) → region S r A → Bool
  | 0, _, δ => δ
  | r + 1, A, δ => marked r (grid A S) (δ ∘ Prod.fst)

theorem scalar_write {s : ℂ} {T : Mat (words S Q) Q} (h : (cut c ρ).write T) :
    (cut c ρ).write (s • T) := by
  obtain ⟨M, hm, rfl⟩ := h
  exact ⟨s • M, Submodule.smul_mem _ s hm, rfl⟩

theorem damage_input {δ : A → Bool} {N : grid A S → Mat Q Q}
    (hn : Allows Scalar (A := grid A S) (δ ∘ Prod.fst) N) {R : A → Mat (words S Q) Q}
    (hr : Allows (cut c ρ).write δ R) :
    ∃ R' : A → Mat (words S Q) Q, Allows (cut c ρ).write δ R' ∧
      groupOutputs (bank N * flattenOutputs (bank R)) = bank R' := by
  refine ⟨fun i => onRow N i * R i, fun i hi => ?_, ?_⟩
  · choose s hs using fun j => hn (i, j) hi
    have he : onRow N i = (∏ j, s j) • (1 : Mat (words S Q) (words S Q)) := by
      unfold onRow
      rw [show (fun j => N (i, j)) = _ from funext hs]
      exact bank_scalar (A := S) (Q := Q) s
    change (cut c ρ).write (onRow N i * R i)
    rw [he, Matrix.smul_mul, Matrix.one_mul]
    exact scalar_write (hr i hi)
  rw [group_mul, group_bank, ← bank_mul]
  rfl

/-- Level reduction with arbitrary blocks on the marked input wires. -/
theorem Corrects.recursive_broken (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (r : ℕ)
    (u : Net G J A B) (a : J → Labels m r) (δ : A → Bool) :
    ∀ M ∈ (P.compile r u).path (flatten m r a), ∀ i, ∀ T ∈ blockInput c ρ r A δ,
      (repeatedRead c v r B).op i * M * T ∈
        damaged (u.path fun y => Labels.bad k (a y)) δ := by
  induction r generalizing J A B with
  | zero =>
    intro M hm i T ht
    let M' : Act Q B A := M
    let T' : Act Q A A := T
    change (1 : Act Q B B) * M' * T' ∈ _
    refine span_after ?_ ht
    rintro _ ⟨N, hn, rfl⟩
    rw [Matrix.one_mul]
    exact damaged_mem hm hn
  | succ r ih =>
    intro M hm i T ht
    let M' : Act Q (region S r (grid B S)) (region S r (grid A S)) := M
    let T' : Act Q (region S r (grid A S)) A := T
    change (compareBlocks c v B).op i.1 * (repeatedRead c v r (grid B S)).op i.2 * M' * T' ∈ _
    refine span_after ?_ ht
    rintro _ ⟨W, hw, R, hr, rfl⟩
    have hu := ih (P.grow u) (descendants a) (δ ∘ Prod.fst) M hm i.2 W hw
    have he : (compareBlocks c v B).op i.1 * (repeatedRead c v r (grid B S)).op i.2 * M' *
        (W * flattenOutputs (bank R)) = (compareBlocks c v B).op i.1 *
          ((repeatedRead c v r (grid B S)).op i.2 * M' * W) * flattenOutputs (bank R) := by
      simp only [Matrix.mul_assoc]
    rw [he]
    refine span_between ?_ hu
    rintro _ ⟨N, hn, D, hd, rfl⟩
    obtain ⟨R', hr', e⟩ := damage_input hd hr
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (bank D), compare_matrix, e,
      ← promote_descendants]
    exact (hp.fit x _ u).remove_broken (fun s => hc.use_reads hk (i.1 s)) hr'
      (blocks_mem hn)

/-- Any operators on the sites of the marked blocks, after perfect encoding. -/
theorem marked_input (c : Code Q S) (ρ r : ℕ) (A : Ports) (δ : A → Bool)
    {N : region S r A → Mat Q Q} (hn : Allows Scalar (marked r A δ) N)
    (j : (repeatedEncode c r A).Index) :
    bank N * (repeatedEncode c r A).op j ∈ blockInput c ρ r A δ := by
  induction r generalizing A with
  | zero =>
    let N' : A → Mat Q Q := N
    change bank N' * (1 : Act Q A A) ∈ _
    rw [Matrix.mul_one]
    exact Submodule.subset_span ⟨N, hn, rfl⟩
  | succ r ih =>
    refine Submodule.subset_span ⟨_, ih (grid A S) (δ ∘ Prod.fst) hn j.1,
      fun _ => outputBlock c.embed, fun _ _ => code_writes c ρ, ?_⟩
    rw [← group_columns, flat_group, Matrix.mul_assoc]
    rfl

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
