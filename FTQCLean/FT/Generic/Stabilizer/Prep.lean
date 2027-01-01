/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Scheduling.Prefix
import FTQCLean.FT.Generic.Stabilizer.Idle
import FTQCLean.FT.Generic.CoherentNoise.CutDecoder
import FTQCLean.FT.Universal.Program.Translate

/-!
# The preparation of the qubits of a program

Gottesman, Definition 10.1 with Theorem 15.5. A program on qubits is preceded by the preparation of
`|0⟩` on every qubit, with a Pauli location that applies the identity before and after every
preparation (`StabKit.initSpec`). In a simulation by the concatenation of a stabilizer code these
locations are simulated by the gadgets of the code, that of the preparation included, so that the
initial state of the physical qubits is arbitrary: the first Pauli location is the first location on
every physical qubit, whose faults account for the initial state, and an operator can be inserted
before the second one.

## Main definitions

* `StabKit.initQ`: the three locations on every qubit.
* `StabKit.initSpec`: the program after the preparation of its qubits.

## Main statements

* `StabKit.act_ops_initSpec_le`: the preparations without faults produce `|0…0⟩` from every state.
* `StabKit.firstIn_initSpec`: the first locations on the registers are Pauli locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Sections 10.1.4, 12.2.3 and 15.8.3, Theorem 15.5.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-- A location from the time `k` on that acts on a system comes at or after the first one. -/
theorem ACircuit.exists_nxt_le {k : ℕ} {b : B} {j : Fin (n + 2)} (hj : k ≤ j.val)
    (hb : b ∈ C.prog.blk j) : ∃ i, C.nxt k b = some i ∧ i ≤ j := by
  have hj' : j ∈ (List.finRange (n + 2)).drop k := mem_drop_finRange.2 hj
  have h : (C.nxt k b).isSome := by
    rw [ACircuit.nxt, LocData.nxt, List.find?_isSome]
    exact ⟨j, hj', decide_eq_true hb⟩
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 h
  refine ⟨i, hi, ?_⟩
  obtain ⟨-, l₁, l₂, h1, h2⟩ := List.find?_eq_some_iff_append.1 hi
  have h3 : ((List.finRange (n + 2)).drop k).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).sublist (List.drop_sublist _ _)
  rw [h1] at hj' h3
  rcases List.mem_append.1 hj' with h4 | h4
  · have h5 := h2 j h4
    simp only [decide_eq_true (show b ∈ univ.map (C.prog.data.pos j) from hb)] at h5
    exact absurd h5 (by simp)
  · rcases List.mem_cons.1 h4 with h4 | h4
    · exact h4.ge
    · exact ((List.pairwise_cons.1 (List.pairwise_append.1 h3).2.1).1 j h4).le

end Kit

namespace StabKit

open HilbertStrip CMCircuit KitMeas SteaneKit Kit MemEC MemTower Compile

/-- A location on one qubit. -/
def unary {B : Type} (b : B) : Fin 1 ↪ B :=
  ⟨fun _ => b, fun x y _ => Subsingleton.elim x y⟩

variable {u : Prop} {Rd : Type} (rdL : F2 → Rd) {Out : Type}

section Init

variable (B : Type) [Fintype B]

/-- The qubit of a location of the preparation. -/
noncomputable def initWire (j : Fin (3 * Fintype.card B)) : B :=
  (Fintype.equivFin B).symm j.modNat

/-- **The preparation of the qubits**: the Pauli `1`, the preparation of `|0⟩` and the Pauli `1` on
every qubit. -/
noncomputable def initQ (j : Fin (3 * Fintype.card B)) :
    Σ σ : (alph u rdL).Sh, (Fin ((alph u rdL).ar σ) ↪ B) × (alph u rdL).P σ :=
  if j.divNat = 1 then ⟨SSh.prep, unary (initWire B j), ()⟩
    else ⟨SSh.pauli, unary (initWire B j), ((0 : F2), (0 : F2))⟩

variable {B rdL}

theorem initQ_prep {j : Fin (3 * Fintype.card B)} (h : j.divNat = 1) :
    initQ (u := u) rdL B j = ⟨SSh.prep, unary (initWire B j), ()⟩ :=
  ite_eq_left h

theorem initQ_pauli {j : Fin (3 * Fintype.card B)} (h : j.divNat ≠ 1) :
    initQ (u := u) rdL B j = ⟨SSh.pauli, unary (initWire B j), ((0 : F2), (0 : F2))⟩ :=
  ite_eq_right h

omit [Fintype B] in
theorem map_unary (b : B) : univ.map (unary b) = {b} := by
  ext b'
  simp only [mem_map, mem_univ, true_and, mem_singleton]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨0, h.symm⟩⟩

theorem map_initQ (j : Fin (3 * Fintype.card B)) :
    univ.map (initQ (u := u) rdL B j).2.1 = {initWire B j} := by
  by_cases h : j.divNat = 1
  · rw [initQ_prep h]
    exact map_unary _
  · rw [initQ_pauli h]
    exact map_unary _

/-- The Pauli location with the operator `1`. -/
theorem gate_pauli_one (o) : (alph u rdL).gate SSh.pauli ((0 : F2), (0 : F2)) o =
    (1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) := by
  change BlockCode.place1 (0 : Fin 1) (xzMat 0 0) = _
  rw [MagicTwirl.xzMat_zero_zero, BlockCode.place1_one]

/-- **A Pauli location that applies the identity does nothing.** -/
theorem locSp_pauli_le_one [DecidableEq B] (b : B) (w) :
    (locSp (A := alph u rdL) SSh.pauli False ((0 : F2), (0 : F2)) w).map
      (liftA (unary b)).toLinearMap ≤ (1 : Submodule ℂ (Matrix (B → F2) (B → F2) ℂ)) := by
  refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
  rintro N (h | ⟨o, -, rfl⟩)
  · exact h.elim
  · have h2 : liftA (Lb := F2) (unary b)
        ((alph u rdL).gate SSh.pauli ((0 : F2), (0 : F2)) o) = 1 :=
      (congrArg (liftA (Lb := F2) (unary b)) (gate_pauli_one o)).trans (map_one _)
    have h3 : (1 : Matrix (B → F2) (B → F2) ℂ) ∈
        (1 : Submodule ℂ (Matrix (B → F2) (B → F2) ℂ)) := Submodule.one_le.1 le_rfl
    rw [← h2] at h3
    exact h3

/-- The vectors that vanish where one of the qubits `T` is `1`. -/
def zeroOn (T : Set B) : Submodule ℂ ((B → F2) → ℂ) where
  carrier := {x | ∀ τ, ∀ b ∈ T, τ b ≠ 0 → x τ = 0}
  add_mem' h h' τ b hb hτ := by
    rw [Pi.add_apply, h τ b hb hτ, h' τ b hb hτ, add_zero]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c x h τ b hb hτ := by
    rw [Pi.smul_apply, h τ b hb hτ, smul_zero]

/-- The operator `|0⟩⟨o|` on a qubit. -/
theorem place1_ket0bra_mem [DecidableEq B] (b : B) (o : F2) {T : Set B} {x : (B → F2) → ℂ}
    (hx : x ∈ zeroOn T) : BlockCode.place1 b (Matrix.single (0 : F2) o
      (1 : ℂ)) *ᵥ x ∈ zeroOn (insert b T) := by
  intro τ b' hb' hτ
  rw [place1_mulVec_apply]
  refine sum_eq_zero fun z _ => ?_
  have hk := Matrix.single_zero_one_apply
  rw [hk]
  change (if τ b = 0 ∧ z = o then (1 : ℂ) else 0) * _ = 0
  split_ifs with h
  · rcases hb' with rfl | hb'
    · exact absurd h.1 hτ
    · have h2 : b' ≠ b := fun h' => hτ (h' ▸ h.1)
      rw [hx _ b' hb' (by rwa [Function.update_of_ne h2]), mul_zero]
  · exact zero_mul _

/-- **The preparation of `|0⟩`** on a qubit leaves the others in `|0⟩`. -/
theorem act_locSp_prep_le [DecidableEq B] (b : B) (w) (T : Set B) :
    act ((locSp (A := alph u rdL) SSh.prep False () w).map
      (liftA (unary b)).toLinearMap) (zeroOn T) ≤ zeroOn (insert b T) := by
  refine act_le.2 fun N hN x hx => ?_
  obtain ⟨N, hN, rfl⟩ := hN
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain hN | ⟨o, -, rfl⟩ := hN
    · exact hN.elim
    have h1 : (liftA (unary b)).toLinearMap ((alph u rdL).gate SSh.prep () o) =
        BlockCode.place1 b (Matrix.single (0 : F2) o (1 : ℂ)) :=
          liftI_const_place1 b (Matrix.single (0 : F2) o (1 : ℂ))
    rw [h1]
    exact place1_ket0bra_mem b o hx
  | zero =>
    rw [map_zero, zero_mulVec]
    exact Submodule.zero_mem _
  | add N N' _ _ h h' =>
    rw [map_add, add_mulVec]
    exact Submodule.add_mem _ h h'
  | smul c N _ h =>
    rw [map_smul, smul_mulVec]
    exact Submodule.smul_mem _ c h

/-- **Preparations of `|0⟩` without faults** put all their qubits in `|0⟩`. -/
theorem act_ops_prep_le [DecidableEq B] {Mm I : Type} (D : LocData (alph u rdL) B Mm I)
    (v : ∀ i, (alph u rdL).Ov (D.sh i)) (wi : I → B) :
    ∀ (l : List I) (m : Mm) (T : Set B), (∀ i ∈ l, ∀ m (T : Set B),
      act ((locSp (D.sh i) False (D.sel i m) (v i)).map (liftA (D.pos i)).toLinearMap) (zeroOn T) ≤
        zeroOn (insert (wi i) T)) →
      act (D.ops (fun _ => False) v l m) (zeroOn T) ≤ zeroOn (T ∪ {b | ∃ i ∈ l, wi i = b})
  | [], m, T, _ => by
    rw [LocData.ops_nil, act_one]
    intro x hx τ b hb
    exact hx τ b (hb.resolve_right fun h => by simp at h)
  | i :: l, m, T, h => by
    rw [LocData.ops_cons]
    refine act_mul_le (h i List.mem_cons_self m T) ((act_ops_prep_le D v wi l _ _ fun j hj =>
      h j (List.mem_cons_of_mem _ hj)).trans fun x hx τ b hb => hx τ b ?_)
    rcases hb with hb | ⟨j, hj, hb⟩
    · exact .inl (.inr hb)
    · rcases List.mem_cons.1 hj with rfl | hj
      · exact .inl (.inl hb.symm)
      · exact .inr ⟨j, hj, hb⟩

end Init

/-! ### The program after the preparation -/

/-- **The program after the preparation of its qubits.** -/
noncomputable def initSpec (s : KSpec (alph u rdL) Out) : KSpec (alph u rdL) Out :=
  s.after (initQ rdL s.B)

variable {rdL} (s : KSpec (alph u rdL) Out)

theorem blk_initSpec {i : Fin ((initSpec rdL s).n + 2)} (h : i.val < 3 * Fintype.card s.B) :
    (initSpec rdL s).circ.prog.blk i = {initWire s.B ⟨i.val, h⟩} := by
  have key : ∀ (x : Fin (3 * Fintype.card s.B) ⊕ Fin (s.n + 2)) (j), x = .inl j →
      univ.map ((s.circ.prog.data.before (initQ rdL s.B)).pos x) = {initWire s.B j} := by
    rintro _ j rfl
    exact map_initQ j
  exact key _ _ (KSpec.exists_locE_eq_inl h)

theorem sh_initSpec {i : Fin ((initSpec rdL s).n + 2)} (h : i.val < 3 * Fintype.card s.B)
    (h' : i.val / Fintype.card s.B ≠ 1) : (initSpec rdL s).circ.prog.sh i = SSh.pauli := by
  have key : ∀ (x : Fin (3 * Fintype.card s.B) ⊕ Fin (s.n + 2)) (j), x = .inl j →
      j.divNat ≠ 1 → (s.circ.prog.data.before (initQ rdL s.B)).sh x = SSh.pauli := by
    rintro _ j rfl hj
    exact congrArg Sigma.fst (initQ_pauli hj)
  exact key _ _ (KSpec.exists_locE_eq_inl h) fun h1 => h' (congrArg Fin.val h1)

/-- The locations of the preparation are Pauli locations and preparations of `|0⟩`. -/
theorem sh_initSpec_or {i : Fin ((initSpec rdL s).n + 2)} (h : i.val < 3 * Fintype.card s.B) :
    (initSpec rdL s).circ.prog.sh i = SSh.pauli ∨ (initSpec rdL s).circ.prog.sh i = SSh.prep := by
  have key : ∀ (x : Fin (3 * Fintype.card s.B) ⊕ Fin (s.n + 2)) (j), x = .inl j →
      (s.circ.prog.data.before (initQ rdL s.B)).sh x = SSh.pauli ∨
        (s.circ.prog.data.before (initQ rdL s.B)).sh x = SSh.prep := by
    rintro _ j rfl
    by_cases hj : j.divNat = 1
    · exact .inr (congrArg Sigma.fst (initQ_prep hj))
    · exact .inl (congrArg Sigma.fst (initQ_pauli hj))
  exact key _ _ (KSpec.exists_locE_eq_inl h)

theorem sh_initSpec_inr (i : Fin (s.n + 2)) : (initSpec rdL s).circ.prog.sh
    ((KSpec.locE (3 * Fintype.card s.B) s.n).symm (.inr i)) = s.circ.prog.sh i :=
  congrArg (s.circ.prog.data.before (initQ rdL s.B)).sh (Equiv.apply_symm_apply _ _)

/-- **The preparations without faults produce the state `|0…0⟩`** from every state. -/
theorem act_ops_initSpec_le (v : ∀ i, (alph u rdL).Ov ((initSpec rdL s).circ.prog.sh i)) (m : s.M) :
    act ((initSpec rdL s).circ.prog.data.ops (fun _ => False) v
      (((List.finRange (3 * Fintype.card s.B + s.n + 2)).take (2 * Fintype.card s.B)).drop
        (Fintype.card s.B)) m) ⊤ ≤ Submodule.span ℂ {Pi.single 0 1} := by
  have key : ∀ (y : Σ σ : (alph u rdL).Sh, (Fin ((alph u rdL).ar σ) ↪ s.B) × (alph u rdL).P σ)
      (b : s.B), y = ⟨SSh.prep, unary b, ()⟩ → ∀ w (T : Set s.B),
        act ((locSp y.1 False y.2.2 w).map (liftA y.2.1).toLinearMap) (zeroOn T) ≤
          zeroOn (insert b T) := by
    rintro _ b rfl w T
    exact act_locSp_prep_le b w T
  have key' : ∀ (x : Fin (3 * Fintype.card s.B) ⊕ Fin (s.n + 2)) (j), x = .inl j →
      j.divNat = 1 → ∀ m w (T : Set s.B),
        act ((locSp ((s.circ.prog.data.before (initQ rdL s.B)).sh x) False
          ((s.circ.prog.data.before (initQ rdL s.B)).sel x m) w).map
            (liftA ((s.circ.prog.data.before (initQ rdL s.B)).pos x)).toLinearMap) (zeroOn T) ≤
              zeroOn (insert (initWire s.B j) T) := by
    rintro _ j rfl hj m w T
    exact key _ _ (initQ_prep hj) w T
  have hN : 0 < Fintype.card s.B := Fintype.card_pos
  let wi : Fin (3 * Fintype.card s.B + s.n + 2) → s.B := fun i =>
    if h : i.val < 3 * Fintype.card s.B then initWire s.B ⟨i.val, h⟩ else Classical.arbitrary _
  have h1 := act_ops_prep_le (initSpec rdL s).circ.prog.data v wi
    (((List.finRange (3 * Fintype.card s.B + s.n + 2)).take (2 * Fintype.card s.B)).drop
      (Fintype.card s.B)) m ∅ fun i hi m T => by
    obtain ⟨h2, h2'⟩ := mem_drop_take_finRange.1 hi
    have h3 : i.val < 3 * Fintype.card s.B := by omega
    have h4 : wi i = initWire s.B ⟨i.val, h3⟩ := dite_eq_left h3
    rw [h4]
    refine key' _ _ (KSpec.exists_locE_eq_inl h3) (Fin.ext ?_) _ _ _
    change i.val / _ = 1
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  refine (act_mono le_rfl fun x _ => ?_).trans (h1.trans fun x hx => ?_)
  · exact fun _ _ h => absurd h (Set.notMem_empty _)
  · refine Submodule.mem_span_singleton.2 ⟨x 0, funext fun τ => ?_⟩
    rw [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs with hτ
    · rw [hτ, mul_one]
    · obtain ⟨b, hb⟩ := Function.ne_iff.1 hτ
      rw [mul_zero]
      have h1 := (Fintype.equivFin s.B b).isLt
      have h2 : Fintype.card s.B + (Fintype.equivFin s.B b).val <
          3 * Fintype.card s.B + s.n + 2 := by omega
      refine (hx τ b (.inr ⟨⟨_, h2⟩, ?_, ?_⟩) hb).symm
      · refine mem_drop_take_finRange.2 ⟨Nat.le_add_right _ _, ?_⟩
        change Fintype.card s.B + (Fintype.equivFin s.B b).val < _
        omega
      · have h3 : Fintype.card s.B + (Fintype.equivFin s.B b).val < 3 * Fintype.card s.B := by
          omega
        refine (dite_eq_left h3).trans ((Equiv.symm_apply_eq _).2 (Fin.ext ?_))
        change (Fintype.card s.B + (Fintype.equivFin s.B b).val) % _ = _
        rw [Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (Fintype.equivFin s.B b).isLt

/-! ### On registers -/

variable {s} {V lam : Type} [Fintype V] [DecidableEq V] [Fintype lam] [DecidableEq lam]
  {e : s.B ↪ V × lam}

/-- **The first locations on the registers** from the beginning and after the preparations are Pauli
locations. -/
theorem nxt_initSpec {c : ℕ} (hc : c < 3) (hc' : c ≠ 1) {v : V}
    {i : Fin ((initSpec rdL s).n + 2)}
    (hi : ((initSpec rdL s).place e).circ.nxt (c * Fintype.card s.B) v = some i) :
    i.val < (c + 1) * Fintype.card s.B ∧ (initSpec rdL s).circ.prog.sh i = SSh.pauli := by
  classical
  obtain ⟨h5, hv, -⟩ := Kit.nxt_eq_some_iff.1 hi
  obtain ⟨b, -, hb⟩ := (KSpec.mem_blk_place_iff (initSpec rdL s) e).1 hv
  have hN : 0 < Fintype.card s.B := Fintype.card_pos
  have h1 := (Fintype.equivFin s.B b).isLt
  have h2 : c * Fintype.card s.B + (Fintype.equivFin s.B b).val < 3 * Fintype.card s.B := by
    have := Nat.mul_le_mul_right (Fintype.card s.B) (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at this
    omega
  let j : Fin (3 * Fintype.card s.B + s.n + 2) :=
    ⟨c * Fintype.card s.B + (Fintype.equivFin s.B b).val, by omega⟩
  have h3 : v ∈ ((initSpec rdL s).place e).circ.prog.blk j := by
    refine (KSpec.mem_blk_place_iff (initSpec rdL s) e).2 ⟨b, ?_, hb⟩
    refine (blk_initSpec s (i := j) h2).symm ▸ mem_singleton.2 ?_
    refine ((Equiv.symm_apply_eq _).2 (Fin.ext ?_)).symm
    change (c * Fintype.card s.B + (Fintype.equivFin s.B b).val) % _ = _
    rw [Nat.mul_add_mod_self_right]
    exact Nat.mod_eq_of_lt h1
  obtain ⟨i', hi', hij⟩ := ACircuit.exists_nxt_le _ (k := c * Fintype.card s.B)
    (Nat.le_add_right _ _) h3
  obtain rfl := Option.some_injective _ (hi.symm.trans hi')
  have h4 : i.val ≤ c * Fintype.card s.B + (Fintype.equivFin s.B b).val := hij
  refine ⟨by rw [Nat.succ_mul]; omega, sh_initSpec s (by omega) ?_⟩
  rw [Nat.div_eq_of_lt_le h5 (by rw [Nat.succ_mul]; omega)]
  exact hc'

/-- **The first locations on the registers have the Pauli shapes** of the alphabet of a level. -/
theorem firstIn_initSpec {c : ℕ} (hc : c < 3) (hc' : c ≠ 1) :
    ((initSpec rdL s).place e).circ.FirstIn (fun σ => σ.1 = SSh.pauli) (c * Fintype.card s.B) :=
  fun _ _ hi => (nxt_initSpec hc hc' hi).2

end StabKit

end HilbertMB
