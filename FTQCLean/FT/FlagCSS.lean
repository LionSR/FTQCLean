/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagCircuit
import FTQCLean.Stabilizer.CSS

/-!
# Flag error correction for CSS codes with checks of weight at most five

For a CSS code, the flagged errors of an `X`-type flagged circuit (all controlled Paulis are `X`)
have an `X` part inside the support of the measured check and a `Z` part on one qubit. When the
check has weight at most five, every `X` error inside its support has weight at most two up to
the check, and two `Z` errors on one qubit each have weight at most two together. On a code of
distance at least three, two flagged errors with the same syndrome therefore differ by a
stabilizer: the flagged errors are distinguishable, for **every** order of the controlled gates.
The same holds for `Z`-type circuits.

## Main statements

* `PauliFrame.FlagCircuit.distinguishable_of_xType`,
  `PauliFrame.FlagCircuit.distinguishable_of_zType`: distinguishability of the flagged errors.
* `PauliFrame.flagCircuitEC_isECCP_css`: the Chao–Reichardt protocol corrects one error on every
  CSS code of distance at least three whose checks have weight at most five, each measured by a
  flagged circuit of its own type in any gate order.

Source: R. Chao, B. W. Reichardt, arXiv:1705.02329v1 (the flagged-error condition for
distance-three codes); the weight-five bound and the any-order statement are derived here.
-/

open Finset

namespace PauliFrame

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- Every word or its complement has weight at most two when there are at most five
positions. -/
theorem hammingNorm_le_two_or_add_one {κ : Type*} [Fintype κ] (hκ : Fintype.card κ ≤ 5)
    (q : κ → F2) : hammingNorm q ≤ 2 ∨ hammingNorm (q + 1) ≤ 2 := by
  classical
  have h : hammingNorm q + hammingNorm (q + 1) = Fintype.card κ := by
    have hc : (univ.filter fun i => (q + 1) i ≠ 0) = univ.filter fun i => ¬ q i ≠ 0 :=
      Finset.filter_congr fun i _ => by
        rcases F2.eq_zero_or_eq_one (q i) with h | h <;>
          simp only [Pi.add_apply, Pi.one_apply, ne_eq, h] <;> decide
    rw [hammingNorm, hammingNorm, hc]
    exact (Finset.card_filter_add_card_filter_not (s := univ) (fun i => q i ≠ 0)).trans
      Finset.card_univ
  omega

/-- A word on the qubits of one gate has weight at most one. -/
theorem hammingNorm_le_one_of_supported {a : Fin w → F2} {n : ℕ}
    (h : ∀ j : Fin w, j.val ≠ n → a j = 0) : hammingNorm a ≤ 1 := by
  refine (hammingNorm_le_card_of_forall_notMem (S := univ.filter fun j : Fin w => j.val = n)
    fun j hj =>
    h j fun e => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)).trans ?_
  exact Finset.card_le_one.2 fun a ha b hb => Fin.ext (by
    rw [(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 hb).2])

omit [Fintype ι] in
theorem x_push_mk {κ : Type*} [Fintype κ] (pos : κ → ι) (u : Symp κ F2) :
    Symp.mk (Symp.x (push pos u)) 0 = push pos (Symp.mk (Symp.x u) 0) := by
  apply Symp.ext_xz <;> funext i <;>
    simp only [Symp.x_mk, Symp.z_mk, x_push, z_push, Pi.zero_apply, Finset.sum_const_zero]

omit [Fintype ι] in
theorem z_push_mk {κ : Type*} [Fintype κ] (pos : κ → ι) (u : Symp κ F2) :
    Symp.mk 0 (Symp.z (push pos u)) = push pos (Symp.mk 0 (Symp.z u)) := by
  apply Symp.ext_xz <;> funext i <;>
    simp only [Symp.x_mk, Symp.z_mk, x_push, z_push, Pi.zero_apply, Finset.sum_const_zero]

theorem weight_push_mk_le {κ : Type*} [Fintype κ] (pos : κ → ι) (a b : κ → F2) :
    Symp.weight (push pos (Symp.mk a b)) ≤ hammingNorm a + hammingNorm b := by
  classical
  refine (weight_push_le _ _).trans ((weight_mk_le_card
    ((univ.filter fun i => a i ≠ 0) ∪ (univ.filter fun i => b i ≠ 0)) fun i hi => ?_).trans
    (card_union_le _ _))
  rw [mem_union, not_or] at hi
  exact ⟨eq_zero_of_notMem_support hi.1, eq_zero_of_notMem_support hi.2⟩

section Split

variable {V : Submodule F2 (Symp ι F2)}

/-- A pure `X` error inside the support of an `X`-type check of weight at most five that lies in
the normalizer is a stabilizer, on a code of distance at least three. -/
theorem mem_of_push_mk_x (hV : V ≤ Symp.dual V) (hd : DistGE V 3) (pos : Fin w → ι)
    (hw : w ≤ 5) (hP : push pos (Symp.mk 1 0) ∈ V) (q : Fin w → F2)
    (hq : push pos (Symp.mk q 0) ∈ Symp.dual V) : push pos (Symp.mk q 0) ∈ V := by
  rcases hammingNorm_le_two_or_add_one (by simpa using hw) q with h | h
  · exact hd _ hq (by have := weight_push_mk_le pos q 0; simp at this; omega)
  · have he : push pos (Symp.mk (q + 1) 0) = push pos (Symp.mk q 0) + push pos (Symp.mk 1 0) := by
      rw [← map_add, Symp.mk_add, add_zero]
    have hin : push pos (Symp.mk (q + 1) 0) ∈ V := by
      refine hd _ ?_ (by have := weight_push_mk_le pos (q + 1) 0; simp at this; omega)
      rw [he]
      exact (Symp.dual V).add_mem hq (hV hP)
    have : push pos (Symp.mk q 0) = push pos (Symp.mk (q + 1) 0) + push pos (Symp.mk 1 0) := by
      rw [he]; f2_abel
    rw [this]
    exact V.add_mem hin hP

/-- The `Z` analogue of `mem_of_push_mk_x`. -/
theorem mem_of_push_mk_z (hV : V ≤ Symp.dual V) (hd : DistGE V 3) (pos : Fin w → ι)
    (hw : w ≤ 5) (hP : push pos (Symp.mk 0 1) ∈ V) (q : Fin w → F2)
    (hq : push pos (Symp.mk 0 q) ∈ Symp.dual V) : push pos (Symp.mk 0 q) ∈ V := by
  rcases hammingNorm_le_two_or_add_one (by simpa using hw) q with h | h
  · exact hd _ hq (by have := weight_push_mk_le pos 0 q; simp at this; omega)
  · have he : push pos (Symp.mk 0 (q + 1)) = push pos (Symp.mk 0 q) + push pos (Symp.mk 0 1) := by
      rw [← map_add, Symp.mk_add, add_zero]
    have hin : push pos (Symp.mk 0 (q + 1)) ∈ V := by
      refine hd _ ?_ (by have := weight_push_mk_le pos 0 (q + 1); simp at this; omega)
      rw [he]
      exact (Symp.dual V).add_mem hq (hV hP)
    have : push pos (Symp.mk 0 q) = push pos (Symp.mk 0 (q + 1)) + push pos (Symp.mk 0 1) := by
      rw [he]; f2_abel
    rw [this]
    exact V.add_mem hin hP

/-- `V` is **CSS-split**: a vector lies in `V` exactly when its `X` and `Z` parts do, and the
same holds for the normalizer. -/
structure IsCSSSplit (V : Submodule F2 (Symp ι F2)) : Prop where
  mem : ∀ v, v ∈ V ↔ Symp.mk (Symp.x v) 0 ∈ V ∧ Symp.mk 0 (Symp.z v) ∈ V
  mem_dual : ∀ v ∈ Symp.dual V, Symp.mk (Symp.x v) 0 ∈ Symp.dual V ∧
    Symp.mk 0 (Symp.z v) ∈ Symp.dual V

omit [DecidableEq ι] in
/-- The stabilizer space of a CSS code is CSS-split. -/
theorem _root_.CSSCode.isCSSSplit (C : CSSCode ι) : IsCSSSplit C.toStabCode.hat where
  mem v := by
    simp only [CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
    exact ⟨fun h => ⟨⟨h.1, C.C_Z.zero_mem⟩, ⟨C.C_X.zero_mem, h.2⟩⟩, fun h => ⟨h.1.1, h.2.2⟩⟩
  mem_dual v hv := by
    rw [CSSCode.mem_dual_hat_toStabCode] at hv
    simp only [CSSCode.mem_dual_hat_toStabCode, Symp.x_mk, Symp.z_mk]
    exact ⟨⟨hv.1, C.C_X.dual.zero_mem⟩, ⟨C.C_Z.dual.zero_mem, hv.2⟩⟩

end Split

namespace FlagCircuit

variable {V : Submodule F2 (Symp ι F2)} {κ : Type*} {M : κ → Symp ι F2}

/-- **Flagged errors of an `X`-type circuit are distinguishable** on a CSS code of distance at
least three when the check has weight at most five, whatever the order of the gates. -/
theorem distinguishable_of_xType (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range M) = V) (hd : DistGE V 3) (hS : IsCSSSplit V)
    (C : FlagCircuit ι w) (hw : w ≤ 5) (hX : C.ctrl = Symp.mk 1 0) (hP : C.pauli ∈ V) :
    Distinguishable M V C.hooks := by
  rintro _ ⟨n, v, hv, -, rfl⟩ _ ⟨n', v', hv', -, rfl⟩ hsyn
  have hdual := (syn_eq_syn_iff hM).1 hsyn
  have hu : C.tail n + push C.pos v + (C.tail n' + push C.pos v') =
      push C.pos (Symp.mk (tailPat w n + Symp.x v + (tailPat w n' + Symp.x v'))
        (Symp.z v + Symp.z v')) := by
    have hv0 : v = Symp.mk (Symp.x v) (Symp.z v) := (Symp.mk_x_z v).symm
    have hv0' : v' = Symp.mk (Symp.x v') (Symp.z v') := (Symp.mk_x_z v').symm
    simp only [tail, hX, mask, Symp.x_mk, Symp.z_mk, mul_one, mul_zero]
    rw [hv0, hv0', ← map_add, ← map_add, ← map_add, Symp.mk_add, Symp.mk_add, Symp.mk_add]
    simp only [Symp.x_mk, Symp.z_mk, zero_add]
  rw [hu] at hdual ⊢
  obtain ⟨hx, hz⟩ := hS.mem_dual _ hdual
  refine (hS.mem _).2 ⟨?_, ?_⟩
  · rw [x_push_mk, Symp.x_mk] at hx ⊢
    exact mem_of_push_mk_x hV hd C.pos hw (by rwa [pauli, hX] at hP) _ hx
  · rw [z_push_mk, Symp.z_mk] at hz ⊢
    refine hd _ hz ((weight_push_mk_le _ _ _).trans_lt ?_)
    have h1 := hammingNorm_le_one_of_supported (a := Symp.z v) fun j hj => (hv j hj).2
    have h2 := hammingNorm_le_one_of_supported (a := Symp.z v') fun j hj => (hv' j hj).2
    have := hammingNorm_add_le (Symp.z v) (Symp.z v')
    simp only [hammingNorm_zero]
    omega

/-- **Flagged errors of a `Z`-type circuit are distinguishable** on a CSS code of distance at
least three when the check has weight at most five, whatever the order of the gates. -/
theorem distinguishable_of_zType (hV : V ≤ Symp.dual V)
    (hM : Submodule.span F2 (Set.range M) = V) (hd : DistGE V 3) (hS : IsCSSSplit V)
    (C : FlagCircuit ι w) (hw : w ≤ 5) (hZ : C.ctrl = Symp.mk 0 1) (hP : C.pauli ∈ V) :
    Distinguishable M V C.hooks := by
  rintro _ ⟨n, v, hv, -, rfl⟩ _ ⟨n', v', hv', -, rfl⟩ hsyn
  have hdual := (syn_eq_syn_iff hM).1 hsyn
  have hu : C.tail n + push C.pos v + (C.tail n' + push C.pos v') =
      push C.pos (Symp.mk (Symp.x v + Symp.x v')
        (tailPat w n + Symp.z v + (tailPat w n' + Symp.z v'))) := by
    have hv0 : v = Symp.mk (Symp.x v) (Symp.z v) := (Symp.mk_x_z v).symm
    have hv0' : v' = Symp.mk (Symp.x v') (Symp.z v') := (Symp.mk_x_z v').symm
    simp only [tail, hZ, mask, Symp.x_mk, Symp.z_mk, mul_one, mul_zero]
    rw [hv0, hv0', ← map_add, ← map_add, ← map_add, Symp.mk_add, Symp.mk_add, Symp.mk_add]
    simp only [Symp.x_mk, Symp.z_mk, zero_add]
  rw [hu] at hdual ⊢
  obtain ⟨hx, hz⟩ := hS.mem_dual _ hdual
  refine (hS.mem _).2 ⟨?_, ?_⟩
  · rw [x_push_mk, Symp.x_mk] at hx ⊢
    refine hd _ hx ((weight_push_mk_le _ _ _).trans_lt ?_)
    have h1 := hammingNorm_le_one_of_supported (a := Symp.x v) fun j hj => (hv j hj).1
    have h2 := hammingNorm_le_one_of_supported (a := Symp.x v') fun j hj => (hv' j hj).1
    have := hammingNorm_add_le (Symp.x v) (Symp.x v')
    simp only [hammingNorm_zero]
    omega
  · rw [z_push_mk, Symp.z_mk] at hz ⊢
    exact mem_of_push_mk_z hV hd C.pos hw (by rwa [pauli, hZ] at hP) _ hz

end FlagCircuit

/-! ### The protocol on CSS codes -/

section Protocol

variable {V : Submodule F2 (Symp ι F2)} {m : ℕ} {wd : ℕ → ℕ} {Φ : ℕ → Type*}

/-- **Chao–Reichardt flag error correction on CSS codes** (ECCP, `t = 1`). On a CSS-split
stabilizer space of distance at least three generated by checks of weight at most five, each
measured by a flagged circuit of `X` or `Z` type in any order of its gates, the flag protocol
with any fault-free-ideal unflagged extraction, a weight-one decoder and the canonical flag
decoders corrects every combination of input errors and faults of total number at most one. -/
theorem flagCircuitEC_isECCP_css (hV : V ≤ Symp.dual V) (hS : IsCSSSplit V)
    (C : (j : ℕ) → FlagCircuit ι (wd j))
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = V) (hd : DistGE V 3)
    (hw : ∀ j < m, wd j ≤ 5)
    (htype : ∀ j < m, (C j).ctrl = Symp.mk 1 0 ∨ (C j).ctrl = Symp.mk 0 1)
    {P : (j : ℕ) → StepGadget ι (Φ j)} (hP : ∀ j, (P j).IsMeasStep (C j).pauli 0)
    {δ : (Fin m → F2) → Symp ι F2} (hδ : IsSympDecoder (fun j : Fin m => (C j).pauli) 1 δ) :
    (flagEC m (fun j => (C j).gadget) P δ
      (fun i => flagDecoder (fun j : Fin m => (C j).pauli) (C i).hooks)).IsECCP V 1 := by
  refine flagCircuitEC_isECCP hV C hM hd (fun i hi => ?_) hP hδ
  have hPi : (C i).pauli ∈ V := generators_mem hM ⟨i, hi⟩
  rcases htype i hi with h | h
  · exact (C i).distinguishable_of_xType hV hM hd hS (hw i hi) h hPi
  · exact (C i).distinguishable_of_zType hV hM hd hS (hw i hi) h hPi

end Protocol

end PauliFrame
