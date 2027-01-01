/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Register
import FTQCLean.Quantum.Code.Distance

/-!
# Fault runs of a circuit whose faulty systems share registers

Gottesman, Sections 13.5, 15.8.2 and 15.8.3, with Definition 10.1. The systems of a circuit are
placed at places of registers (`Kit.KSpec.place`). A fault at a location acts on whole registers,
hence on the other systems in the registers of the location. Suppose that the circuit begins with
locations on disjoint systems, for example with a preparation of every qubit, that the faults are
at some of them, and that every system in the register of a faulty location belongs to one of them.
Then a fault can be moved past the other locations of the beginning, and a fault run of the circuit
on registers is, at every basis state of the free places, a combination of fault runs of the given
circuit in which every location is faulty whose systems share a register with a system of a faulty
location.

## Main definitions

* `Kit.KSpec.reach`: the locations of a kind that share a register with the locations of a fault
  path.

## Main statements

* `Kit.block_mem_ops_of_reach`: the operators of the runs through the beginning of the circuit.
* `Kit.KSpec.block_mem_ops_place`: the operators of the runs through the circuit on registers.
* `Kit.KSpec.Apart.eq_zero_of_place`: **if the fault runs of the given circuit on the larger fault
  path give the outcome `o`, so do those of the circuit on registers on the given one.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.5, 15.8.2 and 15.8.3, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip CMCircuit Compile

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-! ### Operators on a set of systems -/

section Supp

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The operators on the systems `D`, as a subspace. -/
abbrev suppOps (Lb : Type) [Fintype Lb] [DecidableEq Lb] (D : Finset B) :
    Submodule ℂ (Matrix (B → Lb) (B → Lb) ℂ) :=
  Subalgebra.toSubmodule (supportedOperators (fun _ : B => Lb) D).toSubalgebra

theorem mem_suppOps {D : Finset B} {N : Matrix (B → Lb) (B → Lb) ℂ} :
    N ∈ suppOps Lb D ↔ Matrix.IsSupportedOn (X := fun _ : B => Lb) N D := Iff.rfl

theorem suppOps_mono {D D' : Finset B} (h : D ⊆ D') : suppOps Lb D ≤ suppOps Lb D' :=
  fun _ hN => Matrix.IsSupportedOn.mono hN h

theorem suppOps_mul_self (D : Finset B) : suppOps Lb D * suppOps Lb D ≤ suppOps Lb D :=
  Submodule.mul_le.2 fun _ h _ h' => Matrix.IsSupportedOn.mul h h'

/-- Operators on disjoint sets of systems can be exchanged. -/
theorem mul_suppOps_comm {D D' : Finset B} (h : Disjoint D' D)
    {W : Submodule ℂ (Matrix (B → Lb) (B → Lb) ℂ)} (hW : W ≤ suppOps Lb D') :
    W * suppOps Lb D = suppOps Lb D * W := by
  have key : ∀ N ∈ W, ∀ K ∈ suppOps Lb D, N * K = K * N := fun N hN K hK =>
    Matrix.IsSupportedOn.commute_of_disjoint (hW hN) hK h
  refine le_antisymm (Submodule.mul_le.2 fun N hN K hK => ?_)
    (Submodule.mul_le.2 fun K hK N hN => ?_)
  · rw [key N hN K hK]
    exact Submodule.mul_mem_mul hK hN
  · rw [← key N hN K hK]
    exact Submodule.mul_mem_mul hN hK

/-- An operator on two sets of systems is a combination of products of operators on them. -/
theorem suppOps_union_le (D D' : Finset B) :
    suppOps Lb (D ∪ D') ≤ suppOps Lb D * suppOps Lb D' := by
  rw [suppOps, supportedOperators_eq_span_piKron]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨N, rfl⟩
  have h : (piKron fun i => if i ∈ D ∪ D' then N i else 1) =
      (piKron fun i => if i ∈ D then N i else 1) *
        piKron fun i => if i ∈ D' then (if i ∈ D then 1 else N i) else 1 := by
    rw [piKron_mul]
    congr 1
    funext i
    by_cases h1 : i ∈ D <;> by_cases h2 : i ∈ D' <;> simp [h1, h2]
  rw [SetLike.mem_coe]
  beta_reduce
  rw [h]
  exact Submodule.mul_mem_mul (Matrix.isSupportedOn_piKron_ite D N)
    (Matrix.isSupportedOn_piKron_ite D' _)

end Supp

/-! ### The runs through locations on disjoint systems -/

section Runs

variable {A : Alphabet Lb} {V Mm I : Type} [Fintype V] [DecidableEq V] (D : LocData A V Mm I)

/-- The operators of a location act on its systems. -/
theorem locSp_map_le (i : I) (F : Prop) (p : A.P (D.sh i)) (v : A.Ov (D.sh i)) :
    (locSp (D.sh i) F p v).map (liftA (D.pos i)).toLinearMap ≤
      suppOps Lb (univ.map (D.pos i)) := by
  rintro _ ⟨N, -, rfl⟩
  exact isSupportedOn_lift (D.pos i) N

open Classical in
/-- **The operators of the runs through the locations of a list outside `G`**, the memory being
updated by all the locations of the list. -/
noncomputable def restOps (G : I → Prop) (v : ∀ i, A.Ov (D.sh i)) :
    List I → Mm → Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)
  | [], _ => 1
  | i :: l, m => restOps G v l (D.upd i m (v i)) * if G i then 1 else
      (locSp (D.sh i) False (D.sel i m) (v i)).map (liftA (D.pos i)).toLinearMap

variable {D} {G : I → Prop}

/-- The operators of the locations outside `G` can be exchanged with operators on other systems. -/
theorem restOps_mul_suppOps (v : ∀ i, A.Ov (D.sh i)) {T : Finset V} :
    ∀ (l : List I) (m : Mm), (∀ i ∈ l, ¬ G i → Disjoint (univ.map (D.pos i)) T) →
      restOps D G v l m * suppOps Lb T = suppOps Lb T * restOps D G v l m
  | [], _, _ => by rw [restOps, one_mul, mul_one]
  | i :: l, m, h => by
    have h1 := restOps_mul_suppOps v l (D.upd i m (v i)) fun j hj =>
      h j (List.mem_cons_of_mem _ hj)
    rw [restOps, mul_assoc]
    by_cases hi : G i
    · rwa [ite_eq_left hi, one_mul, mul_one]
    · rw [ite_eq_right hi, mul_suppOps_comm (h i List.mem_cons_self hi) (locSp_map_le D i _ _ _),
        ← mul_assoc, h1, mul_assoc]

/-- **Operators on the systems of the locations in `G` after the runs through the other locations**
are combinations of runs in which the locations in `G` are faulty, if the locations in `G` have no
system in common with the others. -/
theorem suppOps_mul_restOps_le (v : ∀ i, A.Ov (D.sh i)) :
    ∀ (l : List I) (m : Mm) (T : Finset V), (∀ i ∈ l, ∀ j ∈ l, G i → ¬ G j →
      Disjoint (univ.map (D.pos j)) (univ.map (D.pos i))) →
      (∀ b ∈ T, ∃ i ∈ l, G i ∧ b ∈ univ.map (D.pos i)) →
        suppOps Lb T * restOps D G v l m ≤ D.ops G v l m
  | [], m, T, _, hT => by
    have hT' : T = ∅ := eq_empty_of_forall_notMem fun b hb => by
      obtain ⟨i, hi, -⟩ := hT b hb
      exact absurd hi List.not_mem_nil
    subst hT'
    rw [restOps, mul_one, D.ops_nil]
    intro N hN
    obtain ⟨c, rfl⟩ := Matrix.IsSupportedOn.exists_eq_smul_one_of_empty (mem_suppOps.1 hN)
    exact Submodule.smul_mem _ c (Submodule.one_le.1 le_rfl)
  | i :: l, m, T, h, hT => by
    have hl : ∀ i ∈ l, ∀ j ∈ l, G i → ¬ G j →
        Disjoint (univ.map (D.pos j)) (univ.map (D.pos i)) := fun i hi j hj =>
      h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
    rw [restOps, D.ops_cons]
    by_cases hi : G i
    · have hd : ∀ j ∈ l, ¬ G j → Disjoint (univ.map (D.pos j)) (univ.map (D.pos i)) :=
        fun j hj => h i List.mem_cons_self j (List.mem_cons_of_mem _ hj) hi
      have h1 := suppOps_mul_restOps_le v l (D.upd i m (v i)) (T \ univ.map (D.pos i)) hl
        fun b hb => by
          obtain ⟨j, hj, hj', hb'⟩ := hT b (mem_sdiff.1 hb).1
          rcases List.mem_cons.1 hj with rfl | hj
          · exact absurd hb' (mem_sdiff.1 hb).2
          · exact ⟨j, hj, hj', hb'⟩
      have h2 : suppOps Lb (univ.map (D.pos i)) ≤
          (locSp (D.sh i) (G i) (D.sel i m) (v i)).map (liftA (D.pos i)).toLinearMap :=
        fun N hN => (mem_locSp_map_iff_of_fault (D.pos i) hi _ _ N).2 hN
      rw [ite_eq_left hi, mul_one]
      calc suppOps Lb T * restOps D G v l (D.upd i m (v i))
          ≤ suppOps Lb (T \ univ.map (D.pos i)) * suppOps Lb (univ.map (D.pos i)) *
              restOps D G v l (D.upd i m (v i)) :=
            mul_le_mul_left ((suppOps_mono (by rw [sdiff_union_self_eq_union]
                                               exact subset_union_left)).trans
              (suppOps_union_le _ _)) _
        _ = suppOps Lb (T \ univ.map (D.pos i)) * restOps D G v l (D.upd i m (v i)) *
              suppOps Lb (univ.map (D.pos i)) := by
            rw [mul_assoc, ← restOps_mul_suppOps v l _ hd, mul_assoc]
        _ ≤ _ := mul_le_mul' h1 h2
    · rw [ite_eq_right hi, ← mul_assoc]
      refine mul_le_mul' (suppOps_mul_restOps_le v l (D.upd i m (v i)) T hl fun b hb => ?_)
        (Submodule.map_mono (locSp_mono False.elim _ _))
      obtain ⟨j, hj, hj', hb'⟩ := hT b hb
      rcases List.mem_cons.1 hj with rfl | hj
      · exact absurd hj' hi
      · exact ⟨j, hj, hj', hb'⟩

end Runs

/-! ### Circuits on registers -/

section Place

omit [Fintype Lb] [DecidableEq Lb] in
/-- The blocks of a product of operators. -/
theorem block_mul {L L' U : Type} [Fintype L] [Fintype L'] [Fintype U] (φ : L' ≃ L × U)
    (N N' : Matrix L' L' ℂ) (z z' : U) :
    block φ (N * N') z z' = ∑ z'', block φ N z z'' * block φ N' z'' z' := by
  ext x y
  rw [Matrix.sum_apply]
  simp only [block, submatrix_apply, Matrix.mul_apply]
  rw [← φ.symm.sum_comp, Fintype.sum_prod_type_right]

variable [Inhabited Lb] {A : Alphabet Lb} {lam : Type} [Fintype lam] [DecidableEq lam]
  {B V : Type} [Fintype B] [DecidableEq B] [Fintype V] [DecidableEq V] {M : Type} {n : ℕ}

/-- **The blocks of the operators of the runs through locations on registers**: operators on the
systems `T` reached by the faults, after the locations outside `G`. -/
theorem block_mem_suppOps_mul_restOps (P : Prog A B M n) (e : B ↪ V × lam)
    {F G : Fin (n + 2) → Prop} {T : Finset B} (v : ∀ i, A.Ov (P.sh i)) :
    ∀ (l : List (Fin (n + 2))) (m : M), (∀ i ∈ l, F i → G i) → (∀ i ∈ l, G i → P.blk i ⊆ T) →
      (∀ i ∈ l, ¬ G i → Disjoint (P.blk i) T) →
      (∀ i ∈ l, F i → ∀ b, (e b).1 ∈ (P.place e).blk i → b ∈ T) →
      ∀ N ∈ (P.place e).data.ops F v l m, ∀ z z',
        block (splitAt e Lb) N z z' ∈ suppOps Lb T * restOps P.data G v l m
  | [], m, _, _, _, _, N, hN, z, z' => by
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp (show N ∈ (1 : Submodule ℂ _) from hN)
    have h1 : block (splitAt e Lb) (algebraMap ℂ (Matrix (V → lam → Lb) (V → lam → Lb) ℂ) c) z z' =
        (if z = z' then c else 0) • (1 : Matrix (B → Lb) (B → Lb) ℂ) := by
      ext x y
      simp only [block, submatrix_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply,
        Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      by_cases hz : z = z' <;> by_cases hx : x = y <;> simp [hz, hx]
    rw [h1, show restOps P.data G v [] m = 1 from rfl, mul_one]
    exact Submodule.smul_mem _ _ (one_mem (supportedOperators (fun _ : B => Lb) T))
  | i :: l, m, hFG, hG, hG', hT, N, hN, z, z' => by
    have key : ∀ N₁ ∈ (P.place e).data.ops F v l (P.upd i m (v i)),
        ∀ N₂ ∈ (locSp (A := A.reg lam) ((P.place e).sh i) (F i) ((P.place e).sel i m) (v i)).map
          (liftA ((P.place e).pos i)).toLinearMap, ∀ z z',
        block (splitAt e Lb) (N₁ * N₂) z z' ∈ suppOps Lb T * restOps P.data G v (i :: l) m := by
      classical
      intro N₁ hN₁ N₂ hN₂ z z'
      have ih := block_mem_suppOps_mul_restOps P e v l (P.upd i m (v i))
        (fun j hj => hFG j (List.mem_cons_of_mem _ hj))
        (fun j hj => hG j (List.mem_cons_of_mem _ hj))
        (fun j hj => hG' j (List.mem_cons_of_mem _ hj))
        (fun j hj => hT j (List.mem_cons_of_mem _ hj)) N₁ hN₁
      have hc : restOps P.data G v (i :: l) m = restOps P.data G v l (P.upd i m (v i)) *
        if G i then 1 else (locSp (P.sh i) False (P.sel i m) (v i)).map
          (liftA (P.pos i)).toLinearMap := rfl
      rw [block_mul, hc]
      refine Submodule.sum_mem _ fun z'' _ => ?_
      by_cases hi : G i
      · have h2 : block (splitAt e Lb) N₂ z'' z' ∈ suppOps Lb T := by
          by_cases hF : F i
          · have h1 := (mem_locSp_map_iff_of_fault (A := A.reg lam) ((P.place e).pos i) hF _ _
              N₂).1 hN₂
            have h3 := isSupportedOn_splitAt e
              (S := univ.filter fun b => (e b).1 ∈ (P.place e).blk i)
              (fun b => mem_filter.trans (and_iff_right (mem_univ b))) h1 z'' z'
            exact Matrix.IsSupportedOn.mono h3 fun b hb => hT i List.mem_cons_self hF b
              (mem_filter.1 hb).2
          · have h1 := block_mem_locSp P e (F := F i) (fun h => absurd h hF) m (v i) hN₂ z'' z'
            exact suppOps_mono (hG i List.mem_cons_self hi) (locSp_map_le P.data i _ _ _ h1)
        have h4 := Submodule.mul_mem_mul (ih z z'') h2
        rw [mul_assoc, restOps_mul_suppOps (D := P.data) v l _
          fun j hj => hG' j (List.mem_cons_of_mem _ hj), ← mul_assoc] at h4
        rw [ite_eq_left hi, mul_one]
        exact mul_le_mul_left (suppOps_mul_self T) _ h4
      · have h1 := block_mem_locSp P e (F := F i)
          (fun h => absurd (hFG i List.mem_cons_self h) hi) m (v i) hN₂ z'' z'
        rw [ite_eq_right hi, ← mul_assoc]
        exact Submodule.mul_mem_mul (ih z z'') (Submodule.map_mono
          (locSp_mono (fun h => hi (hFG i List.mem_cons_self h)) _ _) h1)
    refine Submodule.mul_induction_on ((LocData.ops_cons (P.place e).data F v i l m).le hN)
      (fun N₁ hN₁ N₂ hN₂ => key N₁ hN₁ N₂ hN₂ z z') fun N₁ N₂ h₁ h₂ => ?_
    exact Submodule.add_mem _ h₁ h₂

/-- **The blocks of the operators of the runs through locations on registers are combinations of
runs through the given locations**, with faults at the locations `G`, if every system reached by a
fault belongs to a location in `G`, every location in `G` acts on such systems only, and the other
locations act on no such system. -/
theorem block_mem_ops_of_reach (P : Prog A B M n) (e : B ↪ V × lam)
    {F G : Fin (n + 2) → Prop} {T : Finset B} (v : ∀ i, A.Ov (P.sh i)) (l : List (Fin (n + 2)))
    (m : M) (hFG : ∀ i ∈ l, F i → G i) (hG : ∀ i ∈ l, G i → P.blk i ⊆ T)
    (hG' : ∀ i ∈ l, ¬ G i → Disjoint (P.blk i) T)
    (hT : ∀ i ∈ l, F i → ∀ b, (e b).1 ∈ (P.place e).blk i → b ∈ T)
    (hT' : ∀ b ∈ T, ∃ i ∈ l, G i ∧ b ∈ P.blk i) {N : Matrix (V → lam → Lb) (V → lam → Lb) ℂ}
    (hN : N ∈ (P.place e).data.ops F v l m) (z z' : Free e → Lb) :
    block (splitAt e Lb) N z z' ∈ P.data.ops G v l m :=
  suppOps_mul_restOps_le (D := P.data) v l m T
    (fun i hi j hj hGi hGj => (hG' j hj hGj).mono_right (hG i hi hGi)) hT'
    (block_mem_suppOps_mul_restOps P e v l m hFG hG hG' hT N hN z z')

namespace KSpec

variable {Out : Type} (s : KSpec A Out) (e : s.B ↪ V × lam) (fr : A.Sh → Bool)

open Classical in
/-- **The fragile locations that share a register with a location of the fault path `Φ`.** -/
noncomputable def reach (Φ : Finset (Fin (s.n + 2))) : Finset (Fin (s.n + 2)) :=
  univ.filter fun j => fr (s.circ.prog.sh j) = true ∧
    ∃ i ∈ Φ, ∃ b ∈ s.circ.prog.blk j, ∃ b' ∈ s.circ.prog.blk i, (e b).1 = (e b').1

variable {s e fr} {Φ Φ' : Finset (Fin (s.n + 2))}

/-- **The blocks of the runs through the circuit on registers** are combinations of runs through the
given circuit with the fault path `Φ'`, if the locations before the position `a` act on disjoint
systems, `Φ'` contains `Φ` and lies before `a`, and the systems of the locations in `Φ'` are the
systems in the registers of the locations in `Φ`. -/
theorem block_mem_ops_place {a : ℕ} (ha : ∀ i ∈ Φ', i.val < a)
    (hd : ∀ i j : Fin (s.n + 2), i.val < a → j.val < a → i ≠ j →
      Disjoint (s.circ.prog.blk i) (s.circ.prog.blk j)) (hΦ : Φ ⊆ Φ')
    (h1 : ∀ i ∈ Φ, ∀ b, (e b).1 ∈ (s.place e).circ.prog.blk i → ∃ j ∈ Φ', b ∈ s.circ.prog.blk j)
    (h2 : ∀ j ∈ Φ', ∀ b ∈ s.circ.prog.blk j, ∃ i ∈ Φ, (e b).1 ∈ (s.place e).circ.prog.blk i)
    (v : ∀ i, A.Ov (s.circ.prog.sh i)) (m : s.M) {N : Matrix (V → lam → Lb) (V → lam → Lb) ℂ}
    (hN : N ∈ (s.circ.prog.place e).data.ops (· ∈ Φ) v (List.finRange (s.n + 2)) m)
    (z z' : Free e → Lb) : block (splitAt e Lb) N z z' ∈
      s.circ.prog.data.ops (· ∈ Φ') v (List.finRange (s.n + 2)) m := by
  classical
  have ht : ∀ i ∈ (List.finRange (s.n + 2)).take a, i.val < a := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.1 hi
    simp only [List.getElem_finRange, Fin.val_cast]
    omega
  have ht' : ∀ i : Fin (s.n + 2), i.val < a → i ∈ (List.finRange (s.n + 2)).take a := fun i hi =>
    List.mem_take_iff_getElem.2 ⟨i, by simp; omega, by simp⟩
  have hr : ∀ i ∈ (List.finRange (s.n + 2)).drop a, ¬ i.val < a := fun i hi => by
    obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.1 hi
    simp
  set T : Finset s.B := univ.filter fun b => ∃ i ∈ Φ, (e b).1 ∈ (s.place e).circ.prog.blk i
    with hT
  have hN' : N ∈ (s.circ.prog.place e).data.ops (· ∈ Φ) v
      ((List.finRange (s.n + 2)).take a ++ (List.finRange (s.n + 2)).drop a) m := by
    rw [List.take_append_drop]
    exact hN
  rw [← List.take_append_drop a (List.finRange (s.n + 2))]
  refine (LocData.ops_append s.circ.prog.data (· ∈ Φ') v _ _ _).ge ?_
  refine Submodule.mul_induction_on ((LocData.ops_append _ _ _ _ _ _).le hN')
    (fun N₁ hN₁ N₂ hN₂ => ?_) fun N₁ N₂ h₁ h₂ => Submodule.add_mem _ h₁ h₂
  rw [block_mul]
  refine Submodule.sum_mem _ fun z'' _ => Submodule.mul_mem_mul
    (block_mem_ops_of_reach s.circ.prog e (T := ∅) _ _ _
      (fun i hi h => absurd (ha i (hΦ h)) (hr i hi)) (fun i hi h => absurd (ha i h) (hr i hi))
      (fun i _ _ => disjoint_empty_right _) (fun i hi h => absurd (ha i (hΦ h)) (hr i hi))
      (fun b hb => absurd hb (notMem_empty b)) hN₁ z z'')
    (block_mem_ops_of_reach s.circ.prog e (T := T) _ _ _ (fun i _ h => hΦ h)
      (fun i _ h b hb => mem_filter.2 ⟨mem_univ b, h2 i h b hb⟩) (fun i hi h => ?_)
      (fun i _ h b hb => mem_filter.2 ⟨mem_univ b, i, h, hb⟩) (fun b hb => ?_) hN₂ z'' z')
  · refine disjoint_left.2 fun b hb hbT => ?_
    obtain ⟨i', hi', hb'⟩ := (mem_filter.1 hbT).2
    obtain ⟨j, hj, hbj⟩ := h1 i' hi' b hb'
    exact disjoint_left.1 (hd i j (ht i hi) (ha j hj) fun h' => h (h' ▸ hj)) hb hbj
  · obtain ⟨i', hi', hb'⟩ := (mem_filter.1 hb).2
    obtain ⟨j, hj, hbj⟩ := h1 i' hi' b hb'
    exact ⟨j, ht' j (ha j hj), hj, hbj⟩

/-- **The fault runs of the circuit on registers at a basis state of the free places** are
combinations of fault runs of the given circuit with the fault path `Φ'`, under the hypotheses of
`Kit.KSpec.block_mem_ops_place`. -/
theorem slice_mem_runSpan_of_reach {a : ℕ} (ha : ∀ i ∈ Φ', i.val < a)
    (hd : ∀ i j : Fin (s.n + 2), i.val < a → j.val < a → i ≠ j →
      Disjoint (s.circ.prog.blk i) (s.circ.prog.blk j)) (hΦ : Φ ⊆ Φ')
    (h1 : ∀ i ∈ Φ, ∀ b, (e b).1 ∈ (s.place e).circ.prog.blk i → ∃ j ∈ Φ', b ∈ s.circ.prog.blk j)
    (h2 : ∀ j ∈ Φ', ∀ b ∈ s.circ.prog.blk j, ∃ i ∈ Φ, (e b).1 ∈ (s.place e).circ.prog.blk i)
    {ψ : (s.B → Lb) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {ξ : (s.place e).circ.Rec × (V → lam → Lb) → ℂ}
    (hξ : ξ ∈ ((s.place e).circ.withInput (placeInput e ψ) (placeInput_norm e hψ)).runSpan Φ)
    (z : Free e → Lb) : (fun q : s.circ.Rec × (s.B → Lb) =>
      ξ (q.1, (splitAt e Lb).symm (q.2, z))) ∈ (s.circ.withInput ψ hψ).runSpan Φ' := by
  intro o
  obtain ⟨N, hN, hNe⟩ := hξ o
  refine ⟨block (splitAt e Lb) N z fun _ => default,
    block_mem_ops_place ha hd hΦ h1 h2 _ _ hN _ _, ?_⟩
  have h3 : slice (splitAt e Lb) z (N *ᵥ placeInput e ψ) =
      fun x => ξ (o, (splitAt e Lb).symm (x, z)) := congrArg (slice (splitAt e Lb) z) hNe
  refine Eq.trans ?_ h3
  have h4 : ∀ z', slice (splitAt e Lb) z' (placeInput e ψ) =
      if z' = fun _ => default then ψ else 0 := fun z' => funext fun x => by
    change ψ (splitAt e Lb ((splitAt e Lb).symm (x, z'))).1 *
      (if (splitAt e Lb ((splitAt e Lb).symm (x, z'))).2 = fun _ => default then 1 else 0) = _
    rw [Equiv.apply_symm_apply]
    split_ifs <;> simp
  refine Eq.trans ?_ (slice_mulVec (splitAt e Lb) z N (placeInput e ψ)).symm
  rw [sum_eq_single (fun _ => default) (fun z' _ hz' => by
    rw [h4, ite_eq_right hz', mulVec_zero]) fun h => absurd (mem_univ _) h, h4, ite_eq_left rfl]
  rfl

/-- **If the fault runs on `Φ'` give the outcome `o`, so do the fault runs on `Φ` of the circuit on
registers**, under the hypotheses of `Kit.KSpec.slice_mem_runSpan_of_reach`. -/
theorem eq_zero_of_place_of_reach {a : ℕ} (ha : ∀ i ∈ Φ', i.val < a)
    (hd : ∀ i j : Fin (s.n + 2), i.val < a → j.val < a → i ≠ j →
      Disjoint (s.circ.prog.blk i) (s.circ.prog.blk j)) (hΦ : Φ ⊆ Φ')
    (h1 : ∀ i ∈ Φ, ∀ b, (e b).1 ∈ (s.place e).circ.prog.blk i → ∃ j ∈ Φ', b ∈ s.circ.prog.blk j)
    (h2 : ∀ j ∈ Φ', ∀ b ∈ s.circ.prog.blk j, ∃ i ∈ Φ, (e b).1 ∈ (s.place e).circ.prog.blk i)
    {ψ : (s.B → Lb) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {o : Out}
    (hG : ∀ ξ ∈ (s.circ.withInput ψ hψ).runSpan Φ', ∀ p, s.circ.readR p ≠ o → ξ p = 0)
    {ξ : (s.place e).circ.Rec × (V → lam → Lb) → ℂ}
    (hξ : ξ ∈ ((s.place e).circ.withInput (placeInput e ψ) (placeInput_norm e hψ)).runSpan Φ)
    (p : (s.place e).circ.Rec × (V → lam → Lb)) (hp : (s.place e).circ.readR p ≠ o) :
    ξ p = 0 := by
  have h3 := hG _ (slice_mem_runSpan_of_reach ha hd hΦ h1 h2 hψ hξ (splitAt e Lb p.2).2)
    (p.1, (splitAt e Lb p.2).1) hp
  change ξ (p.1, (splitAt e Lb).symm (splitAt e Lb p.2)) = 0 at h3
  rwa [Equiv.symm_apply_apply] at h3

/-- **The locations that share a register with the faults**: they contain the faults, are among the
first `a` locations, and their systems are the systems in the registers of the faults, if the
fragile locations have one system each, apart from the other systems. -/
theorem Apart.reach_spec {m a : ℕ} (he : s.Apart e fr m)
    (ha : ∀ i, fr (s.circ.prog.sh i) = true → i.val < a)
    (hw : ∀ i, fr (s.circ.prog.sh i) = true → ∃ b, s.circ.prog.blk i = {b})
    (hΦ : ∀ i ∈ Φ, fr (s.circ.prog.sh i) = true) :
    (∀ i ∈ s.reach e fr Φ, i.val < a) ∧ Φ ⊆ s.reach e fr Φ ∧
      (∀ i ∈ Φ, ∀ b, (e b).1 ∈ (s.place e).circ.prog.blk i →
        ∃ j ∈ s.reach e fr Φ, b ∈ s.circ.prog.blk j) ∧
      ∀ j ∈ s.reach e fr Φ, ∀ b ∈ s.circ.prog.blk j,
        ∃ i ∈ Φ, (e b).1 ∈ (s.place e).circ.prog.blk i := by
  refine ⟨fun i hi => ha i (mem_filter.1 hi).2.1, fun i hi => ?_, fun i hi b hb => ?_,
    fun j hj b hb => ?_⟩
  · obtain ⟨b, hb⟩ := hw i (hΦ i hi)
    have hb' : b ∈ s.circ.prog.blk i := hb ▸ mem_singleton_self b
    exact mem_filter.2 ⟨mem_univ i, hΦ i hi, i, hi, b, hb', b, hb', rfl⟩
  · obtain ⟨b', hb', h⟩ := (mem_blk_place_iff s e).1 hb
    obtain ⟨j, hj, hbj⟩ := (he i (hΦ i hi) b' hb').2 b h.symm
    exact ⟨j, mem_filter.2 ⟨mem_univ j, hj, i, hi, b, hbj, b', hb', h.symm⟩, hbj⟩
  · obtain ⟨-, hj', i, hi, b₁, hb₁, b', hb', h⟩ := mem_filter.1 hj
    obtain ⟨w, hw'⟩ := hw j hj'
    rw [hw', mem_singleton] at hb hb₁
    subst hb hb₁
    exact ⟨i, hi, (mem_blk_place_iff s e).2 ⟨b', hb', h.symm⟩⟩

/-- **Fault runs with faults at fragile locations of one system each whose systems share registers**
(Gottesman, Sections 13.5 and 15.8.3): if the fragile locations are among the first `a` locations,
these act on disjoint systems, and the systems of the fragile locations are apart from the other
systems, the fault runs of the circuit on registers on a path `Φ` of fragile locations give the
outcome `o` as soon as the fault runs of the given circuit on the path `Kit.KSpec.reach` do. -/
theorem Apart.eq_zero_of_place {m a : ℕ} (he : s.Apart e fr m)
    (ha : ∀ i, fr (s.circ.prog.sh i) = true → i.val < a)
    (hw : ∀ i, fr (s.circ.prog.sh i) = true → ∃ b, s.circ.prog.blk i = {b})
    (hd : ∀ i j : Fin (s.n + 2), i.val < a → j.val < a → i ≠ j →
      Disjoint (s.circ.prog.blk i) (s.circ.prog.blk j))
    (hΦ : ∀ i ∈ Φ, fr (s.circ.prog.sh i) = true) {ψ : (s.B → Lb) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    {o : Out} (hG : ∀ ξ ∈ (s.circ.withInput ψ hψ).runSpan (s.reach e fr Φ), ∀ p,
      s.circ.readR p ≠ o → ξ p = 0)
    {ξ : (s.place e).circ.Rec × (V → lam → Lb) → ℂ}
    (hξ : ξ ∈ ((s.place e).circ.withInput (placeInput e ψ) (placeInput_norm e hψ)).runSpan Φ)
    (p : (s.place e).circ.Rec × (V → lam → Lb)) (hp : (s.place e).circ.readR p ≠ o) :
    ξ p = 0 := by
  have h := he.reach_spec ha hw hΦ
  exact eq_zero_of_place_of_reach h.1 hd h.2.1 h.2.2.1 h.2.2.2 hψ hG hξ p hp

end KSpec

end Place

end Kit

end HilbertMB
