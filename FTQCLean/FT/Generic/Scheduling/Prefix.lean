/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Cut
import FTQCLean.FT.Generic.CoherentNoise.Pure
import FTQCLean.FT.Generic.CoherentNoise.RegisterShare

/-!
# A circuit after fixed locations

Gottesman, Theorem 15.5 with Section 15.8.3. A simulation that starts in the state `|0…0⟩` of the
physical systems begins with locations that prepare its logical input. Here a circuit `s` over an
alphabet of gates is run after `a` locations with fixed parameters whose outcomes are not used
(`Kit.KSpec.after`), and an operator `U` is inserted between two of these locations.

Let the locations between the positions `N` and `k` map every state to a multiple of one state `ψ₀`,
and let the locations between `k` and `a` be multiples of the identity, if none of them is faulty.
Then the fault runs with `U` before the location `k` are fault runs of `s` from the input `U ψ₀`,
for the circuits placed on registers (`Kit.KSpec.place`) at every basis state of the free places.
The initial state is arbitrary.

## Main definitions

* `Kit.KSpec.mix`: a circuit with fixed locations between its own.
* `Kit.LocData.before`, `Kit.KSpec.after`: the circuit after fixed locations.
* `Kit.KSpec.tail`: the part of a fault path in the given circuit.

## Main statements

* `Kit.KSpec.slice_mem_of_cutSpan`: **the fault runs with an operator after the preparation of the
  input are fault runs of the circuit from the state after the operator.**
* `Kit.KSpec.cutSpan_eq_zero`, `Kit.KSpec.Apart.eq_zero_of_cutSpan`: they vanish if this state is
  zero, and give the outcome `o` if the circuit gives the outcome `o` on this state.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 10.1, Sections 13.5 and 15.8.3, Theorem 15.5, eqs. (15.59), (15.60).
-/

open Finset Matrix

namespace HilbertMB

namespace Kit

open HilbertStrip CMCircuit Compile

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}

/-! ### Fixed locations before others -/

namespace LocData

/-- **The locations `D` and the locations `q`** with fixed parameters, whose outcomes are not
used. -/
def before {V Mm I J : Type} (D : LocData A V Mm I)
    (q : J → Σ σ : A.Sh, (Fin (A.ar σ) ↪ V) × A.P σ) : LocData A V Mm (J ⊕ I) where
  sh := Sum.elim (fun j => (q j).1) D.sh
  pos := Sum.rec (fun j => (q j).2.1) D.pos
  sel := Sum.rec (fun j _ => (q j).2.2) D.sel
  upd := Sum.rec (fun _ m _ => m) D.upd

/-- Locations on registers, the system `b` being the place `e b`. -/
noncomputable def place [Nonempty Lb] {V V' lam Mm I : Type} [Fintype V] [DecidableEq V]
    [Fintype V'] [DecidableEq V'] [Fintype lam] [DecidableEq lam] (D : LocData A V' Mm I)
    (e : V' ↪ V × lam) : LocData (A.reg lam) V Mm I where
  sh i := ⟨D.sh i, #(regSet (Equiv.refl _) ((D.pos i).trans e)),
    regEmb (Equiv.refl _) ((D.pos i).trans e)⟩
  pos i := regPos (Equiv.refl _) ((D.pos i).trans e)
  sel := D.sel
  upd := D.upd

variable {V Mm I : Type} (D : LocData A V Mm I)

/-- Locations whose outcomes are not used do not change the memory. -/
theorem memL_eq_self (v : ∀ i, A.Ov (D.sh i)) : ∀ (l : List I) (m : Mm),
    (∀ i ∈ l, ∀ m o, D.upd i m o = m) → D.memL v l m = m
  | [], _, _ => rfl
  | i :: l, m, h => by
    change D.memL v l (D.upd i m (v i)) = m
    rw [h i List.mem_cons_self, memL_eq_self v l m fun j hj => h j (List.mem_cons_of_mem _ hj)]

theorem memL_of_append (v : ∀ i, A.Ov (D.sh i)) {l l₁ l₂ : List I} (h : l₁ ++ l₂ = l) (m : Mm) :
    D.memL v l m = D.memL v l₂ (D.memL v l₁ m) := by
  rw [← h, memL_append]

variable [Fintype V] [DecidableEq V]

theorem ops_of_append (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) {l l₁ l₂ : List I}
    (h : l₁ ++ l₂ = l) (m : Mm) :
    D.ops F v l m = D.ops F v l₂ (D.memL v l₁ m) * D.ops F v l₁ m := by
  rw [← h, ops_append]

/-- The runs through a list depend only on the faults in the list. -/
theorem ops_congr_fault {F G : I → Prop} (v : ∀ i, A.Ov (D.sh i)) : ∀ (l : List I) (m : Mm),
    (∀ i ∈ l, F i ↔ G i) → D.ops F v l m = D.ops G v l m
  | [], _, _ => rfl
  | i :: l, m, h => by
    rw [ops_cons, ops_cons, ops_congr_fault v l _ fun j hj => h j (List.mem_cons_of_mem _ hj),
      propext (h i List.mem_cons_self)]

/-- Locations that perform multiples of the identity do nothing. -/
theorem ops_le_one (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) : ∀ (l : List I) (m : Mm),
    (∀ i ∈ l, ∀ m, (locSp (D.sh i) (F i) (D.sel i m) (v i)).map
      (liftA (D.pos i)).toLinearMap ≤ (1 : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ))) →
      D.ops F v l m ≤ 1
  | [], _, _ => le_rfl
  | i :: l, m, h => by
    rw [ops_cons]
    exact (mul_le_mul' (ops_le_one F v l _ fun j hj => h j (List.mem_cons_of_mem _ hj))
      (h i List.mem_cons_self m)).trans_eq (one_mul 1)

/-- If the first location on every system is not faulty, no operator is absorbed. -/
theorem jn_le_one {F : I → Prop} {l : List I} (h : ∀ b, ¬ D.Hits F l b) :
    (D.jn F l : Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)) ≤ 1 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain rfl : f = fun _ => 1 := funext fun b => by_contra fun hb => h b (hf b hb)
  rw [piKron_one]
  exact Submodule.one_le.1 le_rfl

end LocData

/-! ### Vectors with given slices -/

section Slices

variable {L L' U : Type} (φ : L' ≃ L × U)

theorem slice_split (f : L' → ℂ) (y : L') : slice φ (φ y).2 f (φ y).1 = f y :=
  congrArg f (φ.symm_apply_apply y)

/-- The vectors of two registers whose slices lie in `W`. -/
def sliceSub (W : Submodule ℂ (L → ℂ)) : Submodule ℂ (L' → ℂ) :=
  ⨅ z, W.comap (slice φ z)

theorem mem_sliceSub {W : Submodule ℂ (L → ℂ)} {y : L' → ℂ} :
    y ∈ sliceSub φ W ↔ ∀ z, slice φ z y ∈ W := by
  simp [sliceSub]

theorem sliceSub_mono {W W' : Submodule ℂ (L → ℂ)} (h : W ≤ W') :
    sliceSub φ W ≤ sliceSub φ W' := fun _ hy =>
  (mem_sliceSub φ).2 fun z => h ((mem_sliceSub φ).1 hy z)

/-- The slices after operators whose blocks lie in `S'`. -/
theorem act_sliceSub_le [Fintype L] [Fintype L'] [Finite U] {S : Submodule ℂ (Matrix L' L' ℂ)}
    {S' : Submodule ℂ (Matrix L L ℂ)} (h : ∀ N ∈ S, ∀ z z', block φ N z z' ∈ S')
    (W : Submodule ℂ (L → ℂ)) : act S (sliceSub φ W) ≤ sliceSub φ (act S' W) := by
  have := Fintype.ofFinite U
  refine act_le.2 fun N hN y hy => (mem_sliceSub φ).2 fun z => ?_
  rw [slice_mulVec]
  exact Submodule.sum_mem _ fun z' _ => mem_act (h N hN z z') ((mem_sliceSub φ).1 hy z')

end Slices

theorem act_mul_le {X : Type} [Fintype X] [DecidableEq X] {S T : Submodule ℂ (Matrix X X ℂ)}
    {V W J : Submodule ℂ (X → ℂ)} (h₁ : act T V ≤ W) (h₂ : act S W ≤ J) : act (S * T) V ≤ J :=
  (act_act S T V).ge.trans ((act_mono le_rfl h₁).trans h₂)

theorem act_one {X : Type} [Fintype X] [DecidableEq X] (V : Submodule ℂ (X → ℂ)) :
    act (1 : Submodule ℂ (Matrix X X ℂ)) V = V := by
  refine le_antisymm (act_le.2 fun N hN x hx => ?_) fun x hx => ?_
  · obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hN
    rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
    exact Submodule.smul_mem _ c hx
  · exact one_mulVec x ▸ mem_act (Submodule.one_le.1 le_rfl) hx

/-- A program whose locations all preserve a subspace preserves it. -/
theorem LocData.act_ops_le {V Mm I : Type} [Fintype V] [DecidableEq V] (D : LocData A V Mm I)
    {F : I → Prop} {v : ∀ i, A.Ov (D.sh i)} {E : Submodule ℂ ((V → Lb) → ℂ)} :
    ∀ (l : List I) (m : Mm), (∀ i ∈ l, ∀ m, act ((locSp (D.sh i) (F i) (D.sel i m) (v i)).map
      (liftA (D.pos i)).toLinearMap) E ≤ E) → act (D.ops F v l m) E ≤ E
  | [], _, _ => (act_one E).le
  | i :: l, m, h => act_mul_le (h i List.mem_cons_self m)
      (act_ops_le D l _ fun j hj => h j (List.mem_cons_of_mem _ hj))

/-! ### The circuit -/

namespace KSpec

variable {Out : Type}

/-- The locations of a circuit after `a` others. -/
def locE (a n : ℕ) : Fin (a + n + 2) ≃ Fin a ⊕ Fin (n + 2) :=
  (finCongr (Nat.add_assoc a n 2)).trans finSumFinEquiv.symm

theorem val_locE_symm_inr {a n : ℕ} (i : Fin (n + 2)) :
    ((locE a n).symm (.inr i)).val = a + i.val := rfl

theorem val_locE_symm_inl {a n : ℕ} (j : Fin a) :
    ((locE a n).symm (.inl j)).val = j.val := rfl

theorem exists_locE_eq_inl {a n : ℕ} {i : Fin (a + n + 2)} (h : i.val < a) :
    locE a n i = .inl ⟨i.val, h⟩ := by
  rw [← Equiv.eq_symm_apply]
  exact Fin.ext rfl

theorem map_locE_drop (a n : ℕ) :
    ((List.finRange (a + n + 2)).drop a).map (locE a n) = (List.finRange (n + 2)).map .inr := by
  have h : (List.finRange (a + n + 2)).drop a =
      (List.finRange (n + 2)).map fun i => (locE a n).symm (.inr i) := by
    refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => Fin.ext ?_
    simp [val_locE_symm_inr]
  rw [h, List.map_map]
  exact List.map_congr_left fun i _ => (locE a n).apply_symm_apply _

/-- **The circuit `s` with the fixed locations `q`**, in the order `E`. -/
def mix (s : KSpec A Out) {J : Type} (q : J → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ) {n' : ℕ}
    (E : Fin (n' + 2) ≃ J ⊕ Fin (s.n + 2)) : KSpec A Out where
  n := n'
  B := s.B
  M := s.M
  circ :=
    { prog :=
        { sh := fun i => (s.circ.prog.data.before q).sh (E i)
          pos := fun i => (s.circ.prog.data.before q).pos (E i)
          sel := fun i => (s.circ.prog.data.before q).sel (E i)
          upd := fun i => (s.circ.prog.data.before q).upd (E i) }
      input := s.circ.input
      input_norm := s.circ.input_norm
      m0 := s.circ.m0
      read := s.circ.read }

/-- **The circuit `s` after the fixed locations `q`.** -/
def after (s : KSpec A Out) {a : ℕ} (q : Fin a → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ) :
    KSpec A Out :=
  s.mix q (locE a s.n)

/-- **The part of a fault path in the given circuit.** -/
def tail {a n : ℕ} (Φ : Finset (Fin (a + n + 2))) : Finset (Fin (n + 2)) :=
  univ.filter fun i => (locE a n).symm (.inr i) ∈ Φ

theorem mem_tail {a n : ℕ} {Φ : Finset (Fin (a + n + 2))} {i : Fin (n + 2)} :
    i ∈ tail Φ ↔ (locE a n).symm (.inr i) ∈ Φ := by
  simp [tail]

variable {s : KSpec A Out} {a : ℕ} {q : Fin a → Σ σ : A.Sh, (Fin (A.ar σ) ↪ s.B) × A.P σ}

theorem upd_after {i : Fin ((s.after q).n + 2)} (h : i.val < a) (m : s.M)
    (o : A.Ov ((s.after q).circ.prog.sh i)) : (s.after q).circ.prog.upd i m o = m := by
  have key : ∀ (x : Fin a ⊕ Fin (s.n + 2)) (j : Fin a), x = .inl j →
      ∀ o, (s.circ.prog.data.before q).upd x m o = m := by
    rintro _ j rfl _
    rfl
  exact key _ _ (exists_locE_eq_inl h) o

theorem memL_after (v : ∀ i, A.Ov ((s.after q).circ.prog.sh i)) (m : s.M) :
    (s.after q).circ.prog.data.memL v ((List.finRange (a + s.n + 2)).take a) m = m :=
  LocData.memL_eq_self _ _ _ _ fun _ hi => upd_after (mem_take_finRange.1 hi)

variable [Inhabited Lb] {lam V : Type} [Fintype lam] [DecidableEq lam] [Fintype V] [DecidableEq V]
  {e : s.B ↪ V × lam}

/-- **The fault runs with an operator after the preparation of the input** (Gottesman, eqs.
(15.59), (15.60)). Let the locations of the prefix `q` between the positions `N` and `k` map every
state to a multiple of `ψ₀`, and let the locations between `k` and `a` be multiples of the identity,
if none of them is faulty. Let the first location on every register be before `N`, and the first
location from `k` on before `a`. For a fault path `Φ` without faults between `N` and `a` let the
blocks of the fault runs of the circuit on registers from the position `a` on lie in `S'`. Then the
fault runs with an operator `U` before the location `k`, from an arbitrary initial state, at every
basis state of the free places, are vectors obtained from `U ψ₀` with the operators `S'`. -/
theorem slice_mem_of_cutSpan {N k : ℕ} (hNk : N ≤ k) (hka : k ≤ a) {ψ₀ : (s.B → Lb) → ℂ}
    (hprep : ∀ v m, act ((s.after q).circ.prog.data.ops (fun _ => False) v
      (((List.finRange (a + s.n + 2)).take k).drop N) m) ⊤ ≤ Submodule.span ℂ {ψ₀})
    (hid : ∀ j : Fin a, k ≤ j.val → ∀ w, (locSp (q j).1 False (q j).2.2 w).map
      (liftA (q j).2.1).toLinearMap ≤ (1 : Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)))
    {Φ : Finset (Fin (a + s.n + 2))} (hΦ : ∀ i ∈ Φ, i.val < N ∨ a ≤ i.val)
    (hstart : ∀ v i, ((s.after q).place e).circ.nxt 0 v = some i → i.val < N)
    (hcut : ∀ v i, ((s.after q).place e).circ.nxt k v = some i → i.val < a)
    {S' : (∀ i, A.Ov (s.circ.prog.sh i)) → Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)}
    (hS : ∀ v, ∀ N ∈ (s.circ.prog.place e).data.ops (· ∈ tail Φ) v (List.finRange (s.n + 2))
      s.circ.m0, ∀ z z', block (splitAt e Lb) N z z' ∈ S' v)
    (U : Matrix (s.B → Lb) (s.B → Lb) ℂ)
    {ξ : ((s.after q).place e).circ.Rec × (V → lam → Lb) → ℂ}
    (hξ : ξ ∈ ((s.after q).place e).circ.cutSpan (idleOp (splitAt e Lb) U) k Φ)
    (o : ((s.after q).place e).circ.Rec) :
    ∃ v : ∀ i, A.Ov (s.circ.prog.sh i), (∀ y : V → lam → Lb,
      ((s.after q).place e).circ.readR (o, y) = s.circ.read
        (s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0)
          fun b => A.rdL (y (e b).1 (e b).2)) ∧
      ∀ z, slice (splitAt e Lb) z (fun y => ξ (o, y)) ∈
        act (S' v) (Submodule.span ℂ {U *ᵥ ψ₀}) := by
  classical
  set P := (s.after q).circ.prog with hP
  set L := List.finRange (a + s.n + 2) with hL
  let F : Fin (a + s.n + 2) → Prop := (· ∈ Φ ∪ ((s.after q).place e).circ.startSet)
  let v₀ : ∀ i, A.Ov (P.sh i) := ((s.after q).place e).circ.visR o
  have hF1 : ∀ i : Fin (a + s.n + 2), N ≤ i.val → i.val < a → ¬ F i := fun i h1 h2 h => by
    rcases mem_union.1 h with h | h
    · have := hΦ i h
      omega
    · obtain ⟨v, hv⟩ := (mem_filter.1 h).2
      have := hstart v i hv
      omega
  have hF2 : ∀ i : Fin (a + s.n + 2), a ≤ i.val → (F i ↔ i ∈ Φ) := fun i h1 =>
    ⟨fun h => (mem_union.1 h).resolve_right fun h => by
      obtain ⟨v, hv⟩ := (mem_filter.1 h).2
      have := hstart v i hv
      omega, fun h => mem_union_left _ h⟩
  -- the outcomes of the given circuit
  let D' := (s.circ.prog.data.before q).place e
  let w : ∀ x, (A.reg lam).Ov (D'.sh x) :=
    Equiv.piCongrLeft (fun x => (A.reg lam).Ov (D'.sh x)) (locE a s.n) v₀
  have hw : ∀ i, w (locE a s.n i) = v₀ i := fun i => Equiv.piCongrLeft_apply_apply _ _ _ _
  let v : ∀ i, A.Ov (s.circ.prog.sh i) := fun i => w (.inr i)
  have hv₀ : v₀ = fun i => w (locE a s.n i) := funext fun i => (hw i).symm
  have hmem : ∀ m, P.data.memL v₀ (L.drop a) m =
      s.circ.prog.data.memL v (List.finRange (s.n + 2)) m := fun m => by
    have h1 : P.data.memL v₀ (L.drop a) m = D'.memL w ((L.drop a).map (locE a s.n)) m := by
      rw [hv₀]
      exact D'.memL_comap (locE a s.n) w _ m
    rw [h1, map_locE_drop]
    exact (D'.memL_comap .inr w _ m).symm
  have hops : ∀ m, (P.place e).data.ops F v₀ (L.drop a) m =
      (s.circ.prog.place e).data.ops (· ∈ tail Φ) v (List.finRange (s.n + 2)) m := fun m => by
    have h1 : (P.place e).data.ops F v₀ (L.drop a) m =
        D'.ops (fun x => F ((locE a s.n).symm x)) w ((L.drop a).map (locE a s.n)) m := by
      rw [hv₀]
      exact D'.ops_comap (locE a s.n) (fun i => by rw [Equiv.symm_apply_apply]) w _ m
    rw [h1, map_locE_drop]
    refine (D'.ops_comap .inr (fun i => ?_) w _ m).symm
    rw [mem_tail, hF2 _ (by rw [val_locE_symm_inr]; omega)]
  refine ⟨v, fun y => ?_, ?_⟩
  · have h1 : P.data.memL v₀ L s.circ.m0 =
        s.circ.prog.data.memL v (List.finRange (s.n + 2)) s.circ.m0 := by
      exact (P.data.memL_of_append v₀ (List.take_append_drop a L) _).trans
        ((hmem _).trans (congrArg _ (memL_after v₀ _)))
    exact congrArg (fun m => s.circ.read m fun b => A.rdL (y (e b).1 (e b).2)) h1
  -- the pieces of a run
  have hmid : ∀ {k' N' : ℕ} {i : Fin (a + s.n + 2)}, i ∈ (L.take k').drop N' →
      N' ≤ i.val ∧ i.val < k' := mem_drop_take_finRange.1
  have hno : ∀ (l : List (Fin (a + s.n + 2))) (m : s.M), (∀ i ∈ l, N ≤ i.val ∧ i.val < a) →
      ∀ K ∈ (P.place e).data.ops F v₀ l m, ∀ z z',
        block (splitAt e Lb) K z z' ∈ P.data.ops (fun _ => False) v₀ l m := fun l m hl K hK =>
    block_mem_ops_of_reach P e (T := ∅) _ _ _ (fun i hi h => hF1 i (hl i hi).1 (hl i hi).2 h)
      (fun i _ h => h.elim) (fun i _ _ => disjoint_empty_right _)
      (fun i hi h => (hF1 i (hl i hi).1 (hl i hi).2 h).elim)
      (fun b hb => absurd hb (notMem_empty b)) hK
  have h1 : act ((P.place e).data.ops F v₀ (L.take k) s.circ.m0) ⊤ ≤
      sliceSub (splitAt e Lb) (Submodule.span ℂ {ψ₀}) := by
    refine (act_mono ((P.place e).data.ops_of_append F v₀
      (List.take_append_drop N (L.take k)) _).le le_rfl).trans ?_
    rw [← act_act]
    have h3 : act ((P.place e).data.ops F v₀ ((L.take k).take N) s.circ.m0) ⊤ ≤
        sliceSub (splitAt e Lb) ⊤ := fun y _ => (mem_sliceSub _).2 fun _ => Submodule.mem_top
    exact (act_mono le_rfl h3).trans ((act_sliceSub_le _ (hno _ _ fun i hi =>
      ⟨(hmid hi).1, (hmid hi).2.trans_le hka⟩) _).trans (sliceSub_mono _ (hprep v₀ _)))
  have h2 : act (Submodule.span ℂ {idleOp (splitAt e Lb) U}) (sliceSub (splitAt e Lb)
      (Submodule.span ℂ {ψ₀})) ≤ sliceSub (splitAt e Lb) (Submodule.span ℂ {U *ᵥ ψ₀}) := by
    refine (act_sliceSub_le _ (S' := Submodule.span ℂ {U}) (fun K hK z z' => ?_) _).trans
      (sliceSub_mono _ (act_le.2 fun K hK x hx => ?_))
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hK
      have h3 : block (splitAt e Lb) (c • idleOp (splitAt e Lb) U) z z' =
          c • block (splitAt e Lb) (idleOp (splitAt e Lb) U) z z' := rfl
      rw [h3, block_idleOp]
      split_ifs
      · exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self U)
      · rw [smul_zero]
        exact Submodule.zero_mem _
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hK
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [smul_mulVec, mulVec_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have h3 : ∀ m, act ((P.place e).data.ops F v₀ ((L.take a).drop k) m) (sliceSub (splitAt e Lb)
      (Submodule.span ℂ {U *ᵥ ψ₀})) ≤ sliceSub (splitAt e Lb) (Submodule.span ℂ {U *ᵥ ψ₀}) := by
    intro m
    refine (act_sliceSub_le _ (hno _ m fun i hi => ⟨hNk.trans (hmid hi).1, (hmid hi).2⟩)
      _).trans (sliceSub_mono _ ((act_mono (LocData.ops_le_one _ _ _ _ _ fun i hi m => ?_)
        le_rfl).trans_eq (act_one _)))
    have key : ∀ (x : Fin a ⊕ Fin (s.n + 2)) (j : Fin a), x = .inl j → k ≤ j.val → ∀ w,
        (locSp ((s.circ.prog.data.before q).sh x) False ((s.circ.prog.data.before q).sel x m)
          w).map (liftA ((s.circ.prog.data.before q).pos x)).toLinearMap ≤
            (1 : Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)) := by
      rintro _ j rfl hj w
      exact hid j hj w
    exact key _ _ (exists_locE_eq_inl (hmid hi).2) (hmid hi).1 _
  -- the fault runs
  have h4 : (L.take a).take k = L.take k := by rw [List.take_take, min_eq_left hka]
  have h5 : L.drop k = (L.take a).drop k ++ L.drop a := by
    conv_lhs => rw [← List.take_append_drop a L]
    exact List.drop_append_of_le_length (by simp [hL]; omega)
  have h6 : P.data.memL v₀ ((L.take a).drop k) (P.data.memL v₀ (L.take k) s.circ.m0) =
      s.circ.m0 :=
    (congrArg (fun l => P.data.memL v₀ ((L.take a).drop k) (P.data.memL v₀ l s.circ.m0))
      h4.symm).trans ((P.data.memL_of_append v₀ (List.take_append_drop k (L.take a)) _).symm.trans
        (memL_after v₀ _))
  have h7 : ((P.place e).data.cutOps F v₀ (idleOp (splitAt e Lb) U) (L.take k) (L.drop k)
      s.circ.m0 : Submodule ℂ (Matrix (V → lam → Lb) (V → lam → Lb) ℂ)) ≤
      (P.place e).data.ops F v₀ (L.drop a) s.circ.m0 *
        ((P.place e).data.ops F v₀ ((L.take a).drop k) (P.data.memL v₀ (L.take k) s.circ.m0) *
          (Submodule.span ℂ {idleOp (splitAt e Lb) U} *
            (P.place e).data.ops F v₀ (L.take k) s.circ.m0)) := by
    have h8 : ((P.place e).data.jn F (L.drop k) :
        Submodule ℂ (Matrix (V → lam → Lb) (V → lam → Lb) ℂ)) ≤ 1 := by
      refine LocData.jn_le_one _ fun b ⟨i, hi, hFi⟩ => hF1 i ?_ (hcut b i hi) hFi
      exact hNk.trans (mem_drop_finRange.1 (List.mem_of_find?_eq_some hi))
    have h9 := (P.place e).data.ops_of_append F v₀ h5.symm (P.data.memL v₀ (L.take k) s.circ.m0)
    refine (mul_le_mul' (mul_le_mul' h9.le ((mul_le_mul' le_rfl h8).trans_eq (mul_one _)))
      le_rfl).trans_eq ?_
    rw [mul_assoc, mul_assoc]
    exact congrArg (fun m => (P.place e).data.ops F v₀ (L.drop a) m * _) h6
  refine (mem_sliceSub _).1 ?_
  refine ((act_mono h7 le_rfl).trans ?_) (hξ o)
  refine act_mul_le (act_mul_le (act_mul_le h1 h2) (h3 _))
    (act_sliceSub_le _ (fun K hK => hS v K ?_) _)
  exact (hops _).le hK

/-- **An operator that maps the prepared state to zero leaves no fault run**, for the fault paths of
`Kit.KSpec.slice_mem_of_cutSpan`. -/
theorem cutSpan_eq_zero {N k : ℕ} (hNk : N ≤ k) (hka : k ≤ a) {ψ₀ : (s.B → Lb) → ℂ}
    (hprep : ∀ v m, act ((s.after q).circ.prog.data.ops (fun _ => False) v
      (((List.finRange (a + s.n + 2)).take k).drop N) m) ⊤ ≤ Submodule.span ℂ {ψ₀})
    (hid : ∀ j : Fin a, k ≤ j.val → ∀ w, (locSp (q j).1 False (q j).2.2 w).map
      (liftA (q j).2.1).toLinearMap ≤ (1 : Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)))
    {Φ : Finset (Fin (a + s.n + 2))} (hΦ : ∀ i ∈ Φ, i.val < N ∨ a ≤ i.val)
    (hstart : ∀ v i, ((s.after q).place e).circ.nxt 0 v = some i → i.val < N)
    (hcut : ∀ v i, ((s.after q).place e).circ.nxt k v = some i → i.val < a)
    {U : Matrix (s.B → Lb) (s.B → Lb) ℂ} (hU : U *ᵥ ψ₀ = 0)
    {ξ : ((s.after q).place e).circ.Rec × (V → lam → Lb) → ℂ}
    (hξ : ξ ∈ ((s.after q).place e).circ.cutSpan (idleOp (splitAt e Lb) U) k Φ) : ξ = 0 := by
  funext ⟨o, y⟩
  obtain ⟨v, -, h⟩ := slice_mem_of_cutSpan hNk hka hprep hid hΦ hstart hcut (S' := fun _ => ⊤)
    (fun _ _ _ _ _ => Submodule.mem_top) U hξ o
  have h1 := h (splitAt e Lb y).2
  rw [hU, Submodule.span_singleton_eq_bot.2 rfl] at h1
  have h2 : act (⊤ : Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)) ⊥ ≤ ⊥ :=
    act_le.2 fun K _ x hx => by
      rw [(Submodule.mem_bot ℂ).1 hx, mulVec_zero]
      exact Submodule.zero_mem _
  exact (slice_split (splitAt e Lb) (fun y => ξ (o, y)) y).symm.trans
    (congrFun ((Submodule.mem_bot ℂ).1 (h2 h1)) (splitAt e Lb y).1)

/-- **The runs with an operator that maps the prepared state to an input on which the circuit gives
the outcome `o`** give the outcome `o`, on registers: for the fault paths of
`Kit.KSpec.slice_mem_of_cutSpan` whose part in the circuit consists of fragile locations as in
`Kit.KSpec.Apart.eq_zero_of_place`. -/
theorem Apart.eq_zero_of_cutSpan {N k : ℕ} (hNk : N ≤ k) (hka : k ≤ a) {ψ₀ : (s.B → Lb) → ℂ}
    (hprep : ∀ v m, act ((s.after q).circ.prog.data.ops (fun _ => False) v
      (((List.finRange (a + s.n + 2)).take k).drop N) m) ⊤ ≤ Submodule.span ℂ {ψ₀})
    (hid : ∀ j : Fin a, k ≤ j.val → ∀ w, (locSp (q j).1 False (q j).2.2 w).map
      (liftA (q j).2.1).toLinearMap ≤ (1 : Submodule ℂ (Matrix (s.B → Lb) (s.B → Lb) ℂ)))
    {Φ : Finset (Fin (a + s.n + 2))} (hΦ : ∀ i ∈ Φ, i.val < N ∨ a ≤ i.val)
    (hstart : ∀ v i, ((s.after q).place e).circ.nxt 0 v = some i → i.val < N)
    (hcut : ∀ v i, ((s.after q).place e).circ.nxt k v = some i → i.val < a)
    {fr : A.Sh → Bool} {m c : ℕ} (he : s.Apart e fr m)
    (hc : ∀ i, fr (s.circ.prog.sh i) = true → i.val < c)
    (hw : ∀ i, fr (s.circ.prog.sh i) = true → ∃ b, s.circ.prog.blk i = {b})
    (hd : ∀ i j : Fin (s.n + 2), i.val < c → j.val < c → i ≠ j →
      Disjoint (s.circ.prog.blk i) (s.circ.prog.blk j))
    (hfr : ∀ i ∈ tail Φ, fr (s.circ.prog.sh i) = true)
    {U : Matrix (s.B → Lb) (s.B → Lb) ℂ} {ψ : (s.B → Lb) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hU : U *ᵥ ψ₀ = ψ) {o : Out}
    (hG : ∀ ξ ∈ (s.circ.withInput ψ hψ).runSpan (s.reach e fr (tail Φ)), ∀ p,
      s.circ.readR p ≠ o → ξ p = 0)
    {ξ : ((s.after q).place e).circ.Rec × (V → lam → Lb) → ℂ}
    (hξ : ξ ∈ ((s.after q).place e).circ.cutSpan (idleOp (splitAt e Lb) U) k Φ)
    (p : ((s.after q).place e).circ.Rec × (V → lam → Lb))
    (hp : ((s.after q).place e).circ.readR p ≠ o) : ξ p = 0 := by
  classical
  obtain ⟨o', y⟩ := p
  have hr := he.reach_spec hc hw hfr
  obtain ⟨v, hv, h⟩ := slice_mem_of_cutSpan hNk hka hprep hid hΦ hstart hcut
    (S' := fun v => s.circ.prog.data.ops (· ∈ s.reach e fr (tail Φ)) v (List.finRange (s.n + 2))
      s.circ.m0)
    (fun v N hN => block_mem_ops_place hr.1 hd hr.2.1 hr.2.2.1 hr.2.2.2 v _ hN) U hξ o'
  have hp' := fun h => hp ((hv y).trans h)
  have h1 := h (splitAt e Lb y).2
  rw [hU] at h1
  -- the record of the given circuit
  let o₁ : s.circ.Rec := fun i => A.rep _ (v i)
  have ho₁ : s.circ.visR o₁ = v := funext fun i => A.vis_rep _ (v i)
  have key : act (s.circ.prog.data.ops (· ∈ s.reach e fr (tail Φ)) v (List.finRange (s.n + 2))
      s.circ.m0) (Submodule.span ℂ {ψ}) ≤ (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ)
        fun b => y (e b).1 (e b).2).ker := by
    refine act_le.2 fun N hN x hx => ?_
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have h2 := hG (fun p => if p.1 = o₁ then (N *ᵥ ψ) p.2 else 0) (fun o₂ => ?_)
      (o₁, fun b => y (e b).1 (e b).2) (by
        rw [ACircuit.readR, ho₁]
        exact hp')
    · rw [LinearMap.mem_ker, mulVec_smul, map_smul, LinearMap.proj_apply]
      rw [ite_eq_left rfl] at h2
      rw [h2, smul_zero]
    · by_cases h3 : o₂ = o₁
      · subst h3
        simp only [ite_true]
        exact ⟨N, ho₁.symm ▸ hN, rfl⟩
      · simp only [h3, ite_false]
        exact Submodule.zero_mem _
  exact (slice_split (splitAt e Lb) (fun y => ξ (o', y)) y).symm.trans
    (LinearMap.mem_ker.1 (key h1))

end KSpec

end Kit

end HilbertMB
