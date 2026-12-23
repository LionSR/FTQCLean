/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

/-!
# Lemma 15.7: the waits of the filled program

The filled program of one level of the Steane simulation adds waiting locations to `FT(E)`.
A Pauli fault at a wait acts on one qubit between the last location before it on that qubit
and the next one, so it may be moved after that last location (the attribution of the waits
of Lemma 15.7). A pattern of Pauli faults of the filled program supported on `Φ` gives a
pattern of `FT(E)` supported on the attributed locations with the same frame on the cells of
`FT(E)` and on the qubits, hence with the same readings by the \*-decoder.

## Main statements

* `QHam.waitMerge`: the pattern of `FT(E)` with the faults of the waits moved.
* `QHam.gSupp_waitMerge`: it is supported on the attributed locations.
* `QHam.agree_wprog`: the frame of a filled program with Pauli faults on the qubits of its
  locations is, on the cells of the program and on the qubits, that of the program with the
  faults of the waits moved.
* `QHam.gfr_waitMerge_of_gSupp`, `QHam.gfr_waitMerge`: the frame of the moved faults is that of
  the filled program on the cells of `FT(E)` and on the qubits.
* `QHam.read_toB_congr`: the readings of a frame depend only on these bits.
* `QHam.exists_sft_fault`: the readings of a pattern of the filled program are those of a
  pattern of `FT(E)` supported on the attributed locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), the attribution of the waits; Section 14.4.2.
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- The faults of a supported pattern act on the qubits of their locations. -/
theorem GSupp.mem_gLocal {D : STower.Circuit Out} {Φ : Finset D.L} {G : D.L → GFault D.Q}
    (hG : GSupp D Φ G) {x : D.L × Op D.Q} (hx : x ∈ D.prog) : G x.1 ∈ gLocal (opSupp x.2) := by
  by_cases h : x.1 ∈ Φ
  · exact (hG x hx).2 h
  · rw [(hG x hx).1 h]
    exact ⟨zero_mem_supF _, zero_mem_supF _, zero_mem_supF _, zero_mem_supF _⟩

/-! ### Reordering the steps of a frame -/

section Reorder

/-- **Reordering commuting steps**: if two lists are permutations of each other and in both of
them any two entries whose steps do not commute are ordered by the time `r`, the steps along
the two lists lead from every state to the same state. -/
theorem foldl_eq_of_perm_of_sched {α S : Type*} (f : S → α → S) (r : α → ℕ) :
    ∀ {A B : List α}, A.Perm B →
      (A.Pairwise fun x y => ¬ (∀ s, f (f s x) y = f (f s y) x) → r x < r y) →
      (B.Pairwise fun x y => ¬ (∀ s, f (f s x) y = f (f s y) x) → r x < r y) →
      ∀ s, A.foldl f s = B.foldl f s
  | [], B, h, _, _, s => by rw [h.nil_eq]
  | x :: A, B, h, hA, hB, s => by
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem (h.subset List.mem_cons_self)
    have hp : A.Perm (B₁ ++ B₂) := List.Perm.cons_inv (h.trans List.perm_middle)
    rw [List.pairwise_cons] at hA
    have hB' := (List.pairwise_append.mp hB)
    have hcomm : ∀ y ∈ B₁, ∀ s, f (f s x) y = f (f s y) x := by
      intro y hy
      by_contra hn
      have h1 := hA.1 y (hp.symm.subset (List.mem_append_left _ hy)) hn
      have h2 := hB'.2.2 y hy x List.mem_cons_self fun h => hn fun s => (h s).symm
      omega
    have hmove : ∀ (C : List α), (∀ y ∈ C, ∀ s, f (f s x) y = f (f s y) x) → ∀ s,
        C.foldl f (f s x) = f (C.foldl f s) x := by
      intro C
      induction C with
      | nil => exact fun _ _ => rfl
      | cons y C ih =>
        intro hC s
        rw [List.foldl_cons, List.foldl_cons, hC y List.mem_cons_self,
          ih fun z hz => hC z (List.mem_cons_of_mem _ hz)]
    rw [List.foldl_cons, foldl_eq_of_perm_of_sched f r hp hA.2
      (hB.sublist (List.Sublist.append_left (List.sublist_cons_self x B₂) B₁)),
      List.foldl_append, List.foldl_append, List.foldl_cons, hmove B₁ hcomm]

variable {L Q : Type} [DecidableEq L] [DecidableEq Q]

/-- The frame after one location with a Pauli fault. -/
def gSt (β h ph : L → Bool) (G : L → GFault Q) (W : BFr L Q) (y : L × Op Q) : BFr L Q :=
  ⟨Function.update W.c y.1 (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).2.1,
    Function.update W.a y.1 (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).2.2,
    (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).1.1,
    (gStep (β y.1) (h y.1) (ph y.1) y.2 (G y.1) (W.x, W.z)).1.2⟩

/-- The frame of a pattern along a program is reached step by step. -/
theorem gRun_eq_foldl (β h ph : L → Bool) (G : L → GFault Q) :
    ∀ (P : List (L × Op Q)) (W : BFr L Q), gRun β h ph G P W = P.foldl (gSt β h ph G) W
  | [], _ => rfl
  | y :: P, W => gRun_eq_foldl β h ph G P (gSt β h ph G W y)

variable [Fintype Q]

/-- A location with a Pauli fault on its qubits keeps the bits of the other qubits. -/
theorem gStep_apply_of_notMem (β h ph : Bool) {op : Op Q} {g : GFault Q}
    (hg : g ∈ gLocal (opSupp op)) (w : (Q → F2) × (Q → F2)) {q : Q} (hq : q ∉ opSupp op) :
    (gStep β h ph op g w).1.1 q = w.1 q ∧ (gStep β h ph op g w).1.2 q = w.2 q := by
  obtain ⟨h1, h2, h3, h4⟩ := hg
  have e1 := mem_supF.mp h1 q hq
  have e2 := mem_supF.mp h2 q hq
  have e3 := mem_supF.mp h3 q hq
  have e4 := mem_supF.mp h4 q hq
  cases op <;> simp only [opSupp, Finset.mem_insert, Finset.mem_singleton, not_or] at hq <;>
    cases β <;> cases h <;> cases ph <;>
    simp [gStep, cxz, sxz, hxz, hq, e1, e2, e3, e4]

omit [Fintype Q] in
/-- The step of a location with a Pauli fault depends only on the bits of its qubits. -/
theorem gStep_congr (β h ph : Bool) (op : Op Q) (g : GFault Q) {w w' : (Q → F2) × (Q → F2)}
    (hw : ∀ q ∈ opSupp op, w.1 q = w'.1 q ∧ w.2 q = w'.2 q) :
    (gStep β h ph op g w).2 = (gStep β h ph op g w').2 ∧ ∀ q ∈ opSupp op,
      (gStep β h ph op g w).1.1 q = (gStep β h ph op g w').1.1 q ∧
        (gStep β h ph op g w).1.2 q = (gStep β h ph op g w').1.2 q := by
  cases op <;> simp only [opSupp, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
    forall_eq] at hw ⊢ <;> cases β <;> cases h <;> cases ph <;>
    simp [gStep, cxz, sxz, hxz, Function.update_apply, hw]

/-- **Locations on disjoint qubits commute** on the frames. -/
theorem gSt_comm (β h ph : L → Bool) {G : L → GFault Q} {x y : L × Op Q} (hxy : x.1 ≠ y.1)
    (hd : Disjoint (opSupp x.2) (opSupp y.2)) (hx : G x.1 ∈ gLocal (opSupp x.2))
    (hy : G y.1 ∈ gLocal (opSupp y.2)) (W : BFr L Q) :
    gSt β h ph G (gSt β h ph G W x) y = gSt β h ph G (gSt β h ph G W y) x := by
  have ox := fun w => fun q => gStep_apply_of_notMem (q := q) (β x.1) (h x.1) (ph x.1) hx w
  have oy := fun w => fun q => gStep_apply_of_notMem (q := q) (β y.1) (h y.1) (ph y.1) hy w
  have cx := gStep_congr (β x.1) (h x.1) (ph x.1) x.2 (G x.1)
    (w := ((gSt β h ph G W y).x, (gSt β h ph G W y).z)) (w' := (W.x, W.z))
    fun q hq => oy _ q (Finset.disjoint_left.mp hd hq)
  have cy := gStep_congr (β y.1) (h y.1) (ph y.1) y.2 (G y.1)
    (w := ((gSt β h ph G W x).x, (gSt β h ph G W x).z)) (w' := (W.x, W.z))
    fun q hq => ox _ q (Finset.disjoint_right.mp hd hq)
  have key : ∀ q, (gSt β h ph G (gSt β h ph G W x) y).x q =
      (gSt β h ph G (gSt β h ph G W y) x).x q ∧ (gSt β h ph G (gSt β h ph G W x) y).z q =
      (gSt β h ph G (gSt β h ph G W y) x).z q := by
    intro q
    by_cases hqx : q ∈ opSupp x.2
    · have hqy := Finset.disjoint_left.mp hd hqx
      exact ⟨(oy _ q hqy).1.trans (cx.2 q hqx).1.symm, (oy _ q hqy).2.trans (cx.2 q hqx).2.symm⟩
    · by_cases hqy : q ∈ opSupp y.2
      · exact ⟨(cy.2 q hqy).1.trans (ox _ q hqx).1.symm, (cy.2 q hqy).2.trans (ox _ q hqx).2.symm⟩
      · exact ⟨((oy _ q hqy).1.trans (ox _ q hqx).1).trans
            ((ox _ q hqx).1.trans (oy _ q hqy).1).symm,
          ((oy _ q hqy).2.trans (ox _ q hqx).2).trans
            ((ox _ q hqx).2.trans (oy _ q hqy).2).symm⟩
  refine (BFr.mk.injEq ..).mpr ⟨?_, ?_, funext fun q => (key q).1, funext fun q => (key q).2⟩
  · rw [cx.1, cy.1]
    exact (Function.update_comm hxy _ _ _)
  · rw [cx.1, cy.1]
    exact (Function.update_comm hxy _ _ _)

omit [Fintype Q] in
/-- The frame after a plain wait with a Pauli fault: the bits of the fault are added. -/
theorem gSt_wait {β h ph : L → Bool} (G : L → GFault Q) {l : L} (hh : h l = false)
    (hp : ph l = false) (q : Q) (W : BFr L Q) : gSt β h ph G W (l, .wait q) =
      ⟨Function.update W.c l (G l).flip, Function.update W.a l false,
        W.x + ((G l).xb + (G l).xa), W.z + ((G l).zb + (G l).za)⟩ := by
  simp [gSt, gStep, hh, hp, add_assoc]

omit [Fintype Q] in
/-- Plain waits commute on the frames. -/
theorem gSt_wait_comm {β h ph : L → Bool} (G : L → GFault Q) {l l' : L} (hl : l ≠ l')
    (hh : h l = false) (hp : ph l = false) (hh' : h l' = false) (hp' : ph l' = false) (q q' : Q)
    (W : BFr L Q) : gSt β h ph G (gSt β h ph G W (l, .wait q)) (l', .wait q') =
      gSt β h ph G (gSt β h ph G W (l', .wait q')) (l, .wait q) := by
  simp only [gSt_wait G hh hp, gSt_wait G hh' hp', add_right_comm _ ((G l).xb + (G l).xa),
    add_right_comm _ ((G l).zb + (G l).za), Function.update_comm hl]

end Reorder

/-! ### The waits after the locations they are attributed to -/

section Waits

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **The faults of the waits moved to the attributed locations**: at a location, its own
fault, with the operators of every wait attributed to it added after it. -/
noncomputable def wmerge {P : List (L × Op Q)} {τ : L → ℕ} (G : L ⊕ WCell P τ → GFault Q)
    (s : L) : GFault Q :=
  ⟨(G (.inl s)).xb, (G (.inl s)).zb,
    (G (.inl s)).xa + ∑ w : WCell P τ, if wprev P τ w = s then
      (G (.inr w)).xb + (G (.inr w)).xa else 0,
    (G (.inl s)).za + ∑ w : WCell P τ, if wprev P τ w = s then
      (G (.inr w)).zb + (G (.inr w)).za else 0,
    (G (.inl s)).flip⟩

/-- **The moved faults are supported on the attributed locations**: if the faults `G` of the
filled program are trivial outside `Φ` and act on the qubits of their locations, the moved
faults are trivial outside the locations to which `Φ` is attributed and act on the qubits of
their locations. -/
theorem wmerge_supp {P : List (L × Op Q)} {τ : L → ℕ}
    (hP : (P.map Prod.fst).Nodup) {Φ : Finset (L ⊕ WCell P τ)} {G : L ⊕ WCell P τ → GFault Q}
    (hG : ∀ e ∈ wprog P τ, (e.1 ∉ Φ → G e.1 = GFault.one Q) ∧ G e.1 ∈ gLocal (opSupp e.2))
    {x : L × Op Q} (hx : x ∈ P) :
    (x.1 ∉ Φ.image (wattr P τ) → wmerge G x.1 = GFault.one Q) ∧
      wmerge G x.1 ∈ gLocal (opSupp x.2) := by
  have hl := hG (Sum.inl x.1, x.2) (mem_wprog.mpr (Or.inl ⟨x, hx, rfl⟩))
  have hr := fun w : WCell P τ =>
    hG (Sum.inr w, .wait w.val.2) (mem_wprog.mpr (Or.inr ⟨w, rfl⟩))
  constructor
  · intro h
    have h1 : G (Sum.inl x.1) = GFault.one Q := hl.1 fun h' => h (mem_image.mpr ⟨_, h', rfl⟩)
    have h2 : ∀ w : WCell P τ, wprev P τ w = x.1 → G (Sum.inr w) = GFault.one Q :=
      fun w hw => (hr w).1 fun h' => h (mem_image.mpr ⟨_, h', hw⟩)
    have h3 : ∀ f : GFault Q → Q → F2, f (GFault.one Q) = 0 →
        (∑ w : WCell P τ, if wprev P τ w = x.1 then f (G (Sum.inr w)) else 0) = 0 :=
      fun f hf => sum_eq_zero fun w _ => by
        split_ifs with hw
        · rw [h2 w hw, hf]
        · rfl
    have e1 := h3 (fun g => g.xb + g.xa) (add_zero 0)
    have e2 := h3 (fun g => g.zb + g.za) (add_zero 0)
    simp only [wmerge, h1, e1, e2, GFault.one, add_zero]
  · have hw : ∀ w : WCell P τ, wprev P τ w = x.1 → w.val.2 ∈ opSupp x.2 := fun w hw => by
      obtain ⟨y, hy, hyx, hq, -⟩ := isPrev_wattr P τ w
      obtain rfl : y = x := List.inj_on_of_nodup_map hP hy hx (hyx.trans hw)
      exact hq
    have hs : ∀ f : WCell P τ → Q → F2, (∀ w, ∀ q ≠ w.val.2, f w q = 0) → ∀ q ∉ opSupp x.2,
        (∑ w : WCell P τ, if wprev P τ w = x.1 then f w else 0) q = 0 := fun f hf q hq => by
      rw [Finset.sum_apply]
      refine sum_eq_zero fun w _ => ?_
      split_ifs with h
      · exact hf w q fun hqw => hq (hqw ▸ hw w h)
      · rfl
    obtain ⟨h1, h2, h3, h4⟩ := hl.2
    refine ⟨h1, h2, mem_supF.mpr fun q hq => ?_, mem_supF.mpr fun q hq => ?_⟩
    · have e := hs (fun w => (G (.inr w)).xb + (G (.inr w)).xa) (fun w q hq => by
        have hq' : q ∉ opSupp (.wait w.val.2) := by simpa [opSupp] using hq
        rw [Pi.add_apply, mem_supF.mp (hr w).2.1 q hq', mem_supF.mp (hr w).2.2.2.1 q hq',
          add_zero]) q hq
      simp only [wmerge, Pi.add_apply, e, mem_supF.mp h3 q hq, add_zero]
    · have e := hs (fun w => (G (.inr w)).zb + (G (.inr w)).za) (fun w q hq => by
        have hq' : q ∉ opSupp (.wait w.val.2) := by simpa [opSupp] using hq
        rw [Pi.add_apply, mem_supF.mp (hr w).2.2.1 q hq', mem_supF.mp (hr w).2.2.2.2 q hq',
          add_zero]) q hq
      simp only [wmerge, Pi.add_apply, e, mem_supF.mp h4 q hq, add_zero]

/-- The waits attributed to a location. -/
noncomputable def waitsOf (P : List (L × Op Q)) (τ : L → ℕ) (s : L) : List (WCell P τ) :=
  (univ.filter fun w : WCell P τ => wprev P τ w = s).toList

/-- **The program with the waits after the locations they are attributed to.** -/
noncomputable def gprog (P : List (L × Op Q)) (τ : L → ℕ) :
    List ((L ⊕ WCell P τ) × Op Q) :=
  P.flatMap fun x => (Sum.inl x.1, x.2) ::
    (waitsOf P τ x.1).map fun w => (Sum.inr w, Op.wait w.val.2)

/-- The entries of the program with the waits after their locations. -/
theorem mem_gprog {P : List (L × Op Q)} {τ : L → ℕ} {e : (L ⊕ WCell P τ) × Op Q} :
    e ∈ gprog P τ ↔ (∃ y ∈ P, e = (Sum.inl y.1, y.2)) ∨
      ∃ w : WCell P τ, e = (Sum.inr w, Op.wait w.val.2) := by
  simp only [gprog, List.mem_flatMap, List.mem_cons, List.mem_map, waitsOf, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x, hx, rfl | ⟨w, -, rfl⟩⟩
    · exact Or.inl ⟨x, hx, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨w, rfl⟩)
    · exact ⟨y, hy, Or.inl rfl⟩
    · obtain ⟨x, hx, hxw, -⟩ := isPrev_wattr P τ w
      exact ⟨x, hx, Or.inr ⟨w, hxw.symm, rfl⟩⟩

/-- The program with the waits after their locations has distinct labels. -/
theorem gprog_nodup {P : List (L × Op Q)} (τ : L → ℕ) (hP : (P.map Prod.fst).Nodup) :
    ((gprog P τ).map Prod.fst).Nodup := by
  rw [gprog, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun x _ => ?_, ?_⟩
  · simp only [List.map_cons, List.map_map, List.nodup_cons]
    exact ⟨by simp, (Finset.nodup_toList _).map fun _ _ h => Sum.inr_injective h⟩
  · refine (List.pairwise_map.mp hP).imp fun {x y} hxy => ?_
    rw [Function.onFun, List.disjoint_left]
    simp only [List.map_cons, List.map_map, List.mem_cons, List.mem_map, waitsOf,
      Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    rintro _ (rfl | ⟨w, hw, rfl⟩) (h | ⟨w', hw', h⟩)
    · exact hxy (Sum.inl_injective h)
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact hxy (hw.symm.trans ((congrArg _ (Sum.inr_injective h).symm).trans hw'))

/-- The filled program is a reordering of the program with the waits after their locations. -/
theorem wprog_perm_gprog {P : List (L × Op Q)} (τ : L → ℕ) (hP : (P.map Prod.fst).Nodup) :
    (wprog P τ).Perm (gprog P τ) :=
  (List.perm_ext_iff_of_nodup (wprog_nodup P τ hP).of_map (gprog_nodup τ hP).of_map).mpr
    fun _ => mem_wprog.trans mem_gprog.symm

/-- **The waits after their locations are ordered by the time steps** on every qubit, except
for two waits. -/
theorem sched_gprog {P : List (L × Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    (hP : (P.map Prod.fst).Nodup) : (gprog P τ).Pairwise fun x y =>
      ¬ Disjoint (opSupp x.2) (opSupp y.2) → x.1.isLeft ∨ y.1.isLeft →
        wtime P τ x.1 < wtime P τ y.1 := by
  have spec : ∀ w : WCell P τ, IsPrev P τ w.val.1 w.val.2 (wprev P τ w) := isPrev_wattr P τ
  rw [gprog, List.pairwise_flatMap]
  refine ⟨fun x hx => ?_, ?_⟩
  · rw [List.pairwise_cons, List.pairwise_map]
    refine ⟨fun e he _ _ => ?_, List.pairwise_of_forall fun w w' _ h => ?_⟩
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp he
      simp only [waitsOf, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨y, -, -, -, hlt, -⟩ := spec w
      simp only [wtime, Sum.elim_inl, Sum.elim_inr]
      exact hw ▸ hlt
    · simp at h
  · refine List.Pairwise.imp_of_mem (fun {x y} hx hy hxy e he e' he' hd hl => ?_) hτ
    simp only [List.mem_cons, List.mem_map, waitsOf, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and] at he he'
    have wq : ∀ {z : L × Op Q} {w : WCell P τ}, z ∈ P → wprev P τ w = z.1 →
        w.val.2 ∈ opSupp z.2 := by
      intro z w hz hw
      obtain ⟨u, hu, huw, hq, -⟩ := spec w
      obtain rfl : u = z := List.inj_on_of_nodup_map hP hu hz (huw.trans hw)
      exact hq
    rcases he with rfl | ⟨w, hw, rfl⟩ <;> rcases he' with rfl | ⟨w', hw', rfl⟩
    · exact hxy hd
    · simp only [opSupp, Finset.disjoint_singleton_right, not_not] at hd
      have h1 := hxy (Finset.not_disjoint_iff.mpr ⟨_, hd, wq hy hw'⟩)
      obtain ⟨u, -, -, -, hlt, -⟩ := spec w'
      rw [hw'] at hlt
      exact h1.trans hlt
    · simp only [opSupp, Finset.disjoint_singleton_left, not_not] at hd
      have h1 := hxy (Finset.not_disjoint_iff.mpr ⟨_, wq hx hw, hd⟩)
      obtain ⟨u, -, -, -, hlt, hmax⟩ := spec w
      rw [hw] at hmax
      simp only [wtime, Sum.elim_inl, Sum.elim_inr]
      by_contra hn
      rcases lt_or_eq_of_le (not_lt.mp hn) with h | h
      · exact absurd (hmax y hy hd h) (not_le.mpr h1)
      · exact w.property.2 ⟨y, hy, h, hd⟩
    · simp at hl

variable {P : List (L × Op Q)} {τ : L → ℕ} [DecidableEq (L ⊕ WCell P τ)]

/-- **The frame of a pattern along the filled program** is that along the program with the
waits after the locations they are attributed to. -/
theorem gRun_wprog_eq (hτ : IsSched P τ) (hP : (P.map Prod.fst).Nodup)
    {β h ph : L ⊕ WCell P τ → Bool} (hh : ∀ w, h (.inr w) = false) (hp : ∀ w, ph (.inr w) = false)
    {G : L ⊕ WCell P τ → GFault Q} (hG : ∀ e ∈ wprog P τ, G e.1 ∈ gLocal (opSupp e.2))
    (W : BFr (L ⊕ WCell P τ) Q) :
    gRun β h ph G (wprog P τ) W = gRun β h ph G (gprog P τ) W := by
  have hperm := wprog_perm_gprog τ hP
  rw [gRun_eq_foldl, gRun_eq_foldl]
  refine foldl_eq_of_perm_of_sched _ (fun e => wtime P τ e.1) hperm ?_ ?_ W
  · refine ((isSched_wprog hτ).and (List.pairwise_map.mp (wprog_nodup P τ hP))).imp_of_mem
      fun {x y} hx hy hxy hn => hxy.1 fun hd => hn fun s => ?_
    exact gSt_comm β h ph hxy.2 hd (hG x hx) (hG y hy) s
  · refine ((sched_gprog hτ hP).and (List.pairwise_map.mp (gprog_nodup τ hP))).imp_of_mem
      fun {x y} hx hy hxy hn => hxy.1 (fun hd => hn fun s => ?_) ?_
    · exact gSt_comm β h ph hxy.2 hd (hG x (hperm.mem_iff.mpr hx)) (hG y (hperm.mem_iff.mpr hy)) s
    · by_contra hl
      rcases mem_gprog.mp hx with ⟨x', -, rfl⟩ | ⟨w, rfl⟩
      · simp at hl
      · rcases mem_gprog.mp hy with ⟨y', -, rfl⟩ | ⟨w', rfl⟩
        · simp at hl
        · exact hn fun s => gSt_wait_comm G hxy.2 (hh w) (hp w) (hh w') (hp w') _ _ s

omit [DecidableEq L] [Fintype Q] in
/-- **The frame along a list of plain waits**: the bits of their faults are added, and the
cells of the locations are unchanged. -/
theorem gRun_waits {β h ph : L ⊕ WCell P τ → Bool} (hh : ∀ w, h (.inr w) = false)
    (hp : ∀ w, ph (.inr w) = false) (G : L ⊕ WCell P τ → GFault Q) :
    ∀ (Cs : List (WCell P τ)) (W : BFr (L ⊕ WCell P τ) Q),
      (∀ s, (gRun β h ph G (Cs.map fun w => (Sum.inr w, Op.wait w.val.2)) W).c (.inl s) =
        W.c (.inl s)) ∧
      (∀ s, (gRun β h ph G (Cs.map fun w => (Sum.inr w, Op.wait w.val.2)) W).a (.inl s) =
        W.a (.inl s)) ∧
      (gRun β h ph G (Cs.map fun w => (Sum.inr w, Op.wait w.val.2)) W).x =
        W.x + (Cs.map fun w => (G (.inr w)).xb + (G (.inr w)).xa).sum ∧
      (gRun β h ph G (Cs.map fun w => (Sum.inr w, Op.wait w.val.2)) W).z =
        W.z + (Cs.map fun w => (G (.inr w)).zb + (G (.inr w)).za).sum
  | [], W => ⟨fun _ => rfl, fun _ => rfl, (add_zero _).symm, (add_zero _).symm⟩
  | w :: Cs, W => by
    have e : gRun β h ph G ((w :: Cs).map fun w => (Sum.inr w, Op.wait w.val.2)) W =
        gRun β h ph G (Cs.map fun w => (Sum.inr w, Op.wait w.val.2))
          (gSt β h ph G W (Sum.inr w, .wait w.val.2)) := rfl
    obtain ⟨h1, h2, h3, h4⟩ := gRun_waits hh hp G Cs (gSt β h ph G W (Sum.inr w, .wait w.val.2))
    rw [e]
    rw [gSt_wait G (hh w) (hp w)] at h1 h2 h3 h4 ⊢
    refine ⟨fun s => (h1 s).trans (Function.update_of_ne Sum.inl_ne_inr _ _),
      fun s => (h2 s).trans (Function.update_of_ne Sum.inl_ne_inr _ _), ?_, ?_⟩
    · rw [h3, List.map_cons, List.sum_cons, add_assoc]
    · rw [h4, List.map_cons, List.sum_cons, add_assoc]

omit [Fintype Q] in
/-- Operators added after the fault of a location are added to the bits after it. -/
theorem gStep_add (β h ph : Bool) (op : Op Q) (g : GFault Q) (e e' : Q → F2)
    (w : (Q → F2) × (Q → F2)) :
    gStep β h ph op ⟨g.xb, g.zb, g.xa + e, g.za + e', g.flip⟩ w =
      (((gStep β h ph op g w).1.1 + e, (gStep β h ph op g w).1.2 + e'),
        (gStep β h ph op g w).2) := by
  cases op <;> simp [gStep, add_assoc]

/-- **A frame with waiting cells agrees with a frame of the program** on the cells of the
program and on the qubits. -/
def BFr.AgreeC {C : Type} (W : BFr (L ⊕ C) Q) (V : BFr L Q) : Prop :=
  (∀ s, W.c (.inl s) = V.c s) ∧ (∀ s, W.a (.inl s) = V.a s) ∧ W.x = V.x ∧ W.z = V.z

/-- **A location followed by the waits attributed to it** acts on the frames as the location
with the faults of these waits moved to it. -/
theorem agree_step {β h ph : L ⊕ WCell P τ → Bool} (hh : ∀ w, h (.inr w) = false)
    (hp : ∀ w, ph (.inr w) = false) (G : L ⊕ WCell P τ → GFault Q) (y : L × Op Q)
    {W : BFr (L ⊕ WCell P τ) Q} {V : BFr L Q} (hWV : BFr.AgreeC W V) :
    BFr.AgreeC (gRun β h ph G ((waitsOf P τ y.1).map fun w => (Sum.inr w, Op.wait w.val.2))
        (gSt β h ph G W (Sum.inl y.1, y.2)))
      (gSt (fun l => β (.inl l)) (fun l => h (.inl l)) (fun l => ph (.inl l)) (wmerge G) V y) := by
  obtain ⟨hc, ha, hx, hz⟩ := hWV
  obtain ⟨h1, h2, h3, h4⟩ := gRun_waits (β := β) hh hp G (waitsOf P τ y.1)
    (gSt β h ph G W (Sum.inl y.1, y.2))
  have hsum : ∀ f : WCell P τ → Q → F2, ((waitsOf P τ y.1).map f).sum =
      ∑ w : WCell P τ, if wprev P τ w = y.1 then f w else 0 := fun f => by
    rw [waitsOf, Finset.sum_map_toList, Finset.sum_filter]
  have hs : gStep (β (.inl y.1)) (h (.inl y.1)) (ph (.inl y.1)) y.2 (wmerge G y.1)
    (V.x, V.z) = _ := gStep_add (β (.inl y.1)) (h (.inl y.1)) (ph (.inl y.1)) y.2 (G (.inl y.1))
    (∑ w : WCell P τ, if wprev P τ w = y.1 then (G (.inr w)).xb + (G (.inr w)).xa else 0)
    (∑ w : WCell P τ, if wprev P τ w = y.1 then (G (.inr w)).zb + (G (.inr w)).za else 0)
    (V.x, V.z)
  refine ⟨fun s => (h1 s).trans ?_, fun s => (h2 s).trans ?_, h3.trans ?_, h4.trans ?_⟩
  · simp only [gSt, hs, hx, hz, Function.update_apply, Sum.inl.injEq, hc]
  · simp only [gSt, hs, hx, hz, Function.update_apply, Sum.inl.injEq, ha]
  · simp only [gSt, hs, hx, hz, hsum]
  · simp only [gSt, hs, hx, hz, hsum]

/-- **The frame along the program with the waits after their locations** is the frame of the
moved faults along the program, on the cells of the program and on the qubits. -/
theorem agree_gprog {β h ph : L ⊕ WCell P τ → Bool} (hh : ∀ w, h (.inr w) = false)
    (hp : ∀ w, ph (.inr w) = false) (G : L ⊕ WCell P τ → GFault Q) (Y : List (L × Op Q)) :
    ∀ {W : BFr (L ⊕ WCell P τ) Q} {V : BFr L Q}, BFr.AgreeC W V →
      BFr.AgreeC (gRun β h ph G (Y.flatMap fun x => (Sum.inl x.1, x.2) ::
          (waitsOf P τ x.1).map fun w => (Sum.inr w, Op.wait w.val.2)) W)
        (gRun (fun l => β (.inl l)) (fun l => h (.inl l)) (fun l => ph (.inl l))
          (wmerge G) Y V) := by
  simp only [gRun_eq_foldl]
  induction Y with
  | nil => exact fun hWV => hWV
  | cons y Y ih =>
    intro W V hWV
    rw [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_cons]
    refine ih ?_
    rw [← gRun_eq_foldl]
    exact agree_step hh hp G y hWV

/-- **The frame of the filled program with Pauli faults on the qubits of its locations** is, on
the cells of the program and on the qubits, the frame of the program with the faults of the
waits moved to the attributed locations. -/
theorem agree_wprog (hτ : IsSched P τ) (hP : (P.map Prod.fst).Nodup)
    {β h ph : L ⊕ WCell P τ → Bool} (hh : ∀ w, h (.inr w) = false) (hp : ∀ w, ph (.inr w) = false)
    {G : L ⊕ WCell P τ → GFault Q} (hG : ∀ e ∈ wprog P τ, G e.1 ∈ gLocal (opSupp e.2))
    {W : BFr (L ⊕ WCell P τ) Q} {V : BFr L Q} (hWV : BFr.AgreeC W V) :
    BFr.AgreeC (gRun β h ph G (wprog P τ) W)
      (gRun (fun l => β (.inl l)) (fun l => h (.inl l)) (fun l => ph (.inl l))
        (wmerge G) P V) := by
  rw [gRun_wprog_eq hτ hP hh hp hG]
  exact agree_gprog hh hp G P hWV

end Waits

/-! ### The filled program of one level -/

/-- **The faults of the waits moved to the locations they are attributed to**: at a location
of `FT(E)`, its own fault, with the operators before and after every wait attributed to it
added after it. -/
noncomputable def waitMerge (E : STower.Circuit Out) (σ : E.L → ℕ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) : (sft E.fixC).L → GFault (sft E.fixC).Q :=
  fun s =>
    ⟨(G (.inl s)).xb, (G (.inl s)).zb,
      (G (.inl s)).xa + ∑ w : WCell (sft E.fixC).prog (sftTime E.fixC σ),
        if wprev (sft E.fixC).prog (sftTime E.fixC σ) w = s then
          (G (.inr w)).xb + (G (.inr w)).xa else 0,
      (G (.inl s)).za + ∑ w : WCell (sft E.fixC).prog (sftTime E.fixC σ),
        if wprev (sft E.fixC).prog (sftTime E.fixC σ) w = s then
          (G (.inr w)).zb + (G (.inr w)).za else 0,
      (G (.inl s)).flip⟩

-- The support does not depend on `σ` being a schedule.
set_option linter.unusedVariables false in
/-- **The moved faults are supported on the attributed locations.** -/
theorem gSupp_waitMerge (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    {Φ : Finset (ftW E σ).L} {G : (ftW E σ).L → GFault (ftW E σ).Q}
    (hG : GSupp (ftW E σ) Φ G) :
    GSupp (sft E.fixC) (Φ.image (wattr (sft E.fixC).prog (sftTime E.fixC σ)))
      (waitMerge E σ G) := by
  have hG' : ∀ e ∈ (ftW E σ).prog, (e.1 ∉ Φ → G e.1 = GFault.one _) ∧
      G e.1 ∈ gLocal (opSupp e.2) := fun e he => ⟨(hG e he).1, hG.mem_gLocal he⟩
  intro x hx
  have h := wmerge_supp (P := (sft E.fixC).prog) (τ := sftTime E.fixC σ) (sft E.fixC).nodup hG' hx
  exact ⟨h.1, fun _ => h.2⟩

/-- **The frame of the moved faults of a supported pattern** is that of the filled program on
the cells of `FT(E)` and on the qubits: between a wait and the last location before it on its
qubit no location acts on that qubit. -/
theorem gfr_waitMerge_of_gSupp (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    {Φ : Finset (ftW E σ).L} {G : (ftW E σ).L → GFault (ftW E σ).Q}
    (hG : GSupp (ftW E σ) Φ G) :
    (∀ s, (gfr (ftW E σ) G).c (.inl s) = (gfr (sft E.fixC) (waitMerge E σ G)).c s) ∧
    (∀ s, (gfr (ftW E σ) G).a (.inl s) = (gfr (sft E.fixC) (waitMerge E σ G)).a s) ∧
    (gfr (ftW E σ) G).x = (gfr (sft E.fixC) (waitMerge E σ G)).x ∧
    (gfr (ftW E σ) G).z = (gfr (sft E.fixC) (waitMerge E σ G)).z :=
  agree_wprog (isSched_sftTime _ _ (isSched_fixC hσ)) (sft E.fixC).nodup (fun _ => rfl)
    (fun _ => rfl) (fun _ he => hG.mem_gLocal he) ⟨fun _ => rfl, fun _ => rfl, rfl, rfl⟩

-- SKEL unit=g15.ld_wait size=M route=commute gRun steps on disjoint qubits along wprog (IsSched)
/-- **The frame of the moved faults** is that of the filled program on the cells of `FT(E)` and
on the qubits: between a wait and the last location before it on its qubit no location acts
on that qubit. -/
theorem gfr_waitMerge (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    (G : (ftW E σ).L → GFault (ftW E σ).Q) :
    (∀ s, (gfr (ftW E σ) G).c (.inl s) = (gfr (sft E.fixC) (waitMerge E σ G)).c s) ∧
    (∀ s, (gfr (ftW E σ) G).a (.inl s) = (gfr (sft E.fixC) (waitMerge E σ G)).a s) ∧
    (gfr (ftW E σ) G).x = (gfr (sft E.fixC) (waitMerge E σ G)).x ∧
    (gfr (ftW E σ) G).z = (gfr (sft E.fixC) (waitMerge E σ G)).z := by
  sorry

/-- The readings of a frame in the basis of the decoder depend only on its bits at the cells of
`FT(E)` and at the qubits: at a shift `W.sh 0` and at the words of the blocks. -/
theorem read_congr_sft (E : STower.Circuit Out) (σ : E.L → ℕ)
    {W W' : BFr (ftW E σ).L (ftW E σ).Q} (hc : ∀ s, W.c (.inl s) = W'.c (.inl s))
    (ha : ∀ s, W.a (.inl s) = W'.a (.inl s)) (hx : W.x = W'.x) (hz : W.z = W'.z) :
    Dread E σ W = Dread E σ W' ∧ Sread E σ W = Sread E σ W' := by
  have hsh : ∀ s, (W.sh 0).1 (.inl s) = (W'.sh 0).1 (.inl s) := fun s => congrArg (0 + ·) (hc s)
  have hsx : (W.sh 0).2 = (W'.sh 0).2 := congrArg (0 + ·) hx
  have hrec : regRec (ftW E σ).prog (W.sh 0).1 = regRec (ftW E σ).prog (W'.sh 0).1 := by
    refine regRec_congr_of_meas _ fun x hx q hq => ?_
    rcases mem_wprog.mp hx with ⟨y, -, rfl⟩ | ⟨w, rfl⟩
    · exact hsh _
    · exact absurd hq (by simp)
  have hS : recS E σ (W.sh 0) = recS E σ (W'.sh 0) := funext fun s => congrFun hrec _
  have hd : ∀ i, (starFam E σ).d i (W.sh 0) = (starFam E σ).d i (W'.sh 0) := by
    rintro (l | q)
    · have hw : prepWord E σ l.val (W.sh 0) = prepWord E σ l.val (W'.sh 0) :=
        funext fun i => hsh _
      simp only [starFam, Sum.elim_inl, liveDec, decP, trkBefore, hrec, hS, hw]
    · have hw : dataWord E σ q (W.sh 0) = dataWord E σ q (W'.sh 0) :=
        funext fun i => by rw [dataWord, dataWord, hsx]
      simp only [starFam, Sum.elim_inr, trkEnd, hS, hw]
  have he : ∀ i, (starFam E σ).e i (W.sh 0) = (starFam E σ).e i (W'.sh 0) := by
    rintro (l | q)
    · simp only [starFam, Sum.elim_inl, liveEst, trkBefore, hS]
    · simp only [starFam, Sum.elim_inr, trkEnd, hS]
  have hw : ∀ i, W.word E σ i = W'.word E σ i := by
    rintro (l | q)
    · funext j
      rcases liveCell_eq E σ l.val with h | h <;>
        simp only [BFr.word, Sum.elim_inl, h, measCell, prepCell] <;> exact ha _
    · simp only [BFr.word, Sum.elim_inr, hz]
  exact ⟨funext hd, funext fun i => by simp only [Sread, he, hw]⟩

/-- **The readings of a frame in the basis of the decoder depend only on the bits of the cells
of `FT(E)` and of the qubits.** -/
theorem read_toB_congr (E : STower.Circuit Out) (σ : E.L → ℕ)
    {W W' : BFr (ftW E σ).L (ftW E σ).Q} (hc : ∀ s, W.c (.inl s) = W'.c (.inl s))
    (ha : ∀ s, W.a (.inl s) = W'.a (.inl s)) (hx : W.x = W'.x) (hz : W.z = W'.z) :
    Dread E σ (W.toB E σ) = Dread E σ (W'.toB E σ) ∧
      Sread E σ (W.toB E σ) = Sread E σ (W'.toB E σ) := by
  have hm : ∀ l i, W.c (measCell E σ l i) = W'.c (measCell E σ l i) := fun l i => hc _
  refine read_congr_sft E σ (fun s => ?_) (fun s => ?_) ?_ ?_
  · simp only [BFr.toB, hc, ha]
  · simp only [BFr.toB, hc, ha, mPh, hx, hz]
  · have h : mCopy E σ W.c = mCopy E σ W'.c := funext fun u => by simp only [mCopy, hm]
    simp only [BFr.toB, h, hx]
  · have h : mZ E σ W.c = mZ E σ W'.c := funext fun u => by simp only [mZ, hm]
    simp only [BFr.toB, h, hz]

/-- **The readings of a pattern of the filled program are those of a pattern of `FT(E)`**
supported on the attributed locations. -/
theorem exists_sft_fault (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    {Φ : Finset (ftW E σ).L} {G : (ftW E σ).L → GFault (ftW E σ).Q}
    (hG : GSupp (ftW E σ) Φ G) :
    ∃ G₁ : (sft E.fixC).L → GFault (sft E.fixC).Q,
      GSupp (sft E.fixC) (Φ.image (wattr (sft E.fixC).prog (sftTime E.fixC σ))) G₁ ∧
      Dread E σ (bfr E σ G) = Dread E σ ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ) ∧
      Sread E σ (bfr E σ G) = Sread E σ ((liftSft E σ (gfr (sft E.fixC) G₁)).toB E σ) := by
  obtain ⟨hc, ha, hx, hz⟩ := gfr_waitMerge_of_gSupp E σ hσ hG
  exact ⟨waitMerge E σ G, gSupp_waitMerge E σ hσ hG,
    read_toB_congr E σ (W' := liftSft E σ (gfr (sft E.fixC) (waitMerge E σ G))) hc ha hx hz⟩

end QHam
