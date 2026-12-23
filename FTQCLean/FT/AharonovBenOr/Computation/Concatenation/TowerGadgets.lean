/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.ParallelBranches
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SpreadOfSteps

/-!
# The gadgets of the tower code

The gate, preparation and decoding procedures of the tower code are
exact, and satisfy the spread conditions of Definition 20 of Aharonov
and Ben-Or, for gates in the form of the rectangle.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D F S X Y Z : Ports} {G H K : Alphabet Q} {J O : Type} {m k q ρ n r t : ℕ}

theorem hurt_rename (e : C ≃ A) {δ : A → Bool} {N : Act Q C C}
    (hn : N ∈ hurt Q fun x => δ (e x)) :
    ∃ M ∈ hurt Q δ, N = rename e e M := by
  suffices h : hurt Q (fun x => δ (e x)) ≤ route e e (hurt Q δ) by
    obtain ⟨M, hm, rfl⟩ := h hn
    exact ⟨M, hm, rfl⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, hl, rfl⟩
  have h := route_mem e e (hurt_bank (Q := Q) (Allows.reverse (d := e) hl))
  rw [rename_bank] at h
  have e₁ : (fun i => (L ∘ e.symm) (e i)) = L := funext fun i => congrArg L (e.symm_apply_apply i)
  rwa [e₁] at h

namespace ComputationCode

variable {c : Code Q S} {v : Script H S S}

theorem Finish.wires {z : Script G (region S r B) F} {p : F → B} {W : Act Q F B}
    (hz : Finish c v r z p W) (o : D ≃ F) :
    Finish c v r (z.wires (Equiv.refl _) o) (p ∘ o) (rename o (Equiv.refl _) W) where
  contained := hz.contained.rewire (Equiv.refl _) o (Function.Embedding.refl _) fun _ => rfl
  reads M hm := by
    obtain ⟨M, hm, rfl⟩ := hm
    refine Submodule.span_induction (p := fun M _ => rename o (Equiv.refl _) M ∈ _)
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ hx hy => Submodule.add_mem _ hx hy)
      (fun a _ _ hx => Submodule.smul_mem _ a hx) (hz.reads M hm)
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i, (rename_mul o (Equiv.refl _) (Equiv.refl _) W _).symm⟩

/-- An exact procedure after a perfect reading. -/
theorem reads_thenDo {u : Script G A B} {w : Script G B F} {W : Act Q B C} {W' : Act Q F C}
    {I : Type} {R : I → Act Q C A}
    (hu : ∀ M ∈ u.path fun _ => false, M ∈ Submodule.span ℂ {T | ∃ i, T = W * R i})
    (hw : Acts w (fun _ => false) W W') :
    ∀ M ∈ (u.thenDo w).path fun _ => false, M ∈ Submodule.span ℂ {T | ∃ i, T = W' * R i} := by
  intro M hm
  refine Submodule.span_le.mpr ?_ hm
  rintro _ ⟨T, hT, Y, hy, rfl⟩
  have h₂ := hw T hT 1 (one_hurt _)
  rw [Matrix.mul_one] at h₂
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp h₂
  have h₁ := hu Y hy
  change T * Y ∈ _
  rw [← Matrix.mul_one (T * Y)]
  refine span_between ?_ h₁
  rintro _ ⟨i, rfl⟩
  rw [← Matrix.mul_assoc, ← ha, Matrix.smul_mul, Matrix.mul_one]
  exact Submodule.smul_mem _ a (Submodule.subset_span ⟨i, rfl⟩)

/-- Moving the sites of a middle register does not change a product. -/
theorem rename_three (e : D ≃ B) (M : Act Q F B) (K : Act Q B B) (T : Act Q B X) :
    rename (Equiv.refl _) e M * (rename e e K * rename e (Equiv.refl _) T) = M * (K * T) := by
  rw [rename_mul, rename_mul]
  rfl

namespace Level

variable (L : Level G c m) [Nonempty S]

variable {u : Script G A B} {E : Act Q A X} {V : Act Q B X} {δ : A → Bool}

omit [Nonempty S] in
/-- A corrected step with few faults, on a word damaged on the sites of the marked blocks. -/
theorem front_branch [Nonempty Q] (t : ℕ) [Nonempty B] (hu : Acts u δ E V)
    {M : Act Q (region S (t + 1) B) (region S (t + 1) A)}
    (hm : Branch (compiled L.book (t + 1) u) n M) (hn : n < 2 ^ (t + 1))
    {K : Act Q (region S (t + 1) A) (region S (t + 1) A)}
    (hk : K ∈ hurt Q fun x => δ (root S (t + 1) A x))
    (i : (repeatedRead c L.recovery (t + 1) B).Index) :
    (repeatedRead c L.recovery (t + 1) B).op i * (M * (K * (c.deep (t + 1) A * E))) ∈
      Submodule.span ℂ {V} := by
  rw [← Matrix.mul_assoc K]
  exact L.step_branch t hu hm hn (damaged_input c 1 hk) i

/-! ### Gates -/

/-- The part of a gate before the last recovery. -/
def gateFront (t r : ℕ) (u : Script G A A) [Nonempty A] :
    Script G (grid A (region S (t + 1) (block S r))) (region S (t + 1) (region S (r + 1) A)) :=
  (compiled L.book (t + 1) (L.wrapped r u)).wires (towerSites S (t + 1) r A).symm (Equiv.refl _)

/-- The last recovery of a gate. -/
def gateBack (t r : ℕ) (A : Ports) [Nonempty A] :
    Script G (region S (t + 1) (region S (r + 1) A)) (grid A (region S (t + 1) (block S r))) :=
  let : Nonempty (region S (r + 1) A) := region_nonempty _
  (L.repair t (region S (r + 1) A)).wires (Equiv.refl _) (towerSites S (t + 1) r A).symm

/-- A gate on a register of blocks of the tower code. -/
def gateway (t r : ℕ) (u : Script G A A) [Nonempty A] :
    Script G (grid A (region S (t + 1) (block S r))) (grid A (region S (t + 1) (block S r))) :=
  (L.gateFront t r u).thenDo (L.gateBack t r A)

theorem gateFront_timed (t r : ℕ) {u : Script G A A} (hu : u.Timed) [Nonempty A] :
    (L.gateFront t r u).Timed :=
  compiled_timed L.schedule (t + 1) (L.wrapped_timed r hu)

theorem gateBack_timed (t r : ℕ) (A : Ports) [Nonempty A] : (L.gateBack t r A).Timed :=
  let : Nonempty (region S (r + 1) A) := region_nonempty _
  repair_timed L.schedule L.timed t (region S (r + 1) A)

theorem gateway_timed (t r : ℕ) {u : Script G A A} (hu : u.Timed) [Nonempty A] :
    (L.gateway t r u).Timed := ⟨L.gateFront_timed t r hu, L.gateBack_timed t r A⟩

theorem gateBack_finish [Nonempty Q] (t r : ℕ) (A : Ports) [Nonempty A] :
    Finish c L.recovery (t + 1) (L.gateBack t r A)
      (root S (t + 1) (region S (r + 1) A) ∘ (towerSites S (t + 1) r A).symm)
      (rename (towerSites S (t + 1) r A).symm (Equiv.refl _)
        (c.deep (t + 1) (region S (r + 1) A))) :=
  let : Nonempty (region S (r + 1) A) := region_nonempty _
  (L.repair_finish t (region S (r + 1) A)).wires _

/-- The first part of a gate, on a register with damaged blocks. -/
theorem gateFront_branch [Nonempty Q] [Nonempty A] {u : Script G A A} {V : Act Q A A}
    (hu : Acts u (fun _ => false) 1 V) {N : ℕ} (hn : n < 2 ^ (t + 1)) (hN : N < 2 ^ (r + 1))
    {M : Act Q (region S (t + 1) (region S (r + 1) A)) (grid A (region S (t + 1) (block S r)))}
    (hm : Branch (L.gateFront t r u) n M)
    {Y : Act Q (grid A (region S (t + 1) (block S r))) A}
    (hy : Y ∈ near (B := grid A (block S r)) (gridBlock A (root S (t + 1) (block S r))) N
      ((c.tower (t + 1) r).columns A))
    (i : (repeatedRead c L.recovery (t + 1) (region S (r + 1) A)).Index) :
    (repeatedRead c L.recovery (t + 1) (region S (r + 1) A)).op i * (M * Y) ∈
      Submodule.span ℂ {c.deep (r + 1) A * V} := by
  let : Nonempty (region S (r + 1) A) := region_nonempty _
  obtain ⟨M, hm, rfl⟩ := hm
  let e := towerSites S (t + 1) r A
  let e' : region S (r + 1) A ≃ grid A (block S r) := splitRegion S (r + 1) A A one (withOne A)
  induction hy using Submodule.span_induction with
  | zero => rw [Matrix.mul_zero, Matrix.mul_zero]; exact Submodule.zero_mem _
  | add X Y _ _ hx hy => rw [Matrix.mul_add, Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul a X _ hx => rw [Matrix.mul_smul, Matrix.mul_smul]; exact Submodule.smul_mem _ a hx
  | mem Y hY =>
    classical
    obtain ⟨D, hD, K, hK, rfl⟩ := hY
    let δ (a : region S (r + 1) A) : Bool := decide (e' a ∈ D)
    have hδ : (univ.filter fun a => δ a = true).card ≤ N := by
      refine le_trans ?_ hD
      rw [← card_map e'.toEmbedding]
      refine card_le_card fun b hb => ?_
      obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
      exact of_decide_eq_true (mem_filter.mp ha).2
    have hK' : K ∈ hurt Q fun y => δ (root S (t + 1) (region S (r + 1) A) (e.symm y)) := by
      refine hurt_mono (fun y hy => decide_eq_true ?_) hK
      have h₁ := root_split (t + 1) e' (e.symm y)
      have h₂ : gridBlock A (root S (t + 1) (block S r)) (e (e.symm y)) ∈ D := by
        rw [Equiv.apply_symm_apply]
        exact @of_decide_eq_true _ (_) hy
      exact Eq.subst (motive := (· ∈ D)) h₁.symm h₂
    obtain ⟨K, hk, rfl⟩ := hurt_rename
      (δ := fun x => δ (root S (t + 1) (region S (r + 1) A) x)) e.symm hK'
    rw [tower_columns, rename_three]
    exact L.front_branch t (L.wrapped_acts r hu (δ := δ) (hδ.trans_lt hN)) hm hn hk i

/-! ### Preparation -/

/-- The part of the preparation before the last recovery. -/
def prepareFront (t r : ℕ) (e : start ≃ region S (t + 1) (region S (r + 1) start))
    (u : Script G start one) : Script G start (region S (t + 1) (block S r)) :=
  (compiled L.book (t + 1) (L.step r u)).wires e (Equiv.refl _)

omit [Nonempty S] in
/-- All words on an empty register are proportional to the encoded one. -/
theorem empty_span [IsEmpty A] [IsEmpty B] {T U : Act Q A B} (hu : Uᴴ * U = 1) :
    T ∈ Submodule.span ℂ {U} := by
  have hx (x : Wire A Q) (y : Wire B Q) : U x y ≠ 0 := by
    intro h
    have h₁ : (Uᴴ * U) y y = 0 := by
      rw [Matrix.mul_apply]
      refine sum_eq_zero fun z _ => ?_
      rw [Subsingleton.elim z x, h, mul_zero]
    rw [hu, Matrix.one_apply_eq] at h₁
    exact one_ne_zero h₁
  let x : Wire A Q := isEmptyElim
  let y : Wire B Q := isEmptyElim
  refine Submodule.mem_span_singleton.mpr ⟨T x y / U x y, ?_⟩
  ext a b
  rw [Subsingleton.elim a x, Subsingleton.elim b y, Matrix.smul_apply, smul_eq_mul,
    div_mul_cancel₀ _ (hx x y)]

theorem prepareFront_branch [Nonempty Q] {e : start ≃ region S (t + 1) (region S (r + 1) start)}
    {u : Script G start one} {V : Act Q one start} (hu : Acts u (fun _ => false) 1 V)
    (hn : n < 2 ^ (t + 1)) {M : Act Q (region S (t + 1) (block S r)) start}
    (hm : Branch (L.prepareFront t r e u) n M) (T : Act Q start start)
    (i : (repeatedRead c L.recovery (t + 1) (block S r)).Index) :
    (repeatedRead c L.recovery (t + 1) (block S r)).op i * (M * T) ∈
      Submodule.span ℂ {c.deep (r + 1) one * V} := by
  obtain ⟨M, hm, rfl⟩ := hm
  have h₀ : IsEmpty start := ⟨fun x => Empty.elim x⟩
  have h₁ : IsEmpty (region S (t + 1) (region S (r + 1) start)) := e.symm.isEmpty
  let U : Act Q (region S (t + 1) (region S (r + 1) start)) start :=
    c.deep (t + 1) (region S (r + 1) start) * c.deep (r + 1) start
  have hU : Uᴴ * U = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (c.deep (t + 1) _),
      c.deep_gram, Matrix.one_mul, c.deep_gram]
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp
    (empty_span (T := rename e.symm (Equiv.refl _) T) hU)
  have hT : T = rename e (Equiv.refl _) (a • U) := by
    rw [ha]
    ext x y
    rw [Subsingleton.elim x isEmptyElim, Subsingleton.elim y isEmptyElim]
    exact congrArg₂ T (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  have h := L.front_branch (δ := fun _ => false) (K := 1) t (L.step_acts r hu) hm hn (one_hurt _) i
  rw [Matrix.one_mul, Matrix.mul_one] at h
  rw [hT, rename_mul, Matrix.mul_smul]
  exact (congrArg (· ∈ Submodule.span ℂ {c.deep (r + 1) one * V})
    (Matrix.mul_smul _ a (M * U))).mpr (Submodule.smul_mem _ a h)

/-! ### Decoding -/

/-- The part of the decoder before its last levels. -/
def decodeFront (d : Script G S S) (t r : ℕ) :
    Script G (region S (t + 1) (block S r)) (region S (t + 1) (block S r)) :=
  compiled L.book (t + 1) ((L.repair r one).thenDo (L.decoder d r one))

/-- The last levels of the decoder. -/
def decodeBack (d : Script G S S) (t r : ℕ) :
    Script G (region S (t + 1) (block S r)) (region S (t + 1) (block S r)) :=
  (L.repair t (block S r)).thenDo (L.decoder d t (block S r))

theorem decodeBack_finish [Nonempty Q] {d : Script G S S}
    (hd : Performs d c.embed (Code.repeat Q S)) (t r : ℕ) :
    Finish c L.recovery (t + 1) (L.decodeBack d t r) (root S (t + 1) (block S r))
      (fan Q (root S (t + 1) (block S r))) where
  contained := by
    obtain ⟨h₁, h₂⟩ := repair_blocks (v := L.recovery) L.schedule t (block S r)
    obtain ⟨h₃, h₄⟩ := L.decoder_blocks d t (block S r)
    exact h₁.sequence h₃ h₄
  reads M hm := reads_thenDo (u := L.repair t (block S r)) (w := L.decoder d t (block S r))
    (L.repair_finish t (block S r)).reads (L.decoder_acts hd t (block S r)) M hm

theorem decodeFront_branch [Nonempty Q] {d : Script G S S}
    (hd : Performs d c.embed (Code.repeat Q S)) (hn : n < 2 ^ (t + 1))
    {s : Finset (region S (t + 1) (block S r))} (hs : s.card < 2 ^ (r + 1))
    {M : Act Q (region S (t + 1) (block S r)) (region S (t + 1) (block S r))}
    (hm : Branch (L.decodeFront d t r) n M)
    {K : Act Q (region S (t + 1) (block S r)) (region S (t + 1) (block S r))}
    (hk : K ∈ hurt Q fun x => decide (x ∈ s))
    (i : (repeatedRead c L.recovery (t + 1) (block S r)).Index) :
    (repeatedRead c L.recovery (t + 1) (block S r)).op i *
      (M * (K * (c.tower (t + 1) r).embed)) ∈ Submodule.span ℂ {fan Q (root S (r + 1) one)} := by
  classical
  let T := s.image (root S (t + 1) (block S r))
  have hT : (univ.filter fun a => decide (a ∈ T) = true).card < 2 ^ (r + 1) := by
    refine lt_of_le_of_lt ?_ hs
    refine (card_le_card fun a ha => ?_).trans (card_image_le (f := root S (t + 1) (block S r)))
    exact of_decide_eq_true (mem_filter.mp ha).2
  exact L.front_branch t ((L.repair_acts r one hT).thenDo (L.decoder_acts hd r one)) hm hn
    (hurt_mono (fun x hx => decide_eq_true (mem_image_of_mem _ (of_decide_eq_true hx))) hk) i

end Level

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
