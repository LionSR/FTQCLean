/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.Procedures

/-!
# Clean rectangles on a data block and work blocks

Factorization of a clean rectangle on arbitrary inputs, the removal of the work blocks, and the
spread of a fault in the preparation, the gate or the release.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder
open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

/-!
## Routing one data block and the remaining work blocks
-/

section

def blocksPort (Q A S : Ports) : Network.Layout Q (Wire A (words S Q)) :=
  ⟨grid A S, collect A S Q⟩

def turnRows (Q A S : Ports) :
    Wiring (blocksPort Q A S) ((Network.Script.bus Q S).many A) where
  ports := Equiv.prodComm _ _
  basis := Equiv.refl _
  law _ _ := rfl

variable [Fintype D] [DecidableEq D]

def vacancies (Q : Ports) (D : Type) [Fintype D] [DecidableEq D] :
    Wiring (Network.Layout.nil Q) ((Network.Layout.nil Q).many D) where
  ports := ⟨Prod.fst, fun i => Empty.elim i, fun i => Empty.elim i.1, fun i => Empty.elim i⟩
  basis := ⟨fun _ _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩
  law _ i := Empty.elim i.1

def free (Q S : Ports) (D : Type) [Fintype D] [DecidableEq D] :
    Wiring (Network.Script.bus Q S) ((Network.Script.bus Q S).pair ((Network.Layout.nil Q).many D))
        :=
  (Wiring.addRight (Network.Script.bus Q S)).trans ((Wiring.refl _).pair (vacancies Q D))

def grouped (Q S : Ports) (e : A ≃ Unit ⊕ D) :
    Wiring (blocksPort Q A S) ((Network.Script.bus Q S).pair ((Network.Script.bus Q S).many D)) :=
  (turnRows Q A S).trans ((Wiring.reindex e (Network.Script.bus Q S)).trans
    ((Wiring.append Unit D (Network.Script.bus Q S)).trans
      ((Wiring.only (Network.Script.bus Q S)).pair (Wiring.refl _))))

end

/-!
## Parallel preparation and release with timed waits on the data
-/

section

variable [Nonempty S]

def wait (G : Alphabet Q) (S : Ports) [Nonempty S] (t : ℕ) :
    Program G.clocked (Network.Script.bus Q S) (Network.Script.bus Q S) :=
  ⟨passes (delayBlock G S) (t - 1), passes_timed (delayBlock_timed G S) _⟩

theorem wait_time {X Y : Type} {L : Network.Layout Q X}
    {N : Network.Layout Q Y} (P : Program G.clocked L N) :
    (wait G S P.time).time = P.time := by
  change (passes (delayBlock G S) (P.time - 1)).ticks = P.time
  rw [passes_time, delayBlock_ticks, mul_one, Nat.sub_add_cancel]
  exact P.net.ticks_pos

theorem wait_bound {M : Act Q S S} (h : (wait G S t).act n M) :
    LimitedSites M n := by
  obtain ⟨R, hr, rfl⟩ := h
  exact waits_limited (t - 1) hr

def erase (W : SetUp Q) (S : Ports) [Nonempty S] :
    Program (alphabet W).clocked (Network.Script.bus Q S) (Network.Layout.nil Q) :=
  ⟨(discardLine W S).wires (Panel.oneRow S).symm (emptyInput S).symm, discard_timed W S⟩

variable [Fintype D] [DecidableEq D] [Nonempty D]

def spreadOut {X Y : Type} {L : Network.Layout Q X} {N : Network.Layout Q Y}
    (P : Program G L N) (D : Type) [Fintype D] [DecidableEq D] [Nonempty D] :
    Program.Batch (fun _ : D => P) P.time :=
  Program.Batch.assemble _ (fun _ => rfl)

def seed (h : Definition20 G W S q ℓ) :
    Program G.clocked (Network.Layout.nil Q) (Network.Script.bus Q S) :=
  ⟨h.prepare, h.prepareSpread.choose⟩

def allocate (h : Definition20 G W S q ℓ) (e : A ≃ Unit ⊕ D) :
    Program G.clocked (Network.Script.bus Q S) (blocksPort Q A S) :=
  let v := (spreadOut (seed h) D).program
  ((wait G S v.time).par v (wait_time v)).route (free Q S D) (grouped Q S e)

def release (W : SetUp Q) (S : Ports) [Nonempty S] (e : A ≃ Unit ⊕ D) :
    Program (alphabet W).clocked (blocksPort Q A S) (Network.Script.bus Q S) :=
  let v := (spreadOut (erase W S) D).program
  ((wait (alphabet W) S v.time).par v (wait_time v)).route (grouped Q S e) (free Q S D)

def run (h : Definition20 G W S q ℓ) (g : W.letters) :
    Program G.clocked (blocksPort Q W.arity S) (blocksPort Q W.arity S) :=
  ⟨h.step g, h.step_timed g⟩

omit [Nonempty S] in
theorem run_act (h : Definition20 G W S q ℓ) (g : W.letters)
    {M : Act (words S Q) W.arity W.arity} (hm : (run h g).act n M) :
    ∃ R, Branch (h.step g) n R ∧ M = blocks R := hm

end

/-!
## Splitting the actual occurrences of the two outer layers
-/

section

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

theorem allocate_act (h : Definition20 G W S q ℓ) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire A (words S Q)) (Wire S Q) ℂ} (hm : (allocate h e).act n M) :
    ∃ (a : ℕ) (b : D → ℕ) (L : Act Q S S) (R : D → Act Q S start),
      a + ∑ j, b j = n ∧ LimitedSites L a ∧ (∀ j, Branch h.prepare (b j) (R j)) ∧
        ∀ x y, M x y =
          L (x (e.symm (.inl ()))) y *
            ∏ j, R j (x (e.symm (.inr j))) ((Network.Layout.nil Q).unpack.symm ()) := by
  obtain ⟨_, hx, rfl⟩ := Program.route_act hm
  obtain ⟨a, k, L, N, rfl, hl, hn, rfl⟩ := Program.par_act hx
  obtain ⟨b, R, rfl, hb, rfl⟩ := (spreadOut (seed h) D).factors hn
  choose T ht he using hb
  refine ⟨a, b, L, T, rfl, wait_bound hl, ht, ?_⟩
  rw [funext he]
  intro x y
  rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.piKron_apply]
  rfl

theorem release_act (W : SetUp Q) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire A (words S Q)) ℂ} (hm : (release W S e).act n M) :
    ∃ (a : ℕ) (L : Act Q S S) (R : D → Wire S Q → ℂ),
      a ≤ n ∧ LimitedSites L a ∧
        ∀ x y, M x y = L x (y (e.symm (.inl ()))) * ∏ j, R j (y (e.symm (.inr j))) := by
  obtain ⟨_, hx, rfl⟩ := Program.route_act hm
  obtain ⟨a, k, L, N, rfl, hl, hn, rfl⟩ := Program.par_act hx
  obtain ⟨b, R, rfl, _, rfl⟩ := (spreadOut (erase W S) D).factors hn
  refine ⟨a, L, fun j => R j (), Nat.le_add_right _ _, wait_bound hl, ?_⟩
  intro x y
  rw [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.piKron_apply]
  rfl

omit [Nonempty S] in
theorem blank_column {L : Act Q S start} {o : Q} (h : L ∈ blanks c o n) :
    ∃ T ∈ sector c n, L = T * loadWord (A := one) (fun _ => o) := by
  refine Submodule.span_induction (p := fun M _ =>
    ∃ T ∈ sector c n, M = T * loadWord (A := one) (fun _ => o))
    (fun _ hx => hx) ⟨0, Submodule.zero_mem _, by simp⟩ ?_ ?_ h
  · rintro _ _ _ _ ⟨T, ht, rfl⟩ ⟨U, hu, rfl⟩
    exact ⟨T + U, Submodule.add_mem _ ht hu, (Matrix.add_mul _ _ _).symm⟩
  rintro a _ _ ⟨T, ht, rfl⟩
  exact ⟨a • T, Submodule.smul_mem _ a ht, (Matrix.smul_mul _ _ _).symm⟩

end

/-!
## Factoring matrix entries on the distinguished wire
-/

section

variable (e : A ≃ Unit ⊕ D)

def bundle {Z : Type} (x : Z) (y : D → Z) : A → Z :=
  Sum.elim (fun _ => x) y ∘ e

@[simp] theorem bundle_data {Z : Type} (x : Z) (y : D → Z) :
    bundle e x y (e.symm (.inl ())) = x := by simp [bundle]

@[simp] theorem bundle_other {Z : Type} (x : Z) (y : D → Z) (j : D) :
    bundle e x y (e.symm (.inr j)) = y j := by simp [bundle]

theorem bundle_all {Z : Type} (x : Z) (y : D → Z) (P : Z → Prop)
    (hx : P x) (hy : ∀ j, P (y j)) : ∀ i, P (bundle e x y i) := by
  intro i
  obtain ⟨u | j, rfl⟩ := e.symm.surjective i
  · cases u
    simpa only [bundle_data] using hx
  simpa only [bundle_other] using hy j

variable [Fintype D]

theorem split_product (f : A → ℂ) :
    (∏ i, f i) = f (e.symm (.inl ())) * ∏ j, f (e.symm (.inr j)) := by
  rw [← Equiv.prod_comp e.symm f, Fintype.prod_sum_type]
  rw [Fintype.prod_unique]

variable {Z : Type}

def join (L : Matrix X Z ℂ) (R : D → X → ℂ) : Matrix (Wire A X) Z ℂ :=
  Matrix.of fun x y => L (x (e.symm (.inl ()))) y * ∏ j, R j (x (e.symm (.inr j)))

theorem prod_join (L : Matrix X Z ℂ) (R : D → X → ℂ) (x : Wire A X) (y : Z) :
    (∏ i, bundle e (fun t => L t y) R i (x i)) = join e L R x y := by
  rw [split_product e]
  simp only [bundle_data, bundle_other, join, Matrix.of_apply]

theorem join_mul [Fintype Z] (L : Matrix X Z ℂ) (R : D → X → ℂ) (N : Matrix Z J ℂ) :
    join e L R * N = join e (L * N) R := by
  ext x y
  rw [Matrix.mul_apply, join, join, Matrix.of_apply, Matrix.mul_apply, sum_mul]
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

end

section

variable [Fintype D] (e : A ≃ Unit ⊕ D) {Z : Type}

/-!
## Independent actions at preparation and release
-/

theorem left_join (K : A → Mat X Y) (L : Matrix Y Z ℂ) (R : D → Y → ℂ) :
    bank K * join e L R = join e (K (e.symm (.inl ())) * L)
      (fun j => (K (e.symm (.inr j))).mulVec (R j)) := by
  ext x y
  let v := bundle e (fun t => L t y) R
  let f := fun (i : A) (t : Y) => K i (x i) t * v i t
  have hh : (bank K * join e L R) x y = ∏ i, ∑ t : Y, f i t := by
    rw [Matrix.mul_apply, Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    unfold f v
    rw [prod_mul_distrib, prod_join e]
    rfl
  rw [hh, split_product e]
  simp only [f, v, bundle_data, bundle_other, join, Matrix.of_apply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem right_join (K : A → Mat Y X) (L : Matrix Y Z ℂ) (R : D → Y → ℂ) :
    (join e L R)ᵀ * bank K = (join e ((K (e.symm (.inl ())))ᵀ * L)
      (fun j => ((K (e.symm (.inr j)))ᵀ).mulVec (R j)))ᵀ := by
  have h : bank K = (bank fun i => (K i)ᵀ)ᵀ := by
    ext x y
    rfl
  rw [h, ← Matrix.transpose_mul, left_join]

/-!
## Selection of the distinguished factor by the other rows
-/

def entry (o : Q) : Matrix (Wire A Q) Q ℂ :=
  join e 1 (fun _ x => if x = o then 1 else 0)

def exit (v : D → Q → ℂ) : Matrix Q (Wire A Q) ℂ :=
  (join e 1 v)ᵀ

theorem entry_mul (K : A → Mat X Q) (o : Q) (L : Matrix Q Z ℂ) :
    bank K * entry e o * L = join e (K (e.symm (.inl ())) * L)
      (fun j t => K (e.symm (.inr j)) t o) := by
  rw [entry, left_join, Matrix.mul_one, join_mul]
  congr 1
  funext j t
  simp [Matrix.mulVec, dotProduct]

theorem exit_mul (K : A → Mat Y X) (L : Matrix Y Z ℂ) (R : D → Y → ℂ) :
    ∃ V : D → X → ℂ,
      (join e L R)ᵀ * bank K = Lᵀ * K (e.symm (.inl ())) * exit e V := by
  rw [right_join]
  refine ⟨fun j => ((K (e.symm (.inr j)))ᵀ).mulVec (R j), ?_⟩
  rw [exit, ← Matrix.transpose_transpose (Lᵀ * K (e.symm (.inl ()))),
    ← Matrix.transpose_mul, join_mul, Matrix.one_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose]

theorem exit_entry (v : D → Q → ℂ) (o : Q) :
    exit e v * entry e o = (∏ j, v j o) • (1 : Mat Q Q) := by
  ext x y
  let L : A → Q → ℂ := bundle e (fun t => if t = x then 1 else 0) v
  let R : A → Q → ℂ :=
    bundle e (fun t => if t = y then 1 else 0) (fun _ t => if t = o then 1 else 0)
  have he : (exit e v * entry e o) x y =
      ∏ i : A, ∑ t : Q, L i t * R i t := by
    rw [Matrix.mul_apply, Fintype.prod_sum]
    refine sum_congr rfl fun z _ => ?_
    have h₁ := prod_join e (1 : Mat Q Q) v z x
    have h₂ := prod_join e (1 : Mat Q Q) (fun _ t => if t = o then 1 else 0) z y
    rw [prod_mul_distrib]
    exact (congrArg₂ (· * ·) h₁ h₂).symm
  rw [he, split_product e]
  simp [L, R, Matrix.one_apply, mul_comm, eq_comm]

end

/-!
## Handling the work states as actual columns of the code
-/

section

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

theorem opening (h : Definition20 G W S q ℓ) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire A (words S Q)) (Wire S Q) ℂ} (hm : (allocate h e).act n M)
    (hq : n * ℓ ≤ q) :
    ∃ (L : Act Q S S) (R : D → Act Q S one),
      LimitedSites L n ∧ (∀ j, R j ∈ sector h.code (n * ℓ)) ∧
        M = join (X := words S Q) e L (fun j t => outputBlock (R j) t W.blank) := by
  obtain ⟨a, b, L, R, rfl, hl, hr, he⟩ := allocate_act h hm
  obtain ⟨s, hs, hL⟩ := hl
  have hb (j : D) : b j ≤ a + ∑ i, b i :=
    (single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
      (Nat.le_add_left _ _)
  choose T ht heq using fun j =>
    blank_column (h.prepare_branch (Nat.mul_le_mul_right ℓ (hb j)) hq (hr j))
  refine ⟨L, T, ⟨s, hs.trans (Nat.le_add_right _ _), hL⟩, ht, ?_⟩
  ext x y
  erw [he, join, Matrix.of_apply]
  refine congrArg (_ * ·) (prod_congr rfl fun j _ => ?_)
  rw [heq]
  exact Entrance.mul_word (T j) _ _ _

theorem closing (W : SetUp Q) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire A (words S Q)) ℂ} (hm : (release W S e).act n M)
    (K : A → Mat (words S Q) Q) :
    ∃ (L : Act Q S S) (v : D → Q → ℂ), LimitedSites L n ∧
      M * bank K = (show Mat (words S Q) (words S Q) from L) *
        K (e.symm (.inl ())) * exit e v := by
  obtain ⟨a, L, R, ha, ⟨s, hs, hL⟩, he⟩ := release_act W hm
  have hv : M = (join (X := words S Q) e Lᵀ R)ᵀ := Matrix.ext he
  obtain ⟨v, h⟩ := exit_mul e K Lᵀ R
  exact ⟨L, v, ⟨s, hs.trans ha, hL⟩, by erw [hv, h, Matrix.transpose_transpose]; rfl⟩

end

/-!
## Exact support charges at the input of the first corrected gate
-/

section

variable [Fintype D]

def insertWord (e : A ≃ Unit ⊕ D) (o : Q) : Matrix (Wire A Q) (Wire one Q) ℂ :=
  entry e o * inputBlock (1 : Act Q one one)

theorem joined_bank (e : A ≃ Unit ⊕ D) (o : Q) (L : Act Q S one) (R : D → Act Q S one) :
    join (X := words S Q) e L (fun j t => outputBlock (R j) t o) =
      bank (fun i => outputBlock (bundle e L R i)) * insertWord e o := by
  have he : outputBlock L * inputBlock (1 : Act Q one one) =
      (show Matrix (words S Q) (Wire one Q) ℂ from L) :=
    (Matrix.submatrix_mul_equiv L (1 : Act Q one one) (Equiv.refl _)
      (oneBasis Q).symm (Equiv.refl _)).trans (Matrix.mul_one L)
  erw [insertWord, ← Matrix.mul_assoc, entry_mul, bundle_data, he]
  simp only [bundle_other]
  rfl

variable [DecidableEq D] [Nonempty D] [Nonempty S]

theorem entering (h : Definition20 G W S q ℓ) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire A (words S Q)) (Wire S Q) ℂ} (hm : (allocate h e).act n M)
    (hq : n * ℓ ≤ q) {T : Act Q S one} (ht : T ∈ sector h.code k) :
    ∃ (Y : A → Act Q S one) (w : A → ℕ),
      (∀ i, Y i ∈ sector h.code (w i)) ∧
      (∀ i, w i ≤ max (n + k) (n * ℓ)) ∧
      (n = 0 → ∑ i, w i = k) ∧
      M * T = bank (fun i => outputBlock (Y i)) * insertWord e W.blank := by
  obtain ⟨L, R, hl, hr, rfl⟩ := opening h hm hq
  refine ⟨bundle e (L * T) R, bundle e (n + k) (fun _ => n * ℓ), ?_,
    bundle_all e _ _ (fun n => n ≤ _) (le_max_left _ _) (fun _ => le_max_right _ _), ?_, ?_⟩
  · intro i
    obtain ⟨a | j, rfl⟩ := e.symm.surjective i
    · cases a
      rw [bundle_data, bundle_data]
      exact hl.act ht le_rfl
    rw [bundle_other, bundle_other]
    exact hr j
  · intro he
    rw [← Equiv.sum_comp e.symm, Fintype.sum_sum_type, Fintype.sum_unique]
    simp [he, bundle]
  erw [join_mul, joined_bank]
  rfl

end

/-!
## Exact factorization of a clean rectangle on the entire input space
-/

section

def encoded (c : Code Q S) (A : Ports) : Matrix (Wire A (words S Q)) (Wire A Q) ℂ :=
  bank (fun _ : A => outputBlock c.embed)

variable (h : Definition20 G W S q ℓ)

theorem clean_procedure (g : W.letters) {M : Act Q (grid W.arity S) (grid W.arity S)}
    (hm : Branch (h.procedure g) 0 M) :
    ∃ z : ℂ, blocks M * encoded h.code W.arity =
      z • (encoded h.code W.arity * g.val.val) := by
  obtain ⟨j, rfl⟩ := clean_branch hm
  let V := h.code.columns W.arity * g.val.val
  let L := Submodule.span ℂ ({V} : Set (Act Q (grid W.arity S) W.arity))
  have he := channel_span (h.realizes g).channel (U := L)
    (fun _ => Submodule.subset_span (Set.mem_singleton _)) (j, ())
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp he
  change z • (h.code.columns W.arity * g.val.val) =
    (h.procedure g).ideal.op j * h.code.columns W.arity at hz
  have hh := congrArg groupOutputs hz.symm
  rw [group_mul, group_columns] at hh
  refine ⟨z, hh.trans ?_⟩
  rw [← show groupOutputs (h.code.columns W.arity) = encoded h.code W.arity from
    group_columns _ _, ← group_right]
  rfl

theorem clean_run (g : W.letters) {M : Act (words S Q) W.arity W.arity}
    (hm : (run h g).act 0 M) :
    ∃ (L : W.arity → Act Q one S) (z : ℂ), (∀ i, Reads h.code q (L i)) ∧
      M = z • (encoded h.code W.arity * g.val.val * bank (fun i => inputBlock (L i))) := by
  let _ := h.universal.fan_in
  let _ := h.universal.alphabet_size
  obtain ⟨_, ⟨a, b, X, Y, hab, hx, hy, rfl⟩, rfl⟩ := run_act h g hm
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
  obtain ⟨w, U, hw, hu, he⟩ := (parallel_runs h.recovery W.arity).split hx
  have hz (i : W.arity) : w i = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hw.le)
  choose L hl hL using fun i => clean_reset h.corrects h.range le_rfl (hz i ▸ hu i :
    Branch h.recovery 0 (U i))
  obtain ⟨z, hz'⟩ := clean_procedure h g hy
  refine ⟨L, z, hl, ?_⟩
  have hU : bank (Q := words S Q) (X := words S Q) U =
      encoded h.code W.arity * bank (fun i => inputBlock (L i)) := by
    rw [encoded, bank_mul, funext hL]
    exact congrArg bank (funext fun i => (block_product _ _).symm)
  rw [blocks_mul, he, hU, ← Matrix.mul_assoc, hz', Matrix.smul_mul]

end

/-!
## Successive channels on a logical column with a bounded error on each block
-/

section

def ray (E : Act Q A A) : Space Q A A :=
  Submodule.span ℂ ({E} : Set (Act Q A A))

theorem ray_mem (E : Act Q A A) : E ∈ ray E :=
  Submodule.subset_span (Set.mem_singleton _)

theorem sent_exact {M : Matrix (Wire A (words S Q)) (Wire A Q) ℂ}
    {E : Act Q A A} (hz : ∃ z : ℂ, M = z • (encoded c A * E)) (k : ℕ) :
    M ∈ (cut c k).sent (ray E) := by
  obtain ⟨z, rfl⟩ := hz
  exact Submodule.smul_mem _ z
    (Submodule.subset_span ⟨fun _ => outputBlock c.embed, E,
      fun _ => ⟨_, sector_own c k, rfl⟩, ray_mem E, rfl⟩)

variable (h : Definition20 G W S q ℓ)

theorem restored (g : W.letters) {M : Act (words S Q) W.arity W.arity}
    (hm : (run h g).act 0 M) {T : W.arity → Act Q S one} {w : W.arity → ℕ}
    (ht : ∀ i, T i ∈ sector h.code (w i)) (hw : ∀ i, w i ≤ q) :
    ∃ z : ℂ, M * bank (fun i => outputBlock (T i)) =
      z • (encoded h.code W.arity * g.val.val) := by
  obtain ⟨L, z, hl, rfl⟩ := clean_run h g hm
  have ha : Allows Scalar (Clean W.arity)
      (fun i => inputBlock (L i) * outputBlock (T i)) :=
    .clean fun i => (cut h.code q).pair ⟨_, hl i, rfl⟩
      ⟨T i, sector_mono h.code (hw i) (ht i), rfl⟩
  obtain ⟨y, he⟩ := scalar_bank ha
  refine ⟨z * y, ?_⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, bank_mul, he, Matrix.mul_smul, Matrix.mul_one, mul_smul]

end

/-!
## Eliminating the work columns after a clean leading recovery
-/

section

variable [Fintype D] (e : A ≃ Unit ⊕ D)

theorem prepend (o : Q) (M : Act Q one S) :
    insertWord e o * M =
      join e (inputBlock M) (fun _ x => if x = o then 1 else 0) := by
  have he : inputBlock (1 : Act Q one one) *
      (show Mat (words one Q) (words S Q) from M) = inputBlock M := by
    have hh := Matrix.submatrix_mul_equiv (1 : Act Q one one) M (oneBasis Q).symm
      (Equiv.refl _) (Equiv.refl _)
    rw [Matrix.one_mul] at hh
    exact hh
  erw [insertWord, Matrix.mul_assoc, he, entry, join_mul, Matrix.one_mul]

theorem sealed (L : A → Act Q one S) (hl : ∀ i, Reads c q (L i))
    (W : Act Q S S) (R : D → Act Q S one) (hr : ∀ j, R j ∈ sector c q) (o : Q) :
    ∃ z : ℂ, bank (fun i => inputBlock (L i)) *
      join (X := words S Q) e W (fun j t => outputBlock (R j) t o) =
      z • (insertWord e o * (L (e.symm (.inl ())) * W)) := by
  have he (j : D) : Scalar (inputBlock (L (e.symm (.inr j))) * outputBlock (R j)) :=
    (cut c q).pair ⟨_, hl _, rfl⟩ ⟨_, hr _, rfl⟩
  choose z hz using he
  refine ⟨∏ j, z j, ?_⟩
  have hW : inputBlock (L (e.symm (.inl ()))) *
      (show Mat (words S Q) (words S Q) from W) =
        inputBlock (L (e.symm (.inl ())) * W) :=
    Matrix.submatrix_mul_equiv _ _ (oneBasis Q).symm (Equiv.refl _) (Equiv.refl _)
  have heq (j : D) (x : Q) :
      (inputBlock (L (e.symm (.inr j)))).mulVec (fun y => outputBlock (R j) y o) x =
      z j * (if x = o then 1 else 0) := by
    have hv := congrArg (fun M : Mat Q Q => M x o) (hz j)
    exact hv
  erw [left_join, hW, prepend]
  ext x y
  erw [Matrix.smul_apply, smul_eq_mul]
  simp only [join, Matrix.of_apply, heq, prod_mul_distrib]
  exact mul_left_comm _ _ _

end

/-!
## The first rectangle keeps a logical read on an arbitrary incoming block
-/

section

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]
    (h : Definition20 G W S q ℓ)

def first (e : W.arity ≃ Unit ⊕ D) (g : W.letters) :=
  (allocate h e).seq (run h g)

theorem first_clean {e : W.arity ≃ Unit ⊕ D} {g : W.letters}
    {M : Matrix (Wire W.arity (words S Q)) (Wire S Q) ℂ}
    (hm : (first h e g).act 0 M) :
    ∃ (L : Act Q one S), Reads h.code q L ∧
      M = encoded h.code W.arity * g.val.val * insertWord e W.blank * L := by
  obtain ⟨a, b, N, K, hab, hn, hk, rfl⟩ := Program.seq_act hm
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
  obtain ⟨Z, R, hz, hr, rfl⟩ := opening h hn (by simp)
  obtain ⟨L, v, hl, rfl⟩ := clean_run h g hk
  obtain ⟨z, he⟩ := sealed e L hl Z R (fun j => sector_mono _ (by simp) (hr j)) W.blank
  refine ⟨(v * z) • (L (e.symm (.inl ())) * Z), ?_, ?_⟩
  · intro T ht
    obtain ⟨u, hu⟩ := hl (e.symm (.inl ())) _ (hz.act ht (by omega))
    exact ⟨(v * z) * u, by rw [Matrix.smul_mul, Matrix.mul_assoc, hu, smul_smul]⟩
  rw [Matrix.smul_mul, Matrix.mul_assoc, he, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, mul_smul]

end

/-!
## Applying Definition 17 to the whole occupied rectangle
-/

section

variable (h : Definition20 G W S q ℓ)

theorem rectangle_action (g : W.letters) :
    Performs (h.step g) (h.code.columns W.arity)
      (h.code.columns W.arity * g.val.val) := by
  intro M
  have he := LinearMap.congr_fun (h.step_encoded g) M
  rwa [KrausFamily.map_comp, KrausFamily.map_single, KrausFamily.map_single] at he

theorem disturbed (hl : 1 < ℓ) {g : W.letters}
    {M : Act (words S Q) W.arity W.arity} (hm : (run h g).act n M)
    {w : W.arity → ℕ} {Y : W.arity → Act Q S one} (hy : ∀ i, Y i ∈ sector h.code (w i))
    (hw : n + ∑ i, w i ≤ b) (hb : b * ℓ ≤ k) (hk : k ≤ q) :
    M * bank (fun i => outputBlock (Y i)) ∈ (cut h.code k).sent (ray g.val.val) := by
  let _ := h.universal.alphabet_size
  obtain ⟨P, hp, rfl⟩ := run_act h g hm
  have hn := (h.rectangleSpread hl g).columns (ray_mem _) (rectangle_action h g)
    hp hy hw (hb.trans hk)
  refine Submodule.span_mono ?_ hn
  rintro _ ⟨L, T, hL, hT, rfl⟩
  refine ⟨L, T, ?_, hT, rfl⟩
  intro i
  obtain ⟨R, hr, he⟩ := hL i
  exact ⟨R, sector_mono _ hb hr, he⟩

theorem disturbed_clean (hl : 1 < ℓ) {g : W.letters} (hn : n * ℓ ≤ q)
    {M : Act (words S Q) W.arity W.arity} (hm : (run h g).act n M) :
    M * encoded h.code W.arity ∈ (cut h.code (n * ℓ)).sent (ray g.val.val) := by
  refine disturbed h hl hm (Y := fun _ => h.code.embed) (w := fun _ => 0)
    (fun _ => sector_own _ _) (b := n) ?_ le_rfl hn
  simp

end

/-!
## One fault across the data wait, the work preparation and the first gate
-/

section

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]
    (h : Definition20 G W S q ℓ)

theorem forward (hl : 1 < ℓ) (hq : (k + 1) * ℓ ≤ q)
    {e : W.arity ≃ Unit ⊕ D} {g : W.letters}
    {M : Matrix (Wire W.arity (words S Q)) (Wire S Q) ℂ}
    (hn : n ≤ 1) (hm : (first h e g).act n M)
    {T : Act Q S one} (ht : T ∈ sector h.code k) :
    ∃ N ∈ (cut h.code q).sent (ray g.val.val), M * T = N * insertWord e W.blank := by
  obtain ⟨a, b, U, P, rfl, hu, hp, rfl⟩ := Program.seq_act hm
  have hh : k + 1 ≤ q := (Nat.le_mul_of_pos_right _ h.positive).trans hq
  have hb : a * ℓ ≤ q :=
    (Nat.mul_le_mul_right ℓ (show a ≤ 1 by omega)).trans
      (by rw [one_mul]; exact (Nat.le_mul_of_pos_left ℓ (Nat.succ_pos k)).trans hq)
  obtain ⟨Y, w, hy, hw, he, hj⟩ := entering h hu hb ht
  rw [Matrix.mul_assoc, hj, ← Matrix.mul_assoc]
  refine ⟨_, ?_, rfl⟩
  by_cases hz : b = 0
  · subst b
    exact sent_exact (restored h g hp hy fun i =>
      (hw i).trans (max_le (by omega) hb)) _
  exact disturbed h hl hp hy (by rw [he (by omega)]; omega) hq le_rfl

end

/-!
## Removing all work blocks and charging the final data wait
-/

section

theorem output_product (T : Act Q S one) :
    outputBlock T * inputBlock (1 : Act Q one one) =
      (show Matrix (words S Q) (Wire one Q) ℂ from T) :=
  (Matrix.submatrix_mul_equiv T (1 : Act Q one one) (Equiv.refl _)
    (oneBasis Q).symm (Equiv.refl _)).trans (Matrix.mul_one T)

theorem through_slot [Fintype D] (e : A ≃ Unit ⊕ D) (v : D → Q → ℂ) (o : Q)
    (T : Act Q S one) :
    outputBlock T * exit e v * insertWord e o =
      (∏ j, v j o) • (show Matrix (words S Q) (Wire one Q) ℂ from T) := by
  have hh : outputBlock T * exit e v * (entry e o * inputBlock (1 : Act Q one one)) =
      (∏ j, v j o) • (outputBlock T * inputBlock (1 : Act Q one one)) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (exit e v), exit_entry, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul]
  exact hh.trans (congrArg (fun M => (∏ j, v j o) • M) (output_product T))

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

theorem eject (W : SetUp Q) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire A (words S Q)) ℂ} (hm : (release W S e).act n M)
    {Y : A → Act Q S one} (hy : ∀ i, Y i ∈ sector c k) (hb : n + k ≤ b) :
    M * bank (fun i => outputBlock (Y i)) * insertWord e W.blank ∈ sector c b := by
  obtain ⟨L, v, hl, he⟩ := closing W hm (fun i => outputBlock (Y i))
  have hh : M * bank (fun i => outputBlock (Y i)) * insertWord e W.blank =
      (∏ j, v j W.blank) • (L * Y (e.symm (.inl ()))) := by
    erw [he, block_apply, through_slot]
    rfl
  rw [hh]
  exact Submodule.smul_mem _ _ (hl.act (hy _) hb)

end

/-!
## The range property through a clean last layer, with unrestricted logical inputs
-/

section

theorem sector_zero {T : Act Q S one} (ht : T ∈ sector c 0) :
    ∃ z : ℂ, T = z • c.embed := by
  let V := Submodule.span ℂ ({c.embed} : Set (Act Q S one))
  have hh : sector c 0 ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, hs, d, b, _, rfl⟩
    have he : s = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (Limited.card hs))
    subst s
    have hx : patch (siteSplit Q ∅) d b c.embed = c.embed := by
      ext x i
      have h (u : BadPart Q (∅ : Finset S)) : (siteSplit Q ∅ x).1 = u := by
        funext j
        exact False.elim ((notMem_empty _) j.property)
      simp only [patch, ← h d, ← h b, ite_true, Prod.mk.eta, Equiv.symm_apply_apply]
    rw [KrausFamily.single_op, hx]
    exact Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨z, he⟩ := Submodule.mem_span_singleton.mp (hh ht)
  exact ⟨z, he.symm⟩

theorem output_through (T : Act Q S one) (N : Matrix Q J ℂ) :
    outputBlock T * N = T * N.submatrix (oneBasis Q) id := by
  have he := Matrix.submatrix_mul_equiv T (N.submatrix (oneBasis Q) id)
    (Equiv.refl _) (oneBasis Q).symm (Equiv.refl _)
  simp only [Matrix.submatrix_submatrix, Equiv.self_comp_symm, Equiv.coe_refl,
    Function.id_comp, Matrix.submatrix_id_id] at he
  exact he

variable [Fintype D] [DecidableEq D] [Nonempty D] [Nonempty S]

theorem whole (W : SetUp Q) {e : A ≃ Unit ⊕ D}
    {M : Matrix (Wire S Q) (Wire A (words S Q)) ℂ} (hm : (release W S e).act 0 M)
    (c : Code Q S) :
    ∃ L : Matrix (Wire one Q) (Wire A Q) ℂ, M * encoded c A = c.embed * L := by
  obtain ⟨L, v, hl, he⟩ := closing W hm (fun _ => outputBlock c.embed)
  obtain ⟨z, hz⟩ := sector_zero (hl.act (sector_own c 0) le_rfl)
  refine ⟨z • (exit e v).submatrix (oneBasis Q) id, ?_⟩
  have hu : (show Mat (words S Q) (words S Q) from L) * outputBlock c.embed =
      z • outputBlock c.embed := by
    rw [block_apply, hz]
    rfl
  rw [hu, Matrix.smul_mul] at he
  have hh := output_through c.embed (exit e v)
  rw [Matrix.mul_smul]
  exact he.trans (congrArg (fun N => z • N) hh)

end

end Reserve

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
