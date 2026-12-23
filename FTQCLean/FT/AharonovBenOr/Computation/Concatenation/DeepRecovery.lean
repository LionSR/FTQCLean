/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Cone
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.SparseFaults
import FTQCLean.FT.AharonovBenOr.Computation.Code.ParallelRuns

/-!
# Error correction of the concatenated code

The code of Definition 16 of Aharonov and Ben-Or encodes every site of
a code block again, `r` times. Reading a damaged word level by level
returns the logical state whenever fewer than `(ρ + 1) ^ r` sites are
damaged. The recovery of the concatenated code corrects all blocks of
the lower levels, runs the compiled recovery of the top level, and
corrects the blocks of the lower levels again. Its ideal operators
read a word perfectly and then encode the result.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G H : Alphabet Q} {J O : Type} {m k q ρ n : ℕ}

/-- The clean path operators are combinations of the ideal Kraus operators. -/
theorem Net.path_clean_le (u : Net G J A B) :
    u.path (fun _ => false) ≤ Submodule.span ℂ (Set.range u.ideal.op) := by
  induction u with
  | gate j g => exact le_rfl
  | thenDo u v hu hv =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    refine mul_spans ?_ (hv hm) (hu hn)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  | both u v hu hv =>
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hm, N, hn, rfl⟩
    refine beside_spans ?_ (hu hm) (hv hn)
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨(i, j), rfl⟩
  | wires u i o hu =>
    refine (Submodule.map_mono hu).trans ((Submodule.map_span_le _ _ _).mpr ?_)
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j, rfl⟩

theorem Net.path_forget (u : Net G J A B) :
    u.forget.path (fun _ => false) = u.path fun _ => false := by
  rw [forget, path_index]
  rfl

theorem Script.path_tag (u : Script G A B) :
    (Script.tag u).net.path (fun _ => false) = u.path fun _ => false := by
  rw [← Net.path_forget]
  exact congrArg (fun w => Net.path (fun _ => false) w) (Script.tag u).erases

namespace ComputationCode

/-! ### The encoding -/

/-- The encoding with `r` levels. -/
def Code.deep (c : Code Q S) : (r : ℕ) → (A : Ports) → Act Q (region S r A) A
  | 0, A => (1 : Act Q A A)
  | r + 1, A => c.deep r (grid A S) * c.columns A

theorem encode_op (c : Code Q S) (r : ℕ) (A : Ports) (j : (repeatedEncode c r A).Index) :
    (repeatedEncode c r A).op j = c.deep r A := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact congrArg (· * c.columns A) (ih (grid A S) j.1)

theorem encode_index (c : Code Q S) (r : ℕ) (A : Ports) :
    Nonempty (repeatedEncode c r A).Index := by
  induction r generalizing A with
  | zero => exact ⟨()⟩
  | succ r ih =>
    obtain ⟨j⟩ := ih (grid A S)
    exact ⟨(j, ())⟩

theorem Code.deep_gram (c : Code Q S) (r : ℕ) (A : Ports) : (c.deep r A)ᴴ * c.deep r A = 1 := by
  induction r generalizing A with
  | zero =>
    change (1 : Act Q A A)ᴴ * (1 : Act Q A A) = 1
    rw [Matrix.mul_one, Matrix.conjTranspose_one]
  | succ r ih =>
    change (c.deep r (grid A S) * c.columns A)ᴴ * (c.deep r (grid A S) * c.columns A) = 1
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (c.deep r (grid A S)),
      ih, Matrix.one_mul, c.columns_gram]

/-! ### Reading a damaged word -/

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

/-- One level of reading turns at most `ρ` damaged sites of a block into a scalar. -/
theorem Corrects.read_level (hc : Corrects c q v) (hk : ρ ≤ q) {δ : grid A S → Bool}
    {X : Act Q (grid A S) (grid A S)} (hx : X ∈ hurt Q δ) (i : (compareBlocks c v A).Index) :
    (compareBlocks c v A).op i * X * c.columns A ∈
      hurt Q fun a => decide (ρ < (univ.filter fun s => δ (a, s) = true).card) := by
  refine span_between ?_ hx
  rintro _ ⟨N, hn, rfl⟩
  rw [compare_matrix, group_columns, group_bank, bank_mul, bank_mul]
  refine hurt_bank fun a ha => ?_
  let s := univ.filter fun s => δ (a, s) = true
  have hs : s.card ≤ ρ := not_lt.mp (of_decide_eq_false ha)
  have hw : ∀ j, ∃ (z : ℂ) (L : Mat Q Q), N (a, j) = z • L ∧ (j ∉ s → L = 1) := by
    intro j
    by_cases hj : j ∈ s
    · exact ⟨1, _, (one_smul _ _).symm, fun h => absurd hj h⟩
    obtain ⟨z, hz⟩ := hn (a, j) (Bool.eq_false_iff.mpr fun h => hj (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact ⟨z, 1, hz, fun _ => rfl⟩
  choose z L hl h₁ using hw
  have he : onRow N a = (∏ j, z j) • bank L := by
    have h : bank (A := S) (fun j => N (a, j)) = bank (fun j => z j • (1 : Mat Q Q)) * bank L := by
      rw [bank_mul]
      exact congrArg bank (funext fun j => by rw [hl, Matrix.smul_mul, Matrix.one_mul])
    rw [bank_scalar, Matrix.smul_mul, Matrix.one_mul] at h
    exact h
  have hm (U : Mat Q (words S Q)) (V : Mat (words S Q) (words S Q)) (W : Mat (words S Q) Q)
      (z : ℂ) : U * (z • V) * W = z • (U * (V * W)) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  obtain ⟨w, hw⟩ := (cut c ρ).pair (hc.use_reads hk (i a)) (product_write c hs h₁)
  refine ⟨(∏ j, z j) * w, ?_⟩
  refine (congrArg (fun V : Mat (words S Q) (words S Q) =>
    (useBlock c v).op (i a) * V * outputBlock c.embed) he).trans ((hm _ _ _ _).trans ?_)
  exact (congrArg (fun M => (∏ j, z j) • M) hw).trans (smul_smul _ _ _)

/-- Reading a word with `d` damaged sites leaves at most `d / (ρ + 1) ^ r` damaged letters. -/
theorem Corrects.read_damage (hc : Corrects c q v) (hk : ρ ≤ q) (r : ℕ) (A : Ports)
    (δ : region S r A → Bool) :
    ∃ γ : A → Bool, (univ.filter fun a => γ a = true).card * (ρ + 1) ^ r ≤
        (univ.filter fun x => δ x = true).card ∧
      ∀ X ∈ hurt Q δ, ∀ i, (repeatedRead c v r A).op i * X * c.deep r A ∈ hurt Q γ := by
  induction r generalizing A with
  | zero =>
    refine ⟨δ, (Nat.mul_one _).le, fun X hx i => ?_⟩
    let X' : Act Q A A := X
    change (1 : Act Q A A) * X' * (1 : Act Q A A) ∈ _
    rw [Matrix.one_mul, Matrix.mul_one]
    exact hx
  | succ r ih =>
    obtain ⟨γ, hg, h⟩ := ih (grid A S) δ
    let bad (a : A) : Finset S := univ.filter fun s => γ (a, s) = true
    refine ⟨fun a => decide (ρ < (bad a).card), ?_, fun X hx i => ?_⟩
    · let F := univ.filter fun a => decide (ρ < (bad a).card) = true
      let D := univ.filter fun x : grid A S => γ x = true
      have hf : F.card * (ρ + 1) ≤ D.card := by
        calc
          _ = ∑ _a ∈ F, (ρ + 1) := by rw [sum_const, smul_eq_mul]
          _ ≤ ∑ a ∈ F, (bad a).card :=
            sum_le_sum fun a ha => of_decide_eq_true (mem_filter.mp ha).2
          _ = (F.sigma bad).card := (card_sigma _ _).symm
          _ ≤ D.card := by
            refine card_le_card_of_injOn (fun x => (x.1, x.2)) (fun x hx => ?_) ?_
            · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hx).2).2⟩
            rintro ⟨a, s⟩ _ ⟨b, t⟩ _ he
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
            rfl
      calc
        _ = F.card * (ρ + 1) * (ρ + 1) ^ r := by rw [pow_succ', mul_assoc]
        _ ≤ D.card * (ρ + 1) ^ r := Nat.mul_le_mul_right _ hf
        _ ≤ _ := hg
    let X' : Act Q (region S r (grid A S)) (region S r (grid A S)) := X
    change (compareBlocks c v A).op i.1 * (repeatedRead c v r (grid A S)).op i.2 * X' *
      (c.deep r (grid A S) * c.columns A) ∈ _
    have e : (compareBlocks c v A).op i.1 * (repeatedRead c v r (grid A S)).op i.2 * X' *
        (c.deep r (grid A S) * c.columns A) = (compareBlocks c v A).op i.1 *
          ((repeatedRead c v r (grid A S)).op i.2 * X' * c.deep r (grid A S)) * c.columns A := by
      simp only [Matrix.mul_assoc]
    rw [e]
    exact hc.read_level hk (h X hx i.2) i.1

/-- Fewer than `(ρ + 1) ^ r` damaged sites do not change what is read. -/
theorem Corrects.read_few (hc : Corrects c q v) (hk : ρ ≤ q) (r : ℕ) (A : Ports)
    {δ : region S r A → Bool} (hd : (univ.filter fun x => δ x = true).card < (ρ + 1) ^ r)
    {X : Act Q (region S r A) (region S r A)} (hx : X ∈ hurt Q δ)
    (i : (repeatedRead c v r A).Index) :
    ∃ z : ℂ, (repeatedRead c v r A).op i * X * c.deep r A = z • 1 := by
  obtain ⟨γ, hg, h⟩ := hc.read_damage hk r A δ
  refine hurt_none (fun a => ?_) (h X hx i)
  by_contra ha
  have hp : 1 ≤ (univ.filter fun a => γ a = true).card :=
    card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false ha⟩⟩
  have := Nat.mul_le_mul_right ((ρ + 1) ^ r) hp
  omega

/-! ### Compiled procedures -/

/-- The script with `r` levels of the book. -/
def compiled (P : Book G S m) (r : ℕ) (u : Script G A B) :
    Script G (region S r A) (region S r B) := (P.compile r (Script.tag u).net).forget

theorem compiled_timed {w p : ℕ} (hP : P.Schedule w p) (r : ℕ) {u : Script G A B}
    (hu : u.Timed) : (compiled P r u).Timed := by
  refine (Net.forget_timed _).mpr (hP.timed_compile r _ ?_)
  rwa [← Net.forget_timed, (Script.tag u).erases]

/-- Few faults in a compiled procedure, on an input with arbitrary marked blocks. -/
theorem Corrects.compiled_run (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (r : ℕ) (u : Script G A B) (δ : A → Bool)
    {M : Act Q (region S r B) (region S r A)} (hm : Branch (compiled P r u) n M)
    (hn : n < (k + 1) ^ r) (i : (repeatedRead c v r B).Index)
    {T : Act Q (region S r A) A} (ht : T ∈ blockInput c ρ r A δ) :
    (repeatedRead c v r B).op i * M * T ∈ serial (u.path fun _ => false) (hurt Q δ) := by
  have h := hc.compiled_branch hk hp x r (Script.tag u).net δ hm hn i ht
  rw [Script.path_tag] at h
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨G, hg, N, hN, rfl⟩
  exact serial_mem hg (hurt_bank hN)

theorem deep_input (c : Code Q S) (ρ r : ℕ) (A : Ports) (δ : A → Bool) :
    c.deep r A ∈ blockInput c ρ r A δ := by
  obtain ⟨j⟩ := encode_index c r A
  have h := marked_input c ρ r A δ (N := fun _ => 1) (fun _ _ => ⟨1, (one_smul _ _).symm⟩) j
  rwa [bank_one, Matrix.one_mul, encode_op] at h

/-- Without faults a compiled procedure acts on code words as the procedure itself. -/
theorem Corrects.compiled_clean (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (r : ℕ) (u : Script G A B)
    {M : Act Q (region S r B) (region S r A)} (hm : Branch (compiled P r u) 0 M)
    (i : (repeatedRead c v r B).Index) :
    (repeatedRead c v r B).op i * M * c.deep r A ∈ u.path fun _ => false := by
  have h := hc.compiled_run hk hp x r u (fun _ => false) hm (pow_pos k.succ_pos r) i
    (deep_input c ρ r A _)
  refine Submodule.span_le.mpr ?_ h
  rintro _ ⟨G, hg, N, hN, rfl⟩
  obtain ⟨s, rfl⟩ := hurt_none (fun _ => rfl) hN
  rw [Matrix.mul_smul, Matrix.mul_one]
  exact Submodule.smul_mem _ s hg

/-! ### The recovery -/

/-- The operators that read a word perfectly and encode the result. -/
def coded (c : Code Q S) (v : Script H S S) (r : ℕ) (A : Ports) :
    Space Q (region S r A) (region S r A) :=
  Submodule.span ℂ {T | ∃ i, T = c.deep r A * (repeatedRead c v r A).op i}

theorem coded_mem (c : Code Q S) (v : Script H S S) (r : ℕ) (A : Ports)
    (i : (repeatedRead c v r A).Index) :
    c.deep r A * (repeatedRead c v r A).op i ∈ coded c v r A := Submodule.subset_span ⟨i, rfl⟩

theorem coded_succ (c : Code Q S) (v : Script H S S) (r : ℕ) (A : Ports)
    (l : (compareBlocks c v A).Index) (j : (repeatedRead c v r (grid A S)).Index) :
    let Z : Space Q (region S r (grid A S)) (region S r (grid A S)) := coded c v (r + 1) A
    c.deep r (grid A S) * (c.columns A * (compareBlocks c v A).op l) *
      (repeatedRead c v r (grid A S)).op j ∈ Z := by
  intro Z
  have h : c.deep r (grid A S) * c.columns A *
      ((compareBlocks c v A).op l * (repeatedRead c v r (grid A S)).op j) ∈ Z :=
    coded_mem c v (r + 1) A (l, j)
  rwa [Matrix.mul_assoc, ← Matrix.mul_assoc (c.columns A), ← Matrix.mul_assoc] at h

theorem serial_three {U V Z : Space Q A A} {s t : Set (Act Q A A)}
    (hu : U ≤ Submodule.span ℂ s) (hv : V ≤ Submodule.span ℂ t)
    (h : ∀ X ∈ s, ∀ Y ∈ t, ∀ W ∈ s, X * Y * W ∈ Z) : serial U (serial V U) ≤ Z := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, hm, N, hn, rfl⟩
  refine mul_spans ?_ (hu hm) hn
  rintro X hx _ ⟨Y, hy, W, hw, rfl⟩
  rw [← Matrix.mul_assoc]
  refine span_between (fun Y hy => ?_) (hv hy)
  exact span_after (fun W hw => h X hx Y hy W hw) (hu hw)

theorem parallel_op [Nonempty Q] (hr : RecoveryRange c v) (A : Ports) [Nonempty A]
    (i : (parallelRecovery v A).ideal.Index) :
    ∃ j, (parallelRecovery v A).ideal.op i = c.columns A * (compareBlocks c v A).op j := by
  obtain ⟨w, F, hw, hF, he⟩ := (parallel_runs v A).split (ideal_branch _ i)
  have hz (a : A) : w a = 0 := (sum_eq_zero_iff.mp hw) a (mem_univ a)
  have hf (a : A) : ∃ j, F a = v.ideal.op j := clean_branch (hz a ▸ hF a)
  choose j hj using hf
  refine ⟨j, ?_⟩
  have hb : blocks ((parallelRecovery v A).ideal.op i) =
      bank fun a => outputBlock c.embed * (useBlock c v).op (j a) := by
    rw [he]
    refine congrArg bank (funext fun a => ?_)
    rw [hj, hr.logical_eq]
    exact (Matrix.submatrix_mul_equiv c.embed ((logical c v).op (j a)) id
      (oneBasis Q).symm id).symm
  rw [← bank_mul] at hb
  have h := congrArg (fun M : Matrix (Wire A (words S Q)) (Wire A (words S Q)) ℂ =>
    M.submatrix (collect A S Q) (collect A S Q)) hb
  exact h.trans (Matrix.submatrix_mul_equiv _ _ _ (Equiv.refl _) _).symm

theorem parallel_coded [Nonempty Q] (hr : RecoveryRange c v) (A : Ports) [Nonempty A]
    {M : Act Q (grid A S) (grid A S)}
    (hm : M ∈ (parallelRecovery v A).path fun _ => false) :
    M ∈ Submodule.span ℂ {T | ∃ i, T = c.columns A * (compareBlocks c v A).op i} := by
  refine Submodule.span_le.mpr ?_ (Net.path_clean_le _ hm)
  rintro _ ⟨i, rfl⟩
  exact Submodule.subset_span (parallel_op hr A i)

variable {v : Script G S S}

instance gridNonempty [Nonempty A] [Nonempty S] : Nonempty (grid A S) :=
  inferInstanceAs (Nonempty (A × S))

/-- The recovery of the code with `r + 1` levels, on every block of a register. -/
def repair (P : Book G S m) (v : Script G S S) [Nonempty S] :
    (r : ℕ) → (A : Ports) → [Nonempty A] → Script G (region S (r + 1) A) (region S (r + 1) A)
  | 0, A, _ => parallelRecovery v A
  | r + 1, A, _ => ((repair P v r (grid A S)).thenDo
      (compiled P (r + 1) (parallelRecovery v A))).thenDo (repair P v r (grid A S))

variable [Nonempty S]

theorem repair_timed {w p : ℕ} (hP : P.Schedule w p) (hv : v.Timed) (r : ℕ) (A : Ports)
    [Nonempty A] : (repair P v r A).Timed := by
  induction r generalizing A with
  | zero => exact parallel_timed hv A
  | succ r ih =>
    exact ⟨⟨ih (grid A S), compiled_timed hP (r + 1) (parallel_timed hv A)⟩, ih (grid A S)⟩

/-- The ideal recovery reads perfectly and encodes the result. -/
theorem Corrects.repair_coded [Nonempty Q] (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (hr : RecoveryRange c v) (r : ℕ) (A : Ports) [Nonempty A]
    {M : Act Q (region S (r + 1) A) (region S (r + 1) A)}
    (hm : M ∈ (repair P v r A).path fun _ => false) : M ∈ coded c v (r + 1) A := by
  induction r generalizing A with
  | zero =>
    let Z : Space Q (grid A S) (grid A S) := coded c v 1 A
    have h : Submodule.span ℂ {T | ∃ i, T = c.columns A * (compareBlocks c v A).op i} ≤ Z := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have h : (1 : Act Q (grid A S) (grid A S)) * (c.columns A * (compareBlocks c v A).op j) *
          (1 : Act Q (grid A S) (grid A S)) ∈ Z := coded_succ c v 0 A j ()
      rwa [Matrix.one_mul, Matrix.mul_one] at h
    exact h (parallel_coded hr A hm)
  | succ r ih =>
    let g := grid A S
    let Z : Space Q (region S (r + 1) g) (region S (r + 1) g) := coded c v (r + 2) A
    let u : Script G (region S (r + 1) g) (region S (r + 1) g) :=
      compiled P (r + 1) (parallelRecovery v A)
    refine (show serial ((repair P v r g).path fun _ => false)
      (serial (u.path fun _ => false) ((repair P v r g).path fun _ => false)) ≤ Z from
      serial_three (fun M h => ih g h) (Net.path_clean_le u) ?_) hm
    rintro _ ⟨i, rfl⟩ _ ⟨a, rfl⟩ _ ⟨j, rfl⟩
    have h := parallel_coded hr A (hc.compiled_clean hk hp (Classical.arbitrary Q) (r + 1)
      (parallelRecovery v A) (ideal_branch u a) i)
    have e : c.deep (r + 1) g * (repeatedRead c v (r + 1) g).op i * u.ideal.op a *
        (c.deep (r + 1) g * (repeatedRead c v (r + 1) g).op j) = c.deep (r + 1) g *
          ((repeatedRead c v (r + 1) g).op i * u.ideal.op a * c.deep (r + 1) g) *
          (repeatedRead c v (r + 1) g).op j := by simp only [Matrix.mul_assoc]
    rw [e]
    refine span_between ?_ h
    rintro _ ⟨l, rfl⟩
    exact coded_succ c v (r + 1) A l j

/-! ### Faults of the recovery stay in the blocks of the top level -/

theorem Contained.index {K : Type} {p : B → O} {u : Net G J A B} (hu : Contained p u)
    (f : J → K) : Contained p (u.index f) := by
  intro h
  obtain ⟨D, hd, ha⟩ := hu (h ∘ f)
  exact ⟨D, hd.trans_eq (Net.fired_index f u h).symm, (Net.avoids_index f u h _).mpr ha⟩

theorem Blockwise.tagged {p : B → O} {u : Script G B B} (hu : Blockwise p u) :
    Blockwise p (Script.tag u).net := by
  have h : (Script.tag u).net.index (fun _ => ()) = u := (Script.tag u).erases
  rw [← h] at hu
  intro o b hb
  exact hu o b (by rwa [Net.past_index])

theorem Contained.sequence {p : B → O} {u : Script G A B} {w : Script G B B}
    (hu : Contained p (Script.tag u).net) (hw : Contained p (Script.tag w).net)
    (hb : Blockwise p w) : Contained p (Script.tag (u.thenDo w)).net :=
  (hu.index Sum.inl).thenDo (hw.index Sum.inr) (hb.tagged.index Sum.inr)

omit [Nonempty S] in
theorem Contained.compiled {w t : ℕ} (hP : P.Schedule w t) {p : B → O} {u : Script G A B}
    (hu : Contained p (Script.tag u).net) (r : ℕ) :
    Contained (fun y => p (root S r B y)) (Script.tag (compiled P r u)).net :=
  (hu.compile (Script.tag u).once hP r).tagged (hP.once_compile r _ (Script.tag u).once)

omit [Nonempty S] in
theorem Blockwise.compiled {p : B → O} {u : Script G B B} (hu : Blockwise p u) (r : ℕ) :
    Blockwise (fun y => p (root S r B y)) (compiled P r u) :=
  (hu.tagged.compile P r).index _

theorem repair_blocks {w t : ℕ} (hP : P.Schedule w t) (r : ℕ) (A : Ports) [Nonempty A] :
    Contained (root S (r + 1) A) (Script.tag (repair P v r A)).net ∧
      Blockwise (root S (r + 1) A) (repair P v r A) := by
  have hv : Contained (rowBlock A fun _ : S => ()) (Script.tag (parallelRecovery v A)).net :=
    parallel_contained (contained_unit _) A
  have hb : Blockwise (rowBlock A fun _ : S => ()) (parallelRecovery v A) :=
    parallel_blockwise (blockwise_unit v) A
  induction r generalizing A with
  | zero => exact ⟨hv.coarsen Prod.fst, hb.coarsen Prod.fst⟩
  | succ r ih =>
    obtain ⟨h₁, h₂⟩ := ih (grid A S) (parallel_contained (contained_unit _) _)
      (parallel_blockwise (blockwise_unit v) _)
    have c₁ := h₁.coarsen Prod.fst
    have c₂ := h₂.coarsen Prod.fst
    have d₁ := (hv.coarsen Prod.fst).compiled hP (r + 1)
    have d₂ : Blockwise _ (LevelReduction.ComputationCode.compiled P (r + 1) _) :=
      (hb.coarsen Prod.fst).compiled (r + 1)
    exact ⟨(c₁.sequence d₁ d₂).sequence c₁ c₂, (c₂.thenDo d₂).thenDo c₂⟩

end ComputationCode

end

end FTQCLean.AharonovBenOr.LevelReduction
