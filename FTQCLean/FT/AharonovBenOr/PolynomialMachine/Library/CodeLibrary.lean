/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.CSSMachine.Correction
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Library.Procedures

/-!
# A timed library for any block code

Let `E` encode one letter in a block, let `R` be an error correction of the block, and suppose that
every gate of the alphabet has a program on encoded blocks which keeps errors in their columns. We
bring these programs to a common duration by waits and put two passes of `R` on every input block in
front of each. The result is a book of circuits, one for every gate, which satisfies the local rule
for one fault.

* `repairCoding`: the coding of a block given by an encoder and an error correction,
* `Implements`: what is required of the program of a gate,
* `exists_book`: the library.

The polynomial codes have the library of `PolynomialMachine/Library/Library.lean`, where the times
and the workspace are written out.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction LevelReduction.Layout ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] {G : Alphabet (fieldPorts p)}

/-! ### Programs as bodies of procedures -/

section

variable {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y} {ℓ : ℕ}
  {c : Coding (fieldPorts p) (Ports.of I)} {P : Program G (L.many I) (M.many I)}
  {V : Act (fieldPorts p) M.ports L.ports} {U : Space (fieldPorts p) M.ports L.ports}

/-- A program which carries encoded states to encoded states and keeps errors in their columns is
the body of a procedure, for every numbering of its gates. This is `Moves.carries` for an arbitrary
alphabet. -/
theorem Moves.laneBody (hc : SiteCode c ℓ) (hk : 1 ≤ ℓ) (hv : V ∈ U)
    (hp : Moves P 1 (L.encoded c.encode) (M.encoded c.encode * readGate M L V)) :
    LaneBody c U P.net := by
  intro m u he h d i n hn T ht
  let F := (u.run h d).op i
  have ha : P.act (u.fired h) (readStage I M L F) := by
    refine ⟨_, ?_, rfl⟩
    rw [← he]
    exact Net.run_branch h d u i
  obtain ⟨s, hs, hm⟩ := hp (by omega) ha
  let W := c.cut.sent U
  refine Submodule.span_induction (p := fun N _ => blocks F * N ∈ W) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨t, R, ht, hr, rfl⟩
    have hm' := hm (t := t) _ ((Nat.add_le_add_right ht _).trans hn)
      (read_insert (L := L) c.encode R hr)
    rw [readStage_mul] at hm'
    have he' : (s ∪ (t : Finset I)).card ≤ ℓ :=
      (card_union_le _ _).trans ((Nat.add_le_add hs ht).trans (by omega))
    have hr' := leave_window hc hv he' hm'
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Equiv.symm_comp_self,
      Matrix.submatrix_id_id] at hr'
    exact hr'
  · simp
  · intro a b _ _ ha hb
    rw [Matrix.mul_add]
    exact W.add_mem ha hb
  · intro a b _ hb
    rw [Matrix.mul_smul]
    exact W.smul_mem a hb

/-- An error correction on one block, for every numbering of its gates. Without faults it sends
every state to an encoded state and corrects the errors of the coding. With one fault its output on
a block with such errors has such errors. -/
theorem repairBank {R : Program G ((cell p).many I) ((cell p).many I)}
    (clean : ∀ A, R.act 0 A → Reset c.cut c.encode A)
    (noisy : ∀ n ≤ 1, ∀ A, R.act n A → ContainsErrors c.cut A) : RepairBank c R.net := by
  intro m e hd
  let u : Stage G m (Ports.of I) one one := Script.name R.net e
  have h (h : Fin m → Bool) (d : LevelReduction.Hardware G (Fin m)) (i) :
      R.act (u.fired h) (stripOne (blocks ((u.run h d).op i))) := by
    have hb := Net.run_branch h d u i
    rw [show u.forget = R.net from Script.name_forget _ e] at hb
    exact ⟨_, hb, rfl⟩
  refine .single (.of_channels hd (fun d i => ?_) fun a ha d i => ?_)
  · have := h (fun _ => false) d i
    rw [Net.fired_false] at this
    exact clean _ this
  exact noisy _ ((Net.fired_le _ a hd).trans ha) _ (h a d i)

end

/-! ### The coding given by an error correction -/

section

variable {E : Matrix (I → ZMod p) (ZMod p) ℂ}
  {R : Program G ((cell p).many I) ((cell p).many I)} {f : (I → ZMod p) → ZMod p}

/-- The encoder with arbitrary errors on at most `n` letters of the block. -/
def damaged (E : Matrix (I → ZMod p) (ZMod p) ℂ) (n : ℕ) :
    Submodule ℂ (Matrix (I → ZMod p) (ZMod p) ℂ) :=
  ⨆ s : {s : Finset I // s.card ≤ n}, Window s.val E

theorem window_damaged {n : ℕ} {s : Finset I} (hs : s.card ≤ n) : Window s E ≤ damaged E n :=
  le_iSup (fun s : {s : Finset I // s.card ≤ n} => Window s.val E) ⟨s, hs⟩

theorem mem_damaged (n : ℕ) : E ∈ damaged E n :=
  window_damaged (s := ∅) (by simp) (window_unit E ∅)

/-- To send the encoder with errors into `D`, it suffices to do so for errors on fixed letters. -/
theorem damaged_induction {n : ℕ} {A : Matrix (I → ZMod p) (I → ZMod p) ℂ}
    {D : Submodule ℂ (Matrix (I → ZMod p) (ZMod p) ℂ)}
    (h : ∀ s : Finset I, s.card ≤ n → ∀ T ∈ Window s E, A * T ∈ D)
    {T : Matrix (I → ZMod p) (ZMod p) ℂ} (hT : T ∈ damaged E n) : A * T ∈ D :=
  (iSup_le fun s T hT => h s.val s.property T hT :
    damaged E n ≤ D.comap (mulLeftLinearMap (ZMod p) ℂ A)) hT

theorem siteImages_iff {n : ℕ} (T : Mat (words (Ports.of I) (fieldPorts p)) (fieldPorts p)) :
    (show Matrix (I → ZMod p) (ZMod p) ℂ from T) ∈ damaged E n ↔
      T ∈ siteImages (blockEncoder E) n := by
  constructor
  · intro h
    refine Submodule.iSup_induction _ (motive := fun M : Matrix (I → ZMod p) (ZMod p) ℂ =>
      (show Mat (words (Ports.of I) (fieldPorts p)) (fieldPorts p) from M) ∈
        siteImages (blockEncoder E) n) h (fun s M hM => ?_) (Submodule.zero_mem _)
          fun _ _ => Submodule.add_mem _
    refine Submodule.span_induction (p := fun (M : Matrix (I → ZMod p) (ZMod p) ℂ) _ =>
      (show Mat (words (Ports.of I) (fieldPorts p)) (fieldPorts p) from M) ∈
        siteImages (blockEncoder E) n) ?_ (Submodule.zero_mem _)
          (fun _ _ _ _ => Submodule.add_mem _) (fun a _ _ => Submodule.smul_mem _ a) hM
    rintro _ ⟨D, hD, rfl⟩
    exact Submodule.subset_span ⟨s.val, D, s.property, hD, rfl⟩
  refine fun h => Submodule.span_induction
    (p := fun M _ => (show Matrix (I → ZMod p) (ZMod p) ℂ from M) ∈ damaged E n) ?_
      (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
        (fun a _ _ => Submodule.smul_mem _ a) h
  rintro _ ⟨s, D, hs, hD, rfl⟩
  exact window_damaged hs (Submodule.subset_span ⟨D, hD, rfl⟩)

/-- An error correction sends the encoder with errors to a multiple of the encoder. -/
theorem Corrects.damaged {n : ℕ} (h : Corrects R n E E) {A : Matrix (I → ZMod p) (I → ZMod p) ℂ}
    (hA : R.act 0 A) {T : Matrix (I → ZMod p) (ZMod p) ℂ}
    (hT : T ∈ PolynomialMachine.damaged E n) : ∃ z : ℂ, A * T = z • E :=
  (Submodule.mem_span_singleton.mp (damaged_induction (D := Submodule.span ℂ {E})
    (fun s hs T hT => Submodule.mem_span_singleton.mpr ((h hA s hs T hT).imp fun _ => Eq.symm))
      hT)).imp fun _ => Eq.symm

/-- The channel which corrects the errors of a block and removes the encoding. -/
def unencode (E : Matrix (I → ZMod p) (ZMod p) ℂ)
    (R : Program G ((cell p).many I) ((cell p).many I)) : KrausFamily (I → ZMod p) (ZMod p) where
  Index := R.ideal.Index
  op i := Eᴴ * R.ideal.op i

theorem unencode_tp (hE : Eᴴ * E = 1) (hR : ∀ A, R.act 0 A → ∃ L, A = E * L) :
    (unencode E R).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, ← KrausFamily.isTP_iff_effect_eq_one.mp R.ideal_tp]
  refine sum_congr rfl fun i _ => ?_
  obtain ⟨L, hL⟩ := hR _ (R.ideal_act i)
  change (Eᴴ * R.ideal.op i)ᴴ * (Eᴴ * R.ideal.op i) = (R.ideal.op i)ᴴ * R.ideal.op i
  rw [hL, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul]

/-- The function `f` finds the letter `a` in every word which differs in at most one letter from a
word of the encoded letter `a`. -/
def Finds (E : Matrix (I → ZMod p) (ZMod p) ℂ) (f : (I → ZMod p) → ZMod p) : Prop :=
  ∀ ⦃x a⦄, E x a ≠ 0 → ∀ ⦃s : Finset I⦄, s.card ≤ 1 → ∀ ⦃w⦄, Agrees s x w → f w = a

theorem Finds.entry (h : Finds E f) {T : Matrix (I → ZMod p) (ZMod p) ℂ}
    (hT : T ∈ damaged E 1) (x : I → ZMod p) (a : ZMod p) (hx : T x a ≠ 0) : f x = a := by
  by_contra hf
  refine hx ?_
  suffices damaged E 1 ≤ LinearMap.ker (Matrix.entryLinearMap ℂ ℂ x a) from this hT
  refine iSup_le fun s => Submodule.span_le.mpr ?_
  rintro _ ⟨D, hD, rfl⟩
  change (piKron D * E) x a = 0
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun y _ => by_contra fun hy => hf ?_
  refine h (right_ne_zero_of_mul hy) s.property fun i hi => ?_
  have h₁ := prod_ne_zero_iff.mp (left_ne_zero_of_mul hy) i (mem_univ _)
  rw [hD i hi] at h₁
  by_contra hn
  exact h₁ (Matrix.one_apply_ne (Ne.symm hn))

/-- The coding of an encoder `E` with an error correction `R`. Its errors are the arbitrary
operators on one letter of the block. -/
def repairCoding (hE : Eᴴ * E = 1) (hR : ∀ A, R.act 0 A → ∃ L, A = E * L)
    (hC : Corrects R 1 E E) (hf : Finds E f) : Coding (fieldPorts p) (Ports.of I) where
  letter := (0 : ZMod p)
  cut :=
    { read := fun L => ∀ T : Mat (words (Ports.of I) (fieldPorts p)) (fieldPorts p),
        (show Matrix (I → ZMod p) (ZMod p) ℂ from T) ∈ damaged E 1 → Scalar (L * T)
      write := fun T => (show Matrix (I → ZMod p) (ZMod p) ℂ from T) ∈ damaged E 1
      pair := fun h g => h _ g }
  encode := blockEncoder E
  gram := hE
  writes := mem_damaged 1
  decode := aligned (unencode E R) f (0 : ZMod p)
  tp := aligned_tp _ _ _ (unencode_tp hE hR)
  reads i T hT := by
    refine aligned_read _ _ _ i (hf.entry hT) ?_
    obtain ⟨z, hz⟩ := hC.damaged (R.ideal_act i.1) hT
    refine ⟨z, (Matrix.mul_assoc Eᴴ (R.ideal.op i.1) _).trans ?_⟩
    exact (congrArg (Eᴴ * ·) hz).trans ((Matrix.mul_smul _ _ _).trans (congrArg (z • ·) hE))
  report := f
  support := aligned_support _ _ _

variable (hE : Eᴴ * E = 1) (hR : ∀ A, R.act 0 A → ∃ L, A = E * L) (hC : Corrects R 1 E E)
  (hf : Finds E f)

theorem repairCoding_site : SiteCode (repairCoding hE hR hC hf) 1 := siteImages_iff

/-- An error correction whose faults confine errors to one column is a repair for its coding. -/
theorem repairCoding_bank (hN : ∀ n ≤ 1, ∀ A, R.act n A → ∀ s : Finset I, s.card ≤ 1 →
    ∀ T ∈ Window s E, A * T ∈ damaged E 1) : RepairBank (repairCoding hE hR hC hf) R.net :=
  repairBank (c := repairCoding hE hR hC hf)
    (fun A hA => ⟨hR A hA, fun _ hT => hC.damaged hA hT⟩)
      fun n hn A hA _ hT => damaged_induction (hN n hn A hA) hT

end

/-! ### Waits -/

/-- The alphabet has waits: for every number `n + 1` of ticks there is a program on blocks which
does nothing and keeps errors in their columns. -/
def Waits (G : Alphabet (fieldPorts p)) (I : Type) [Fintype I] [DecidableEq I] : Prop :=
  ∀ (A : Ports) [Nonempty A] (n : ℕ), ∃ D : Program G ((raw A).many I) ((raw A).many I),
    D.time = n + 1 ∧ ∀ (J : Type) (U : Matrix (I → Wire A (fieldPorts p)) J ℂ), Moves D 1 U U

theorem waits_polynomial [Nonempty I] : Waits (polynomialAlphabet p) I := by
  intro A _ n
  have : Occupied (raw (p := p) A) := ⟨‹_›⟩
  exact ⟨delay (raw A) I n, delay_time _ _ _, fun J U => delay_moves _ _⟩

theorem Waits.adjoin (h : Waits G I) {C : Ports} (S : Act (fieldPorts p) C C) (hS : Sᴴ * S = 1) :
    Waits (G.adjoin S hS) I := by
  intro A _ n
  obtain ⟨D, hD, hm⟩ := h A n
  exact ⟨D.adjoin, (Net.adjoin_ticks _).trans hD, fun J U => (hm J U).adjoin S hS⟩

/-! ### The library -/

section

variable {c : Coding (fieldPorts p) (Ports.of I)}

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
/-- If a gate has no output and every operator is allowed, there is nothing to prove. -/
theorem sent_of_isEmpty {Q A B Z : Ports} [IsEmpty B] (b : Boundary Q Z)
    (T : Matrix (Wire B Z) (Wire A Q) ℂ) : T ∈ b.sent ⊤ := by
  let _ : Unique (Wire B Q) := Pi.uniqueOfIsEmpty _
  let _ : Unique (Wire B Z) := Pi.uniqueOfIsEmpty _
  refine Submodule.subset_span ⟨fun i => isEmptyElim i, Matrix.of fun _ j => T default j,
    fun i => isEmptyElim i, trivial, ?_⟩
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim i default]
  change T default j = (∏ _ : B, _) * T default j
  rw [Fintype.prod_empty, one_mul]

/-- The program `P` implements the gate `g` on encoded blocks. Either `P` carries encoded states to
encoded states and keeps errors in their columns, or `g` has no output and every operator is
allowed, as for the removal of a letter. -/
def Implements (E : Mat (words (Ports.of I) (fieldPorts p)) (fieldPorts p)) (g : G.Symbol)
    (P : Program G ((raw (G.input g)).many I) ((raw (G.output g)).many I)) : Prop :=
  (∃ V ∈ alphabetSpace G g, Moves P 1 ((raw (G.input g)).encoded E)
    ((raw (G.output g)).encoded E * V)) ∨ (IsEmpty (G.output g) ∧ alphabetSpace G g = ⊤)

/-- The program of a gate with waits before or after it, of any sufficiently large duration. -/
theorem Implements.body (hc : SiteCode c 1) (hw : Waits G I) {g : G.Symbol}
    (hg : 1 ≤ max (Fintype.card (G.input g)) (Fintype.card (G.output g)))
    {P : Program G ((raw (G.input g)).many I) ((raw (G.output g)).many I)}
    (hP : Implements c.encode g P) {w : ℕ} (ht : P.time ≤ w) :
    ∃ B : Program G ((raw (G.input g)).many I) ((raw (G.output g)).many I),
      B.time = w + 1 ∧ LaneBody c (alphabetSpace G g) B.net := by
  rcases isEmpty_or_nonempty (G.output g) with ho | ho
  · have hi : Nonempty (G.input g) := by
      rw [Fintype.card_eq_zero (α := G.output g)] at hg
      exact Fintype.card_pos_iff.mp (by omega)
    obtain ⟨D, hD, hm⟩ := hw (G.input g) (w - P.time)
    refine ⟨D.seq P, by rw [Program.seq_time, hD]; omega, ?_⟩
    rcases hP with ⟨V, hV, h⟩ | ⟨-, h⟩
    · exact Moves.laneBody (L := raw (G.input g)) (M := raw (G.output g)) hc le_rfl hV
        ((hm _ _).seq h)
    intro m u _ a d i n _ T _
    rw [h]
    exact sent_of_isEmpty _ _
  obtain ⟨D, hD, hm⟩ := hw (G.output g) (w - P.time)
  refine ⟨P.seq D, by rw [Program.seq_time, hD]; omega, ?_⟩
  rcases hP with ⟨V, hV, h⟩ | ⟨h, -⟩
  · exact Moves.laneBody (L := raw (G.input g)) (M := raw (G.output g)) hc le_rfl hV
      (h.seq (hm _ _))
  exact (h.false ho.some).elim

/-- An error correction of one block gives one for the blocks of any number of letters. -/
theorem exists_bank {t : ℕ} (b : BankPlan G c one t) (A : Ports) [Nonempty A] :
    Nonempty (BankPlan G c A t) := by
  have h (n : ℕ) : Nonempty (BankPlan G c (stripe n) t) := by
    induction n with
    | zero => exact ⟨b⟩
    | succ n ih => exact ih.map fun a => a.join b
  exact (h _).map (BankPlan.route (stripeOrder A))

variable [Finite G.Symbol]

/-- **A library for a block code.** Suppose that arbitrary operators on one letter are the errors of
the coding `c`, that `R` corrects them, and that every gate of the alphabet has a program on encoded
blocks. Then there is a book of circuits of the same duration, each a fault-tolerant procedure for
its gate. -/
theorem exists_procedures (hc : SiteCode c 1) (hw : Waits G I)
    {R : Program G ((cell p).many I) ((cell p).many I)}
    (hR : RepairBank c R.net)
    (used : ∀ g, 1 ≤ max (Fintype.card (G.input g)) (Fintype.card (G.output g)))
    (hG : ∀ g : G.Symbol, ∃ P, Implements c.encode g P) :
    ∃ m t w, ∃ P : Book G (Ports.of I) m, Procedures P c ∧ P.Schedule t w := by
  let _ := Fintype.ofFinite G.Symbol
  choose P hP using hG
  let w := univ.sup fun g => (P g).time
  have ht (g) : (P g).time ≤ w := Finset.le_sup (f := fun g => (P g).time) (mem_univ g)
  let T := R.time + (R.time + (w + 1))
  have h (g : G.Symbol) : Nonempty (TimedPart G c (alphabetSpace G g) T) := by
    rcases isEmpty_or_nonempty (G.input g) with hi | hi
    · obtain ⟨B, hB, hb⟩ := (hP g).body hc hw (used g) (w := R.time + (R.time + w))
        ((ht g).trans (by omega))
      exact ⟨.fresh hi _ B.net B.timed (hB.trans (by omega)) hb⟩
    obtain ⟨B, hB, hb⟩ := (hP g).body hc hw (used g) (ht g)
    obtain ⟨b⟩ := exists_bank ⟨R.net, R.timed, rfl, hR⟩ (G.input g)
    exact ⟨b.guard hc _ B.net B.timed hB hb⟩
  let r (g) := (h g).some
  exact ⟨_, _, _, (TimedPart.collect r).book, TimedPart.procedures r,
    (TimedPart.collect r).schedule used⟩

/-- The library of a block code satisfies the local rule: a circuit with at most one fault acts as
its gate between blocks with errors on at most one letter. -/
theorem exists_book (hc : SiteCode c 1) (hw : Waits G I)
    {R : Program G ((cell p).many I) ((cell p).many I)}
    (hR : RepairBank c R.net)
    (used : ∀ g, 1 ≤ max (Fintype.card (G.input g)) (Fintype.card (G.output g)))
    (hG : ∀ g : G.Symbol, ∃ P, Implements c.encode g P) :
    ∃ m t w, ∃ P : Book G (Ports.of I) m, P.LocalRule c.full.cut 1 ∧ P.Schedule t w := by
  obtain ⟨m, t, w, P, h, hs⟩ := exists_procedures hc hw hR used hG
  exact ⟨m, t, w, P, h.local_rule hs, hs⟩

end

end

end FTQCLean.AharonovBenOr.PolynomialMachine
