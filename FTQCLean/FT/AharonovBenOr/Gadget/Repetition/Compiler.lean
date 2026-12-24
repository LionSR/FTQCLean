/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.Majority
import FTQCLean.FT.AharonovBenOr.Foundation.SupportedChannel

/-!
# Recursive compilation into repetition codes

Networks of affine gates on basis data, their compilation by recursive majority, and unknown quantum
data under X noise.
-/

/-!
## A recursively executable rectangle for basis data

This is the repetition part of the good-path argument in SIAM §§7.2–7.5,
for a bounded-arity basis machine. All suboperations, including each private
syndrome correction and each copy, use the same recursive compiler. A
failed copy may corrupt an entire *row* of the checker bank. A failed
correction or gate may corrupt an entire *column* of the output.

The induction preserves information forced by an arbitrary partial input.
In particular, there need be no encoded bit at all on a dirty child.
No assertion about the phase of a superposition is made by this relation.
-/

section

open Finset

namespace FTQCLean.AharonovBenOr.Repetition

variable {m k r : ℕ} {I O : Type}

abbrev Gate (I O : Type) := (I → Bool) → O → Bool

abbrev Bundle (m r : ℕ) (I : Type) := I → Labels m r

/-- The three clock regions respectively name a fanout, a private
syndrome processor, and a transversal call. -/
abbrev Slot (m : ℕ) := (Fin m × Fin m) ⊕ (Fin m × Fin m) ⊕ Fin m

def width (m : ℕ) : ℕ := Fintype.card (Slot m)

theorem width_eq (m : ℕ) : width m = m * m + (m * m + m) := by
  simp [width, Slot]

noncomputable def index (m : ℕ) : Slot m ≃ Fin (width m) := Fintype.equivFin _

def lane : Slot m → Fin m
  | .inl (_, j) => j
  | .inr (.inl (_, j)) => j
  | .inr (.inr j) => j

/-- A one-wire input indexed by its actual position when nested. -/
def singletonAt (j : Fin m) : Unit ↪ Fin m := ⟨fun _ => j, fun _ _ _ => rfl⟩

def fan (m : ℕ) : Gate Unit (Fin m) := fun x _ => x ()

/-- A private checker compares each copy against its own distinguished bit.
It never uses another lane's syndrome. -/
def syndrome (j : Fin m) (x : Fin m → Bool) : Fin m → Bool :=
  fun i => x i ^^ x j

/-- Conditional flip on one target. Ties are irrelevant within the proved radius. -/
def correct (j : Fin m) : Gate (Fin m) Unit :=
  fun x _ => x j ^^ decide (m < 2 * tally (syndrome j x))

/-- A physical mark on a leaf allows an unrestricted local transition.
The three successive families at an internal node have disjoint output
registers within each family. Padding positions have no semantics. -/
def Run (m : ℕ) : (r : ℕ) → {I O : Type} → (I ↪ Fin m) → Gate I O →
    Labels (width m) r → Bundle m r I → Bundle m r O → Prop
  | 0, _, _, _, g, F, x, y => F = false → y = g x
  | r + 1, I, _, e, g, F, x, y =>
    ∃ (u : I × Fin m → Bundle m r (Fin m)) (v : I × Fin m → Bundle m r Unit),
      (∀ i j, Run m r (singletonAt j) (fan m) (F (index m (.inl (e i, j))))
        (fun _ => x i j) (u (i, j))) ∧
      (∀ i j, Run m r (Function.Embedding.refl _) (correct j)
        (F (index m (.inr (.inl (e i, j))))) (fun a => u (i, a) j) (v (i, j))) ∧
      ∀ j, Run m r e g (F (index m (.inr (.inr j))))
        (fun i => v (i, j) ()) (fun o => y o j)

/-- Coordinates which have no certified vote for the proposed value. -/
def erased (k : ℕ) (x : Labels m (r + 1)) (b : Bool) : Finset (Fin m) :=
  univ.filter fun i => Labels.bad k
    (Labels.zip Bool.xor (x i) (Labels.constant b r)) = true

theorem mem_erased {x : Labels m (r + 1)} {b : Bool} {i : Fin m} :
    i ∈ erased k x b ↔ ¬ Labels.SparseDisagreement k (x i) b := by
  simp [erased, Labels.SparseDisagreement, Labels.Sparse]

theorem close_succ {x : Labels m (r + 1)} {b : Bool} :
    Labels.SparseDisagreement k x b ↔ (erased k x b).card ≤ k := by
  rw [Labels.SparseDisagreement, Labels.sparse_succ, tally_eq_filter_card]
  rfl

theorem close_leaf {x : Labels m 0} {b : Bool} :
    Labels.SparseDisagreement k x b ↔ x = b := by
  cases b <;> cases x <;>
    simp [Labels.SparseDisagreement, Labels.Sparse, Labels.zip, Labels.constant,
      Labels.bad, Bool.xor] <;> rfl

theorem close_constant (b : Bool) (r : ℕ) :
    Labels.SparseDisagreement (m := m) k (Labels.constant b r) b := by
  induction r with
  | zero => exact close_leaf.mpr rfl
  | succ r ih =>
    rw [close_succ]
    have he : erased (m := m) k (Labels.constant b (r + 1)) b = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ h => mem_erased.mp h ih
    simp [he]

/-- At most two sets of k unknown inputs, from the incoming word and
from the actual new row faults, can reach a fresh checker. -/
theorem correct_forced (hm : 4 * k < m) (j : Fin m) (x : Fin m → Bool) (b : Bool)
    (D E : Finset (Fin m)) (hd : D.card ≤ k) (he : E.card ≤ k)
    (hx : ∀ i, i ∉ D → i ∉ E → x i = b) : correct j x () = b := by
  have hc : Labels.SparseDisagreement (m := m) (r := 1) (2 * k)
      (syndrome j x) (b ^^ x j) := by
    apply (close_succ (m := m) (r := 0)).mpr
    have hsub : erased (m := m) (r := 0) (2 * k) (syndrome j x) (b ^^ x j) ⊆ D ∪ E := by
      intro i hi
      by_contra him
      rw [mem_union, not_or] at him
      exact mem_erased.mp hi (close_leaf.mpr (congrArg (· ^^ x j) (hx i him.1 him.2)))
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hv := Labels.majority_of_sparseDisagreement (by omega) hc
  change decide (m < 2 * tally (syndrome j x)) = _ at hv
  unfold correct
  rw [hv]
  cases x j <;> cases b <;> rfl

/-- Project every bad subcall to its row or column, counting coincident
projections only once. -/
noncomputable def affected (k : ℕ) (F : Labels (width m) (r + 1)) : Finset (Fin m) :=
  (univ.filter fun i => Labels.bad k (F i) = true).image fun i => lane ((index m).symm i)

theorem affected_le {F : Labels (width m) (r + 1)} (hf : Labels.Sparse k F) :
    (affected k F).card ≤ k := by
  rw [Labels.sparse_succ, tally_eq_filter_card] at hf
  exact card_image_le.trans hf

theorem sparse_at {F : Labels (width m) (r + 1)} (s : Slot m)
    (hs : lane s ∉ affected k F) : Labels.Sparse k (F (index m s)) := by
  unfold Labels.Sparse
  by_contra! h
  apply hs
  exact mem_image.mpr ⟨index m s, mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false h⟩,
    by simp⟩

/-- The strengthened invariant. To specify an output, it suffices to
force it for all assignments compatible with the *known* input bits.
This handles a completely unencoded child without a reset assumption. -/
theorem Run.forced (hm : 4 * k < m) {e : I ↪ Fin m} {g : Gate I O}
    {F : Labels (width m) r} {x : Bundle m r I} {y : Bundle m r O}
    (h : Run m r e g F x y) (hf : Labels.Sparse k F) (o : O) (b : Bool)
    (hg : ∀ z, (∀ i c, Labels.SparseDisagreement k (x i) c → z i = c) → g z o = b) :
    Labels.SparseDisagreement k (y o) b := by
  induction r generalizing I O b with
  | zero =>
    have hy : y = g x := h hf
    apply close_leaf.mpr
    rw [hy]
    exact hg x fun _ _ hi => close_leaf.mp hi
  | succ r ih =>
    obtain ⟨u, v, hu, hv, hy⟩ := h
    have hc : ∀ i a c, a ∉ affected k F → Labels.SparseDisagreement k (x i a) c →
        ∀ j, Labels.SparseDisagreement k (u (i, a) j) c := by
      intro i a c ha hia j
      exact ih (hu i a) (sparse_at (.inl (e i, a)) ha) j c fun _ hz => hz () c hia
    have hv' : ∀ i j c, j ∉ affected k F → Labels.SparseDisagreement k (x i) c →
        Labels.SparseDisagreement k (v (i, j) ()) c := by
      intro i j c hj hi
      apply ih (hv i j) (sparse_at (.inr (.inl (e i, j))) hj) () c
      intro z hz
      exact correct_forced hm j z c _ _ (close_succ.mp hi) (affected_le hf)
        fun a ha hat => hz a c (hc i a c hat (by simpa only [mem_erased, not_not] using ha) j)
    rw [close_succ]
    refine le_trans (card_le_card (t := affected k F) ?_) (affected_le hf)
    intro j hj
    by_contra hbad
    apply mem_erased.mp hj
    exact ih (hy j) (sparse_at (.inr (.inr j)) hbad) o b fun z hz =>
      hg z fun i c hi => hz i c (hv' i j c hbad hi)

/-- One good rectangle includes leading correction, and leaves at most
k corrupt child blocks even when up to k were already corrupt on input. -/
theorem Run.close (hm : 4 * k < m) {e : I ↪ Fin m} {g : Gate I O}
    {F : Labels (width m) r} {x : Bundle m r I} {y : Bundle m r O}
    (h : Run m r e g F x y) (hf : Labels.Sparse k F)
    {z : I → Bool} (hx : ∀ i, Labels.SparseDisagreement k (x i) (z i)) :
    ∀ o, Labels.SparseDisagreement k (y o) (g z o) := by
  intro o
  apply h.forced hm hf
  intro a ha
  exact congrArg (fun w => g w o) (funext fun i => ha i (z i) (hx i))

end FTQCLean.AharonovBenOr.Repetition

end

/-!
## Physical repetition compiler

The input, intermediate and output bases are actual tensor factors.
The only variable channel choices are at the leaves. The fixed wiring
makes a row of fanout outputs into one input of every private syndrome
processor. The following transpose puts one corrected wire of every
input into each transversal call. Neither operation copies quantum data.
-/

namespace FTQCLean.AharonovBenOr.Repetition

noncomputable section

open SupportedChannel

scoped instance labelsFinite (m r : ℕ) : Fintype (Labels m r) := by
  induction r with
  | zero => exact inferInstanceAs (Fintype Bool)
  | succ r ih => exact inferInstanceAs (Fintype (Fin m → Labels m r))

scoped instance labelsDecEq (m r : ℕ) : DecidableEq (Labels m r) := by
  induction r with
  | zero => exact inferInstanceAs (DecidableEq Bool)
  | succ r ih => exact inferInstanceAs (DecidableEq (Fin m → Labels m r))

variable {m r : ℕ} {I O : Type}

/-- An adversary chooses the local channel at this particular occurrence.
The only constraint on a marked leaf is trace preservation. -/
abbrev Local :=
  ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O],
    (g : Gate I O) → (f : Bool) →
      SupportedChannel (fun x y => f = false → y = g x)

/-- A concrete implementation, including a clean choice on marked locations. -/
def quiet : Local :=
  fun {_ _} _ _ _ _ g _ => (compute g).weaken fun _ _ h _ => h

/-- An arbitrary complete family may be installed on a marked gate. -/
def onMark [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] (g : Gate I O)
    (K : KrausFamily (I → Bool) (O → Bool)) (h : K.IsTP) (f : Bool) :
    SupportedChannel (fun x y => f = false → y = g x) :=
  if hf : f = false then quiet g f
  else (arbitrary K h).weaken fun _ _ _ he => (hf he).elim

/-- The basis fanout is also realized by the coherent cat isometry. -/
def coherentFan (j : Fin m) : SupportedChannel (fun x y => y = fan m x) :=
  embed ⟨fan m, fun _ _ h => funext fun _ => congrFun h j⟩

abbrev Rows (I : Type) (m r : ℕ) := I × Fin m → Bundle m r (Fin m)

abbrev Votes (I : Type) (m r : ℕ) := I × Fin m → Bundle m r Unit

def splitRows (I : Type) (m r : ℕ) : Bundle m (r + 1) I ≃ Votes I m r where
  toFun x ij _ := x ij.1 ij.2
  invFun v i j := v (i, j) ()
  left_inv _ := rfl
  right_inv _ := rfl

def transposeBank (I : Type) (m r : ℕ) : Rows I m r ≃ Rows I m r where
  toFun u ij a := u (ij.1, a) ij.2
  invFun u ij a := u (ij.1, a) ij.2
  left_inv _ := rfl
  right_inv _ := rfl

def feed (I : Type) (m r : ℕ) : Votes I m r ≃ (Fin m → Bundle m r I) where
  toFun v j i := v (i, j) ()
  invFun w ij _ := w ij.2 ij.1
  left_inv _ := rfl
  right_inv _ := rfl

def columns (O : Type) (m r : ℕ) : Bundle m (r + 1) O ≃ (Fin m → Bundle m r O) where
  toFun y j o := y o j
  invFun w o j := w j o
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Devices (m r : ℕ) := Address (width m) r → Local

/-- The prefix of a physical location determines exactly one recursive call. -/
def sub (d : Devices m (r + 1)) (s : Slot m) : Devices m r :=
  fun a => d (index m s, a)

/-- Compilation from leaf devices only. Each internal operation is a
composition or tensor product of its children up to wire permutations. -/
def compile (m : ℕ) : (r : ℕ) → {I O : Type} → [Fintype I] → [DecidableEq I] →
    [Fintype O] → [DecidableEq O] → (e : I ↪ Fin m) → (g : Gate I O) →
    (F : Labels (width m) r) → Devices m r → SupportedChannel (Run m r e g F)
  | 0, _, _, _, _, _, _, _, g, F, d => d () g F
  | r + 1, I, O, _, _, _, _, e, g, F, d => by
    let A := parallel fun ij : I × Fin m =>
      compile m r (singletonAt ij.2) (fan m) (F (index m (.inl (e ij.1, ij.2))))
        (sub d (.inl (e ij.1, ij.2)))
    let B := parallel fun ij : I × Fin m =>
      compile m r (Function.Embedding.refl _) (correct ij.2)
        (F (index m (.inr (.inl (e ij.1, ij.2))))) (sub d (.inr (.inl (e ij.1, ij.2))))
    let C := parallel fun j : Fin m =>
      compile m r e g (F (index m (.inr (.inr j)))) (sub d (.inr (.inr j)))
    let U := A.rewire (splitRows I m r) (Equiv.refl _)
    let V := B.rewire (transposeBank I m r) (Equiv.refl _)
    let W := C.rewire (feed I m r) (columns O m r)
    refine (U.thenDo (V.thenDo W)).weaken ?_
    rintro x y ⟨u, hu, v, hv, hw⟩
    exact ⟨u, v, fun i j => hu (i, j), fun i j => hv (i, j), hw⟩

/-- A nonzero Kraus matrix element, on its own actual input, propagates
a sparse disagreement through the complete recursively compiled circuit. -/
theorem compile_close [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    {k : ℕ} (hm : 4 * k < m) (e : I ↪ Fin m) (g : Gate I O)
    (F : Labels (width m) r) (d : Devices m r) (hf : Labels.Sparse k F)
    (a : (compile m r e g F d).channel.Index)
    (x : Bundle m r I) (y : Bundle m r O)
    (ha : (compile m r e g F d).channel.op a y x ≠ 0)
    (z : I → Bool) (hx : ∀ i, Labels.SparseDisagreement k (x i) (z i)) :
    ∀ o, Labels.SparseDisagreement k (y o) (g z o) :=
  ((compile m r e g F d).support a x y ha).close hm hf hx

end

end FTQCLean.AharonovBenOr.Repetition

/-!
## Parallel layers, input preparation and independent readout ports

The program has n banks of m wires. At each step a permutation can route
wires between banks, followed by arbitrary m-input, m-output basis gates.
This includes idle banks. Every time step has its own recovery. The input
layer loads a prescribed string from an *arbitrary* initial workspace.
Terminal readout has its own fault locations at every physical site.
-/

section

open Finset

namespace FTQCLean.AharonovBenOr.Repetition

noncomputable section

open SupportedChannel

abbrev Port (n m : ℕ) := Fin n × Fin m

abbrev Data (n m : ℕ) := Port n m → Bool

abbrev State (n m r : ℕ) := Bundle m r (Port n m)

abbrev Marks (n m r : ℕ) := Fin n → Labels (width m) r

abbrev Hardware (n m r : ℕ) := Fin n → Devices m r

structure Layer (n m : ℕ) where
  route : Equiv.Perm (Port n m)
  gate : Fin n → Gate (Fin m) (Fin m)

abbrev Program (n m t : ℕ) := Fin t → Layer n m

variable {m n t r k : ℕ}

def Layer.eval (s : Layer n m) (x : Data n m) : Data n m :=
  fun ij => s.gate ij.1 (fun j => x (s.route (ij.1, j))) ij.2

def load (z : Data n m) : Layer n m :=
  ⟨Equiv.refl _, fun i _ j => z (i, j)⟩

def computeProgram {n m : ℕ} : {t : ℕ} → Program n m t → Data n m → Data n m
  | 0, _, x => x
  | _ + 1, p, x => computeProgram (fun t => p t.succ) ((p 0).eval x)

def Near (k : ℕ) (x : State n m r) (z : Data n m) : Prop :=
  ∀ ij, Labels.SparseDisagreement k (x ij) (z ij)

def LayerRun (s : Layer n m) (F : Marks n m r) (x y : State n m r) : Prop :=
  ∀ i, Run m r (Function.Embedding.refl _) (s.gate i) (F i)
    (fun j => x (s.route (i, j))) (fun j => y (i, j))

def banks (e : Equiv.Perm (Port n m)) (r : ℕ) :
    State n m r ≃ (Fin n → Bundle m r (Fin m)) where
  toFun x i j := x (e (i, j))
  invFun v ij := v (e.symm ij).1 (e.symm ij).2
  left_inv x := by funext ij; simp
  right_inv v := by funext i j; simp

def layer (s : Layer n m) (F : Marks n m r) (d : Hardware n m r) :
    SupportedChannel (LayerRun s F) :=
  (parallel fun i => compile m r (Function.Embedding.refl _) (s.gate i) (F i) (d i)).rewire
    (banks s.route r) (banks (Equiv.refl _) r)

theorem LayerRun.near {s : Layer n m} {F : Marks n m r} {x y : State n m r}
    (h : LayerRun s F x y) (hm : 4 * k < m) (hf : ∀ i, Labels.Sparse k (F i))
    {z : Data n m} (hx : Near k x z) : Near k y (s.eval z) := by
  rintro ⟨i, j⟩
  exact (h i).close hm (hf i) (z := fun a => z (s.route (i, a)))
    (fun a => hx (s.route (i, a))) j

/-- In particular, initialization does not presuppose a clean encoded
state, a product input, or a functioning preparation at each site. -/
theorem loaded {z : Data n m} {F : Marks n m r} {x y : State n m r}
    (h : LayerRun (load z) F x y) (hm : 4 * k < m) (hf : ∀ i, Labels.Sparse k (F i)) :
    Near k y z := by
  rintro ⟨i, j⟩
  exact (h i).forced hm (hf i) j _ fun _ _ => rfl

def Steps {n m r : ℕ} : {t : ℕ} → Program n m t → (Fin t → Marks n m r) →
    State n m r → State n m r → Prop
  | 0, _, _, x, y => y = x
  | _ + 1, p, F, x, y =>
    ∃ z, LayerRun (p 0) (F 0) x z ∧ Steps (fun t => p t.succ) (fun t => F t.succ) z y

def execute {n m r : ℕ} : {t : ℕ} → (p : Program n m t) → (F : Fin t → Marks n m r) →
    (Fin t → Hardware n m r) → SupportedChannel (Steps p F)
  | 0, _, _, _ => embed (Function.Embedding.refl _)
  | _ + 1, p, F, d => (layer (p 0) (F 0) (d 0)).thenDo
      (execute (fun t => p t.succ) (fun t => F t.succ) (fun t => d t.succ))

theorem Steps.near {p : Program n m t} {F : Fin t → Marks n m r} {x y : State n m r}
    (h : Steps p F x y) (hm : 4 * k < m) (hf : ∀ t i, Labels.Sparse k (F t i))
    {z : Data n m} (hx : Near k x z) : Near k y (computeProgram p z) := by
  induction t generalizing x z with
  | zero =>
    have hy : y = x := h
    rw [hy]
    exact hx
  | succ t ih =>
    obtain ⟨v, hv, hw⟩ := h
    exact ih hw (fun t => hf t.succ) (hv.near hm (hf 0) hx)

/-- One actual single-bit terminal port. The channel can be chosen
adversarially on a marked site, even conditional on the global record. -/
abbrev Detector :=
  (f : Bool) → SupportedChannel (fun (x y : Bool) => f = false → y = x)

def cleanDetector : Detector :=
  fun _ => (compute (id : Bool → Bool)).weaken fun _ _ h _ => h

abbrev Detectors (m r : ℕ) := Address (width m) r → Detector

/-- A terminal readout uses just the last m of the padded child slots. -/
def Read {m : ℕ} : {r : ℕ} → Labels (width m) r → Labels m r → Labels m r → Prop
  | 0, F, x, y => F = false → y = x
  | _ + 1, F, x, y => ∀ j, Read (F (index m (.inr (.inr j)))) (x j) (y j)

def detector (m : ℕ) : (r : ℕ) → (F : Labels (width m) r) → Detectors m r →
    SupportedChannel (Read F)
  | 0, F, d => d () F
  | r + 1, F, d => parallel fun j : Fin m =>
      detector m r (F (index m (.inr (.inr j)))) (fun a => d (index m (.inr (.inr j)), a))

/-- The measured string is close with the sum of incoming and outgoing
budgets. The terminal ports do not require a fictitious perfect clock. -/
theorem Read.near {F : Labels (width m) r} {x y : Labels m r} {b : Bool}
    (h : Read F x y) (hf : Labels.Sparse k F) (hx : Labels.SparseDisagreement k x b) :
    Labels.SparseDisagreement (k + k) y b := by
  induction r with
  | zero =>
    have hy : y = x := h hf
    exact close_leaf.mpr (hy.trans (close_leaf.mp hx))
  | succ r ih =>
    rw [close_succ]
    apply le_trans _ ((card_union_le (erased k x b) (affected k F)).trans
      (Nat.add_le_add (close_succ.mp hx) (affected_le hf)))
    apply card_le_card
    intro j hj
    by_contra hb
    rw [mem_union, not_or] at hb
    exact mem_erased.mp hj (ih (h j) (sparse_at (.inr (.inr j)) hb.2)
      (by simpa only [mem_erased, not_not] using hb.1))

def decode (y : State n m r) : Data n m := fun ij => Labels.majority (y ij)

theorem decode_read {x y : State n m r} {z : Data n m}
    {F : Port n m → Labels (width m) r} (hm : 4 * k < m)
    (h : ∀ ij, Read (F ij) (x ij) (y ij)) (hf : ∀ ij, Labels.Sparse k (F ij))
    (hx : Near k x z) : decode y = z :=
  Labels.majority_array (k := k + k) (by omega) y z fun ij =>
    (h ij).near (hf ij) (hx ij)

end

end FTQCLean.AharonovBenOr.Repetition

end

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.Repetition.Quantum

open SupportedChannel

noncomputable section

/-!
## Exact coherence for unknown data in a repetition circuit

A Kraus matrix commutes with the logical X action *for each environment
label*. This stronger property prevents the syndrome environment from
learning the logical basis string. It holds for a separate, restricted
physical model of X noise. Arbitrary CPTP replacements need not have it.
-/

section

variable {X Y Z : Type}

def Cov (K : KrausFamily X Y) (a : X → X) (b : Y → Y) : Prop :=
  ∀ j y x, K.op j (b y) (a x) = K.op j y x

theorem Cov.comp [Fintype Y] {K : KrausFamily X Y} {L : KrausFamily Y Z}
    {a : X → X} {b : Y → Y} {c : Z → Z}
    (hK : Cov K a b) (hL : Cov L b c) (hb : Function.Involutive b) :
    Cov (L.comp K) a c := by
  rintro ⟨i, j⟩ z x
  change (L.op i * K.op j) (c z) (a x) = (L.op i * K.op j) z x
  rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp (hb.toPerm)]
  exact sum_congr rfl fun y _ => congrArg₂ (· * ·) (hL i z y) (hK j y x)

theorem Cov.reindex {U V : Type} {K : KrausFamily X Y} {a : X → X} {b : Y → Y}
    (hK : Cov K a b) (u : U ≃ X) (v : V ≃ Y) {f : U → U} {g : V → V}
    (hu : ∀ x, u (f x) = a (u x)) (hv : ∀ y, v (g y) = b (v y)) :
    Cov (K.reindex u v) f g := by
  intro i y x
  change K.op i (v (g y)) (u (f x)) = K.op i (v y) (u x)
  rw [hu, hv]
  exact hK i _ _

theorem Cov.parallel {ι : Type} [Fintype ι] [DecidableEq ι] {K : ι → KrausFamily X Y}
    (a : ι → X → X) (b : ι → Y → Y) (h : ∀ i, Cov (K i) (a i) (b i)) :
    Cov (KrausFamily.pi K) (fun x i => a i (x i)) (fun y i => b i (y i)) := by
  intro j y x
  change (∏ i, (K i).op (j i) (b i (y i)) (a i (x i))) =
    ∏ i, (K i).op (j i) (y i) (x i)
  exact prod_congr rfl fun i _ => h i _ _ _

theorem involutive_pi {ι : Type} (f : ι → X → X) (h : ∀ i, Function.Involutive (f i)) :
    Function.Involutive (fun x i => f i (x i)) := fun x => funext (fun i => h i (x i))

/-- The state of the discarded register is explicit, so the map is
specified on superpositions as well as on diagonal inputs. -/
def tagged [DecidableEq X] [DecidableEq Y] [Fintype Y] [DecidableEq Z] [Fintype Z]
    (g : X → Y) (tag : X → Z) (h : ∀ x y, g x = g y → tag x = tag y → x = y) :
    SupportedChannel (fun x y => y = g x) where
  channel := ⟨Z, fun z => Matrix.of fun y x => if y = g x ∧ z = tag x then 1 else 0⟩
  tp := by
    let B (z : Z) := Matrix.of fun (y : Y) (x : X) =>
      if y = g x ∧ z = tag x then (1 : ℂ) else 0
    change ∑ z, (B z)ᴴ * B z = 1
    ext x y
    rw [Matrix.sum_apply]
    by_cases hxy : x = y
    · subst y
      simp [B, Matrix.mul_apply, ite_and]
    · rw [Matrix.one_apply_ne hxy]
      refine sum_eq_zero fun z _ => ?_
      rw [Matrix.mul_apply]
      refine sum_eq_zero fun t _ => ?_
      by_cases hx : t = g x ∧ z = tag x
      · have hy : ¬(t = g y ∧ z = tag y) :=
          fun hy => hxy (h x y (hx.1.symm.trans hy.1) (hx.2.symm.trans hy.2))
        simp [B, hy]
      · simp [B, hx]
  support j x y h' := by
    change (if y = g x ∧ j = tag x then (1 : ℂ) else 0) ≠ 0 at h'
    by_contra hn
    simp [hn] at h'

theorem tagged_cov [DecidableEq X] [DecidableEq Y] [Fintype Y] [DecidableEq Z] [Fintype Z]
    (g : X → Y) (tag : X → Z) (h : ∀ x y, g x = g y → tag x = tag y → x = y)
    (a : X → X) (b : Y → Y) (hb : Function.Injective b)
    (hg : ∀ x, g (a x) = b (g x)) (ht : ∀ x, tag (a x) = tag x) :
    Cov (tagged g tag h).channel a b := by
  intro j y x
  change Z at j
  change (if b y = g (a x) ∧ j = tag (a x) then (1 : ℂ) else 0) =
    if y = g x ∧ j = tag x then 1 else 0
  simp only [hg, ht, hb.eq_iff]

variable {m r : ℕ} {I : Type}

def flip (b x : I → Bool) : I → Bool := fun i => x i ^^ b i

theorem flip_involutive (b : I → Bool) : Function.Involutive (flip b) := by
  intro x
  funext i
  simp [flip]

def shift (b : Bool) (x : Labels m r) : Labels m r :=
  Labels.zip Bool.xor x (Labels.constant b r)

theorem shift_involutive (b : Bool) : Function.Involutive (shift (m := m) (r := r) b) := by
  intro x
  induction r with
  | zero => cases b <;> cases x <;> rfl
  | succ r ih => exact funext fun i => ih (x i)

def slide (b : I → Bool) (x : Bundle m r I) : Bundle m r I := fun i => shift (b i) (x i)

theorem slide_involutive (b : I → Bool) :
    Function.Involutive (slide (m := m) (r := r) b) :=
  involutive_pi _ (fun i => shift_involutive (b i))

theorem slide_succ (b : I → Bool) (x : Bundle m (r + 1) I) (i : I) (j : Fin m) :
    slide b x i j = shift (b i) (x i j) := rfl

end

/-!
## Physical instruments that preserve the unknown basis amplitudes

A reversible gate or fanout records no input information. The correction
instrument retains the XOR of each input with its corrected output.
Marked ports allow arbitrary CPTP X noise with translation-invariant
individual Kraus matrices, including coherent sums of bit flips.
-/

section

variable {I O : Type} {m : ℕ}

def pivot (y : O → Bool) : Bool := by
  classical
  exact if h : Nonempty O then y (Classical.choice h) else false

def garbage (g : Gate I O) (x : I → Bool) : I → Bool := by
  classical
  exact if Function.Injective g then fun _ => false else fun i => x i ^^ pivot (g x)

theorem garbage_injective (g : Gate I O) (x y : I → Bool)
    (hg : g x = g y) (ht : garbage g x = garbage g y) : x = y := by
  classical
  by_cases h : Function.Injective g
  · exact h hg
  funext i
  have he := congrFun ht i
  simp only [garbage, ite_eq_right h, hg] at he
  exact Bool.xor_left_inj.mp he

structure Compatible (g : Gate I O) (a : I → Bool) (b : O → Bool) : Prop where
  map : ∀ x, g (flip a x) = flip b (g x)
  clean : Function.Injective g ∨ (Nonempty O ∧ ∀ i o, a i = b o)

theorem Compatible.tag {g : Gate I O} {a : I → Bool} {b : O → Bool}
    (h : Compatible g a b) (x : I → Bool) : garbage g (flip a x) = garbage g x := by
  classical
  by_cases hi : Function.Injective g
  · simp [garbage, hi]
  obtain ⟨hne, ha⟩ := h.clean.resolve_left hi
  funext i
  simp only [garbage, ite_eq_right hi, h.map, pivot, dite_eq_left hne, flip,
    ha i (Classical.choice hne)]
  cases x i <;> cases g x (Classical.choice hne) <;> cases b (Classical.choice hne) <;> rfl

theorem fan_compatible (j : Fin m) (b : Bool) :
    Compatible (fan m) (fun _ => b) (fun _ => b) :=
  ⟨fun _ => rfl, .inl fun _ _ h => funext fun _ => congrFun h j⟩

theorem correct_compatible (j : Fin m) (b : Bool) :
    Compatible (correct j) (fun _ => b) (fun _ => b) := by
  refine ⟨fun x => ?_, .inr ⟨inferInstance, fun _ _ => rfl⟩⟩
  have he : syndrome j (flip (fun _ => b) x) = syndrome j x := by
    funext i
    simp only [syndrome, flip]
    cases x i <;> cases x j <;> cases b <;> rfl
  funext u
  simp only [correct, he, flip]
  exact Bool.xor_right_comm _ _ _

structure XNoise (O : Type) [Fintype O] [DecidableEq O] where
  channel : KrausFamily (O → Bool) (O → Bool)
  tp : channel.IsTP
  commutes : ∀ b, Cov channel (flip b) (flip b)

/-- A concrete adversarial error can flip any subset of the output
ports together. The choice can depend on the physical fault draw. -/
def flips [Fintype O] [DecidableEq O] (u : O → Bool) : XNoise O where
  channel := (embed ⟨flip u, (flip_involutive u).injective⟩).channel
  tp := (embed ⟨flip u, (flip_involutive u).injective⟩).tp
  commutes b := by
    intro j y x
    have hc : flip u (flip b x) = flip b (flip u x) := by
      funext i
      exact Bool.xor_right_comm _ _ _
    change (if flip b y = flip u (flip b x) then (1 : ℂ) else 0) =
      if y = flip u x then 1 else 0
    simp only [hc, (flip_involutive b).injective.eq_iff]

abbrev Model := ∀ {I O : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O],
  Gate I O → XNoise O

def active (K : Model) : Local := fun {_ _} _ _ _ _ g f =>
  let B := tagged g (garbage g) (garbage_injective g)
  if h : f = false then B.weaken (fun _ _ he _ => he)
  else (B.thenDo (arbitrary (K g).channel (K g).tp)).weaken fun _ _ _ hf => (h hf).elim

theorem active_cov [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (K : Model) (g : Gate I O) {a : I → Bool} {b : O → Bool} (h : Compatible g a b)
    (f : Bool) : Cov (active K g f).channel (flip a) (flip b) := by
  have hc := tagged_cov g (garbage g) (garbage_injective g) (flip a) (flip b)
    (flip_involutive b).injective h.map h.tag
  cases f
  · exact hc
  · exact hc.comp ((K g).commutes b) (flip_involutive b)

end

/-!
## Noise-resilient translation through every recursive call

The fanouts copy the same logical translation into each private column.
The syndrome gates erase only relative information. No sparsity is used
for this covariance identity. Sparsity will be used to identify the
decoded output support independently.
-/

section

variable {I O : Type} {m r : ℕ}

abbrev Field (m r : ℕ) := Address (width m) r → Model

def install (d : Field m r) : Devices m r := fun j => active (d j)

def child (d : Field m (r + 1)) (s : Slot m) : Field m r :=
  fun a => d (index m s, a)

def rowShift (a : I → Bool) (x : Rows I m r) : Rows I m r :=
  fun ij => slide (fun _ => a ij.1) (x ij)

def voteShift (a : I → Bool) (x : Votes I m r) : Votes I m r :=
  fun ij => slide (fun _ => a ij.1) (x ij)

theorem compile_cov [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    (e : I ↪ Fin m) (g : Gate I O) (f : Labels (width m) r) (d : Field m r)
    {a : I → Bool} {b : O → Bool} (h : Compatible g a b) :
    Cov (compile m r e g f (install d)).channel (slide a) (slide b) := by
  induction r generalizing I O with
  | zero => exact active_cov (d ()) g h f
  | succ r ih =>
    let A (ij : I × Fin m) :=
      compile m r (singletonAt ij.2) (fan m) (f (index m (.inl (e ij.1, ij.2))))
        (install (child d (.inl (e ij.1, ij.2))))
    let B (ij : I × Fin m) :=
      compile m r (Function.Embedding.refl _) (correct ij.2)
        (f (index m (.inr (.inl (e ij.1, ij.2)))))
        (install (child d (.inr (.inl (e ij.1, ij.2)))))
    let C (j : Fin m) := compile m r e g (f (index m (.inr (.inr j))))
      (install (child d (.inr (.inr j))))
    have ha : Cov (parallel A).channel (voteShift a) (rowShift a) :=
      Cov.parallel (K := fun i => (A i).channel)
        (fun ij => slide (fun _ => a ij.1)) (fun ij => slide (fun _ => a ij.1))
        (fun ij => ih _ _ _ _ (fan_compatible ij.2 (a ij.1)))
    have hb : Cov (parallel B).channel (rowShift a) (voteShift a) :=
      Cov.parallel (K := fun i => (B i).channel)
        (fun ij => slide (fun _ => a ij.1)) (fun ij => slide (fun _ => a ij.1))
        (fun ij => ih _ _ _ _ (correct_compatible ij.2 (a ij.1)))
    have hc : Cov (parallel C).channel (fun x j => slide a (x j)) (fun y j => slide b (y j)) :=
      Cov.parallel (K := fun i => (C i).channel) _ _ (fun j => ih _ _ _ _ h)
    have hu := ha.reindex (splitRows I m r) (Equiv.refl _) (f := slide a)
      (g := rowShift a) (fun _ => rfl) (fun _ => rfl)
    have hv := hb.reindex (transposeBank I m r) (Equiv.refl _) (f := rowShift a)
      (g := voteShift a) (fun _ => rfl) (fun _ => rfl)
    have hw := hc.reindex (feed I m r) (columns O m r) (f := voteShift a)
      (g := slide b) (fun _ => rfl) (fun _ => rfl)
    have hr : Function.Involutive (rowShift (m := m) (r := r) a) :=
      fun x => funext (fun ij => slide_involutive _ (x ij))
    have ht : Function.Involutive (voteShift (m := m) (r := r) a) :=
      fun x => funext (fun ij => slide_involutive _ (x ij))
    exact hu.comp (hv.comp hw ht) hr

end

/-!
## Reversible affine quantum networks

Every parallel bank can perform its own affine permutation, including
a CNOT, with arbitrary inter-bank routing. Translation identities are
propagated through the actual execution, using the same physical draws
and devices on both sides of each identity.
-/

section

variable {n m t r : ℕ} {I : Type}

def delta (x y : I → Bool) := flip x y

theorem flip_delta (x y : I → Bool) : flip (delta x y) x = y := by
  funext i
  simp only [delta, flip]
  cases x i <;> cases y i <;> rfl

structure Affine (g : Gate I I) : Prop where
  inj : Function.Injective g
  translate : ∀ x y z, g (flip (delta x y) z) = flip (delta (g x) (g y)) (g z)

theorem Affine.compatible {g : Gate I I} (h : Affine g) (x y : I → Bool) :
    Compatible g (delta x y) (delta (g x) (g y)) := ⟨h.translate x y, .inl h.inj⟩

theorem affine_id : Affine (id : Gate I I) := ⟨Function.injective_id, fun _ _ _ => rfl⟩

def cnot [DecidableEq I] (i j : I) : Gate I I :=
  fun x k => if k = j then x j ^^ x i else x k

theorem affine_cnot [DecidableEq I] (i j : I) (h : i ≠ j) : Affine (cnot i j) where
  inj := by
    refine Function.Involutive.injective ?_
    intro x
    funext k
    by_cases hk : k = j
    · simp [cnot, hk, h]
    · simp [cnot, hk]
  translate x y z := by
    funext k
    by_cases hk : k = j
    · subst k
      simp only [flip, delta, cnot, ite_true]
      cases x i <;> cases x j <;> cases y i <;> cases y j <;> cases z i <;> cases z j <;> rfl
    · simp [flip, delta, cnot, hk]

def Reversible (p : Program n m t) : Prop := ∀ j i, Affine ((p j).gate i)

theorem eval_inj (v : Layer n m) (h : ∀ i, Affine (v.gate i)) :
    Function.Injective v.eval := by
  intro x y he
  funext i
  obtain ⟨⟨a, j⟩, rfl⟩ := v.route.surjective i
  have hh : v.gate a (fun b => x (v.route (a, b))) =
      v.gate a (fun b => y (v.route (a, b))) := funext (fun b => congrFun he (a, b))
  exact congrFun ((h a).inj hh) j

theorem compute_inj {p : Program n m t} (hp : Reversible p) :
    Function.Injective (computeProgram p) := by
  induction t with
  | zero => exact Function.injective_id
  | succ t ih =>
    exact (ih (p := fun j => p j.succ) (fun j => hp j.succ)).comp
      (eval_inj (p 0) (hp 0))

abbrev Rack (n m r : ℕ) := Fin n → Field m r

def plant (d : Rack n m r) : Hardware n m r := fun i => install (d i)

theorem layer_cov (v : Layer n m) (hv : ∀ i, Affine (v.gate i))
    (F : Marks n m r) (d : Rack n m r) (x y : Data n m) :
    Cov (layer v F (plant d)).channel (slide (delta x y))
      (slide (delta (v.eval x) (v.eval y))) := by
  let G (i : Fin n) :=
    compile m r (Function.Embedding.refl _) (v.gate i) (F i) (install (d i))
  let row (x : Data n m) (i : Fin n) : Fin m → Bool := fun j => x (v.route (i, j))
  have ha := Cov.parallel (K := fun i => (G i).channel)
    (fun i => slide (delta (row x i) (row y i)))
    (fun i => slide (delta (v.gate i (row x i)) (v.gate i (row y i))))
    (fun i => compile_cov _ _ _ _ ((hv i).compatible (row x i) (row y i)))
  exact ha.reindex (banks v.route r) (banks (Equiv.refl _) r) (fun _ => rfl) (fun _ => rfl)

theorem execute_cov {p : Program n m t} (hp : Reversible p)
    (F : Fin t → Marks n m r) (d : Fin t → Rack n m r) (x y : Data n m) :
    Cov (execute p F (fun a => plant (d a))).channel
      (slide (delta x y)) (slide (delta (computeProgram p x) (computeProgram p y))) := by
  induction t generalizing x y with
  | zero =>
    intro i v u
    change (if slide (delta x y) v = slide (delta x y) u then (1 : ℂ) else 0) =
      if v = u then 1 else 0
    simp only [(slide_involutive (m := m) (r := r) (delta x y)).injective.eq_iff]
  | succ t ih =>
    exact (layer_cov (p 0) (hp 0) (F 0) (d 0) x y).comp
      (ih (p := fun j => p j.succ) (fun j => hp j.succ) (fun j => F j.succ)
        (fun j => d j.succ) ((p 0).eval x) ((p 0).eval y))
      (slide_involutive _)

end

/-!
## Unknown quantum data through the affine network

The input boundary is the ideal repetition isometry. The output
majorities are extracted coherently, with only the XOR residual left
in the environment. Every individual good Kraus operator is a scalar
multiple of the same ideal *linear* map, also on off-diagonal inputs.
-/

section

variable {n m t r k : ℕ}

def encode (r : ℕ) (x : Data n m) : State n m r := fun i => Labels.constant (x i) r

theorem encode_near (x : Data n m) : Near k (encode r x) x := fun _ => close_constant _ _

theorem encode_injective (hm : 0 < m) : Function.Injective (encode (n := n) (m := m) r) := by
  have he (x : Data n m) : decode (encode r x) = x :=
    Labels.majority_array (k := 0) (by omega) _ _ (encode_near x)
  exact Function.LeftInverse.injective (g := decode) he

theorem slide_encode (x y : Data n m) :
    slide (delta x y) (encode r x) = encode r y := by
  have aux (a b : Bool) :
      shift (m := m) (b ^^ a) (Labels.constant a r) = Labels.constant b r := by
    induction r with
    | zero => cases a <;> cases b <;> rfl
    | succ r ih => exact funext fun _ => ih
  exact funext fun i => aux _ _

theorem slide_delta (x y : Data n m) (z : State n m r) :
    slide (delta x y) (slide x z) = slide y z := by
  have aux (a b : Bool) (v : Labels m r) :
      shift (b ^^ a) (shift a v) = shift b v := by
    clear z
    induction r with
    | zero => cases a <;> cases b <;> cases v <;> rfl
    | succ r ih => exact funext fun i => ih (v i)
  exact funext fun i => aux (x i) (y i) (z i)

def residual (u : State n m r) : State n m r := slide (decode u) u

theorem residual_inj (x y : State n m r) (h : decode x = decode y)
    (hu : residual x = residual y) : x = y := by
  unfold residual at hu
  rw [h] at hu
  exact (slide_involutive _).injective hu

def encoder (n r : ℕ) (hm : 0 < m) :=
  embed (⟨encode r, encode_injective hm⟩ : Data n m ↪ State n m r)

def decoder (n m r : ℕ) :=
  tagged (decode : State n m r → Data n m) residual residual_inj

def transmit (hm : 0 < m) (K : KrausFamily (State n m r) (State n m r)) :=
  (decoder n m r).channel.comp (K.comp (encoder n r hm).channel)

theorem transmit_tp (hm : 0 < m) {K : KrausFamily (State n m r) (State n m r)}
    (h : K.IsTP) : (transmit hm K).IsTP :=
  (decoder n m r).tp.comp (h.comp (encoder n r hm).tp)

theorem transmit_entry (hm : 0 < m) (K : KrausFamily (State n m r) (State n m r))
    (z : State n m r) (j : K.Index) (a : (encoder n r hm).channel.Index) (y x : Data n m) :
    (transmit hm K).op (z, j, a) y x =
      if y = decode (slide y z) then K.op j (slide y z) (encode r x) else 0 := by
  let V := (encoder n r hm).channel.op a
  let A := (decoder n m r).channel.op z
  have he (u : State n m r) : (K.op j * V) u x = K.op j u (encode r x) := by
    change (∑ t, K.op j u t * (if t = encode r x then (1 : ℂ) else 0)) = _
    simp
  change (A * (K.op j * V)) y x = _
  rw [Matrix.mul_apply, sum_eq_single (slide y z)]
  · rw [he]
    change (if y = decode (slide y z) ∧ z = residual (slide y z) then (1 : ℂ) else 0) * _ = _
    by_cases h : y = decode (slide y z)
    · have h' : z = residual (slide y z) := by
        unfold residual
        rw [← h, slide_involutive y z]
      rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h, one_mul]
    · rw [ite_eq_right (fun hh => h hh.1), ite_eq_right h, zero_mul]
  · intro u _ hu
    have h : ¬(y = decode u ∧ z = residual u) := by
      rintro ⟨rfl, rfl⟩
      exact hu (slide_involutive (decode u) u).symm
    change (if y = decode u ∧ z = residual u then (1 : ℂ) else 0) * _ = _
    rw [ite_eq_right h, zero_mul]
  · simp

def exactMatrix (g : Data n m → Data n m) : Matrix (Data n m) (Data n m) ℂ :=
  Matrix.of fun y x => if y = g x then 1 else 0

def logical (p : Program n m t) := KrausFamily.single (exactMatrix (computeProgram p))

theorem logical_tp (p : Program n m t) (h : Reversible p) : (logical p).IsTP :=
  (embed ⟨computeProgram p, compute_inj h⟩).tp

/-- On good events no environment label distinguishes two logical
basis columns. This is stronger than correct marginal output bits. -/
theorem proportional (hm : 4 * k < m) {p : Program n m t} (hp : Reversible p)
    (F : Fin t → Marks n m r) (d : Fin t → Rack n m r)
    (hf : ∀ a i, Labels.Sparse k (F a i)) :
    let K := (execute p F (fun a => plant (d a))).channel
    ∀ j : (transmit (by omega : 0 < m) K).Index, ∃ c : ℂ,
      (transmit (by omega : 0 < m) K).op j = c • exactMatrix (computeProgram p) := by
  intro K
  rintro ⟨z, j, a⟩
  change State n m r at z
  let x₀ : Data n m := fun _ => false
  let g := computeProgram p
  let c := K.op j (slide (g x₀) z) (encode r x₀)
  have he (x : Data n m) : K.op j (slide (g x) z) (encode r x) = c := by
    have hx := execute_cov hp F d x₀ x j (slide (g x₀) z) (encode r x₀)
    dsimp only [g] at hx
    rw [slide_encode, slide_delta] at hx
    exact hx
  have hs (x : Data n m) (u : State n m r) (h : K.op j u (encode r x) ≠ 0) :
      decode u = g x :=
    Labels.majority_array (k := k) (by omega) _ _
      (((execute p F (fun a => plant (d a))).support j _ _ h).near hm hf (encode_near x))
  refine ⟨c, ?_⟩
  ext y x
  refine (transmit_entry (by omega) K z j a y x).trans ?_
  rw [Matrix.smul_apply, exactMatrix, Matrix.of_apply, smul_eq_mul]
  change (if y = decode (slide y z) then K.op j (slide y z) (encode r x) else 0) =
    c * (if y = g x then 1 else 0)
  by_cases hv : K.op j (slide y z) (encode r x) = 0
  · by_cases hy : y = g x
    · subst y
      rw [he] at hv
      simp [hv, he]
    · simp [hv, hy]
  · rw [hs x _ hv]
    by_cases hy : y = g x
    · subst y
      simp [he]
    · simp [hy]

end

end

end FTQCLean.AharonovBenOr.Repetition.Quantum

end
