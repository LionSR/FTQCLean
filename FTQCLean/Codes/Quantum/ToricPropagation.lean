/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricInstrument

/-!
# Pauli propagation in the four-layer toric extraction circuit

The X pattern follows the CNOTs on computational basis labels. The Z pattern
follows their transposes. A gate fault is inserted after its CNOT, so only the
remaining matchings conjugate it. The phase convention is `i^k X^x Z^z`.
-/

open Matrix Finset ManyBody QuantumCircuit

namespace Toric.Extraction

variable {L : ℕ}

inductive Sector | x | z
  deriving DecidableEq, Repr

/-- Ancilla bits that can propagate to later data in this sector. -/
def Sector.spreads : Sector → Anc L → Bool
  | .x, .inl _ | .z, .inr _ => true
  | .x, .inr _ | .z, .inl _ => false

/-- Binary action on the two ends of every disjoint interaction. -/
def act (s : Sector) (d : Direction) (u : Bits L) : Bits L :=
  Sum.elim (fun a => if s.spreads a then u (.inl a) else u (.inl a) + u (.inr (partner d a)))
    (fun e => let a := (partner d).symm e
              if s.spreads a then u (.inr e) + u (.inl a) else u (.inr e))

private theorem wire_ext (d : Direction) {u v : Bits L}
    (ha : ∀ a, u (.inl a) = v (.inl a))
    (he : ∀ a, u (.inr (partner d a)) = v (.inr (partner d a))) : u = v := by
  funext w
  cases w with
  | inl a => exact ha a
  | inr e => simpa using he ((partner d).symm e)

theorem act_x (d : Direction) (u : Bits L) : act .x d u = step d u := by
  apply wire_ext d
  · rintro (v | v) <;> rfl
  · rintro (v | v) <;> simp [act, step, Sector.spreads] <;> rfl

theorem act_add (s : Sector) (d : Direction) (u v : Bits L) :
    act s d (u + v) = act s d u + act s d v := by
  apply wire_ext d <;> intro a <;>
    simp only [act, Sum.elim_inl, Sum.elim_inr, Equiv.symm_apply_apply, Pi.add_apply] <;>
    split <;> abel

private theorem dot_pairs (d : Direction) (u v : Bits L) :
    u ⬝ᵥ v = ∑ a, (u (.inl a) * v (.inl a) + u (.inr (partner d a)) * v (.inr (partner d a))) := by
  rw [dotProduct, Fintype.sum_sum_type, Finset.sum_add_distrib]
  congr 1
  exact ((partner d).sum_comp _).symm

/-- Transposed propagation preserves the exponent of the Pauli sign. -/
theorem dot_act (d : Direction) (z u : Bits L) : act .z d z ⬝ᵥ act .x d u = z ⬝ᵥ u := by
  rw [dot_pairs d, dot_pairs d z u]
  apply sum_congr rfl
  rintro (v | v) _ <;> simp only [act, Sector.spreads, Sum.elim_inl, Sum.elim_inr,
    Equiv.symm_apply_apply, Bool.false_eq_true, ite_false, ite_true] <;>
    simp only [add_mul, mul_add] <;> abel_nf <;>
    simp only [show ∀ t : F2, (2 : ℤ) • t = 0 by decide, zero_add]

/-- Full Pauli after crossing one matching, including its global phase. -/
def propagate (d : Direction) (P : Pauli (Wire L)) : Pauli (Wire L) :=
  ⟨act .x d P.x, act .z d P.z, P.phase⟩

/-- Exact intertwining equality for the actual QICLean layer Kraus operator. -/
theorem layer_pauli (d : Direction) (p : (layer L d).Index) (P : Pauli (Wire L)) :
    (layer L d).kraus KrausGate.ev p * Pauli.toMatrix P =
      Pauli.toMatrix (propagate d P) * (layer L d).kraus KrausGate.ev p := by
  ext y u
  simp only [Matrix.mul_apply, layer_kraus, Pauli.toMatrix_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', mem_univ, ite_true, ite_mul, one_mul, zero_mul, mul_one]
  simp only [← act_x, act_add, propagate, dot_act]


/-- Star, face and data components of a binary pattern on physical wires. -/
def stars (u : Bits L) (v : Site L) : F2 := u (.inl (.inl v))
def faces (u : Bits L) (v : Site L) : F2 := u (.inl (.inr v))
def data (u : Bits L) (e : Edge L) : F2 := u (.inr e)

private theorem pack_eta (u : Bits L) : pack (stars u) (faces u) (data u) = u := by
  funext w; rcases w with (v | u) | e <;> rfl

private theorem pack_add (a b : Site L → F2) (c : Edge L → F2) (u : Bits L) :
    pack a b c + u = pack (a + stars u) (b + faces u) (c + data u) := by
  funext w; rcases w with (v | v) | e <;> rfl

private theorem dot_pack (u : Bits L) (a b : Site L → F2) (c : Edge L → F2) :
    u ⬝ᵥ pack a b c = (stars u ⬝ᵥ a) + (faces u ⬝ᵥ b) + (data u ⬝ᵥ c) := by
  simp only [dotProduct, Fintype.sum_sum_type]
  rfl

def bitSign (a : F2) : ℂ := (-1 : ℂ) ^ a.val

theorem sign_add (a b : F2) : bitSign (a+b) = bitSign a * bitSign b := by
  simp only [bitSign, ← Pauli.phaseChar_toPhase, map_add, AddChar.map_add_eq_mul]

theorem prod_character {ι : Type} [Fintype ι] (r a : ι → F2) :
    (∏ v, (-1 : ℂ) ^ ((r v).val * (a v).val)) = bitSign (r ⬝ᵥ a) := by
  classical
  have h (s : Finset ι) : (∏ v ∈ s, (-1 : ℂ) ^ ((r v).val * (a v).val)) =
      bitSign (∑ v ∈ s, r v * a v) := by
    induction s using Finset.induction_on with
    | empty => simp [bitSign]
    | @insert v s hv ih =>
      rw [prod_insert hv, sum_insert hv, sign_add, ih]
      congr 1
      rcases F2.eq_zero_or_eq_one (r v) with h | h <;> simp [h, bitSign,
        show (1 : F2).val = 1 from rfl]
  exact h univ

private theorem character_eq (r a : Site L → F2) : character r a = bitSign (r ⬝ᵥ a) :=
  prod_character r a

private theorem add_eq_iff {ι : Type*} (u v w : ι → F2) : u + v = w ↔ u = w + v := by
  constructor <;> intro h
  · rw [← h, add_assoc, F2.vec_add_self, add_zero]
  · rw [h, add_assoc, F2.vec_add_self, add_zero]

theorem mul_pauli {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ (ι → F2) ℂ) (P : Pauli ι) (y : κ) (x : ι → F2) :
    (A * Pauli.toMatrix P) y x =
      A y (x + P.x) * (Complex.I ^ P.phase.val * bitSign (P.z ⬝ᵥ x)) := by
  simp [Matrix.mul_apply, Pauli.toMatrix_apply, mul_ite, bitSign]

theorem pauli_mul {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (P : Pauli ι) (A : Matrix (ι → F2) κ ℂ) (y : ι → F2) (x : κ) :
    (Pauli.toMatrix P * A) y x =
      (Complex.I ^ P.phase.val * bitSign (P.z ⬝ᵥ (y + P.x))) * A (y + P.x) x := by
  have eq_shift (u : ι → F2) : y = u + P.x ↔ u = y + P.x :=
    eq_comm.trans (add_eq_iff _ _ _)
  simp [Matrix.mul_apply, Pauli.toMatrix_apply, eq_shift, ite_mul, bitSign]

/-- The Pauli on surviving data. Its phase includes the incoming Pauli's global phase. -/
def dataPauli (P : Pauli (Wire L)) : Pauli (Edge L) := ⟨data P.x, data P.z, P.phase⟩

/-- A Z component flips an X-basis star outcome and an X component flips a Z-basis face outcome. -/
def readFlip (P : Pauli (Wire L)) : Anc L → F2 := Sum.elim (stars P.z) (faces P.x)

/-- Scalar from contracting the Pauli on the destructively measured ancillas. -/
def readPhase (r : Anc L → F2) (P : Pauli (Wire L)) : ℂ :=
  bitSign (((r ∘ Sum.inl) ⬝ᵥ stars P.x) + (faces P.z ⬝ᵥ ((r ∘ Sum.inr) + faces P.x)))

theorem norm_readPhase (r : Anc L → F2) (P : Pauli (Wire L)) : ‖readPhase r P‖ = 1 := by
  simp [readPhase, bitSign]

/-- Exact readout branch identity, including its scalar. Readout flips and data Paulis
are different outputs even when the fault arose at a single two-qubit location. -/
theorem readK_pauli (r : Anc L → F2) (P : Pauli (Wire L)) :
    readK r * Pauli.toMatrix P = readPhase r P •
      (Pauli.toMatrix (dataPauli P) * readK (r + readFlip P)) := by
  ext y w
  obtain ⟨s,f,d,hw⟩ : ∃ s f d, pack s f d = w := ⟨_, _, _, pack_eta w⟩
  subst w
  rw [mul_pauli, Matrix.smul_apply, pauli_mul, pack_add, readK_apply, readK_apply, dot_pack]
  change _ = readPhase r P * ((Complex.I ^ P.phase.val * bitSign (data P.z ⬝ᵥ (y + data P.x))) *
    ((_ * character ((r ∘ Sum.inl) + stars P.z) s) *
      (if f = (r ∘ Sum.inr) + faces P.x then 1 else 0) * (if y + data P.x = d then 1 else 0)))
  simp only [add_eq_iff f (faces P.x) (r ∘ Sum.inr), add_eq_iff y (data P.x) d]
  by_cases hf : f = (r ∘ Sum.inr) + faces P.x <;> by_cases hy : y = d + data P.x <;>
    simp only [hf, hy, ite_true, ite_false, mul_one, mul_zero, zero_mul]
  subst f
  subst y
  simp only [character_eq, readPhase, add_dotProduct, dotProduct_add, sign_add, add_assoc,
    F2.vec_add_self, add_zero]
  ring


/-- Pauli insertions grouped by time in one extraction round. An insertion acts
after the indicated physical operation. The readout register is classical. -/
structure Insertions (L : ℕ) where
  prepared : Pauli (Wire L)
  afterCnot : Direction → Pauli (Wire L)
  readError : Anc L → F2
  outputIdle : Pauli (Edge L)

/-- The four matchings, in physical time order. -/
def schedule : List Direction := [.east, .north, .south, .west]

/-- Translate a Pauli frame through later CNOTs and multiply each fresh fault on the left. -/
def frameAfter (h : Insertions L) (ds : List Direction) (P : Pauli (Wire L)) : Pauli (Wire L) :=
  ds.foldl (fun F d => h.afterCnot d * propagate d F) P

/-- Matrix of a prefix with an actual Pauli insertion on each matching's outputs. -/
noncomputable def runAfter (h : Insertions L) (ds : List Direction)
    (A : Matrix (Bits L) (Edge L → F2) ℂ) :=
  ds.foldl (fun B d => Pauli.toMatrix (h.afterCnot d) * (matchK L d * B)) A

private theorem commute_prefix (h : Insertions L) (ds : List Direction) (P : Pauli (Wire L))
    (A : Matrix (Bits L) (Edge L → F2) ℂ) :
    runAfter h ds (Pauli.toMatrix P * A) = Pauli.toMatrix (frameAfter h ds P) *
      ds.foldl (fun B d => matchK L d * B) A := by
  induction ds generalizing P A with
  | nil => rfl
  | cons d rest ih =>
    have hc : matchK L d * Pauli.toMatrix P = Pauli.toMatrix (propagate d P) * matchK L d :=
      layer_pauli d _ P
    have e : ∀ B, runAfter h (d :: rest) B =
        runAfter h rest (Pauli.toMatrix (h.afterCnot d) * (matchK L d * B)) := fun _ => rfl
    rw [e]
    rw [← Matrix.mul_assoc (matchK L d), hc, Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← map_mul, ih]
    rfl

/-- The actual branch matrix with faults inserted between QICLean Kraus factors.
The external label `r` includes a possible classical flip after the destructive measurement. -/
noncomputable def faultyOperator (h : Insertions L) (r : Anc L → F2) :
    Matrix (Edge L → F2) (Edge L → F2) ℂ :=
  Pauli.toMatrix h.outputIdle * (readK (r + h.readError) *
    runAfter h schedule (Pauli.toMatrix h.prepared * prepK L))

def Insertions.finalFrame (h : Insertions L) : Pauli (Wire L) := frameAfter h schedule h.prepared

def Insertions.output (h : Insertions L) : Pauli (Edge L) := h.outputIdle * dataPauli h.finalFrame

def Insertions.flip (h : Insertions L) : Anc L → F2 := h.readError + readFlip h.finalFrame

/-- Factorization of every faulty branch on arbitrary data. Only the displayed
unit-modulus ancilla scalar is discarded when passing to an outcome probability. -/
theorem faultyOperator_eq (h : Insertions L) (r : Anc L → F2) :
    faultyOperator h r = readPhase (r + h.readError) h.finalFrame •
      (Pauli.toMatrix h.output * dataOperator ((recordEquiv L).symm (r + h.flip))) := by
  unfold faultyOperator
  rw [commute_prefix, ← Matrix.mul_assoc (readK _), readK_pauli,
    Matrix.smul_mul, Matrix.mul_smul, dataOperator_factor]
  have hr : record ((recordEquiv L).symm (r + h.flip)) = r + h.flip :=
    (recordEquiv L).apply_symm_apply _
  rw [hr]
  simp only [Insertions.output, Insertions.flip, Insertions.finalFrame, map_mul, schedule,
    List.foldl_cons, List.foldl_nil, Matrix.mul_assoc, add_assoc]

end Toric.Extraction
