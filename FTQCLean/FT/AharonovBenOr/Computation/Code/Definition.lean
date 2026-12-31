/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.Threshold

/-!
# Computation codes: Definitions 17 and 20

The data of a quantum computation code of Section 7.1, spread and correction in Definitions 15 to
17, the gate families, and the range clause for a clean correction.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

variable {T X Y Z : Ports}

/-!
## Block deviations and single added faults in Definitions 15–17

The unchanged marginal includes an untouched reference register.
The comparison uses an occupied path on the actual timed procedure.
Bounds on the old path are uniform over its channel choices.
The new path may choose arbitrary noise, including a joint channel
across the struck outputs of its augmented row.
-/

section

open scoped ComplexOrder

namespace ComputationCode

variable {R : Ports}

/-- Marginal on the complement of s, retaining the reference. -/
def outside (s : Finset A) (ρ : Act Q (side A R) (side A R))
    (x y : GoodPart Q s × Wire R Q) : ℂ :=
  ∑ d : BadPart Q s,
    ρ ((split A R Q).symm ((apart Q s).symm (d, x.1), x.2))
      ((split A R Q).symm ((apart Q s).symm (d, y.1), y.2))

def Deviation (part : A → J) (n : J → ℕ)
    (ρ σ : Act Q (side A R) (side A R)) : Prop := by
  classical
  exact ∃ s : Finset A, (∀ j, (s.filter (fun a => part a = j)).card ≤ n j) ∧
    outside s ρ = outside s σ

def schedule (u : Script G A B) (ht : u.Timed) :
    Rows G (Fin u.events.length) A B :=
  (Script.place u le_rfl).timeline ((Script.place_timed u le_rfl).mpr ht)

theorem schedule_once (u : Script G A B) (ht : u.Timed) :
    (schedule u ht).net.events.Nodup :=
  (Net.timeline_spec _ _).events.nodup_iff.mp (Script.place_once _ _)

def withReference (D : Device Q A B) (ρ : Act Q (side A R) (side A R)) :
    Act Q (side B R) (side B R) :=
  (tensorDevice D (KrausFamily.single (1 : Act Q R R))).map ρ

/-- Growth of a uniform bound for a path of occupied locations.
A fresh fault may change the joint channel on the entire affected row. -/
def Grows {I L : Type*} (s : B → O) (ℓ : ℕ) (goal : Act Q (side B R) (side B R))
    (before : I → Act Q (side B R) (side B R))
    (after : L → Act Q (side B R) (side B R)) :=
  ∀ bounds : O → ℕ, (∀ i, Deviation s bounds (before i) goal) →
    ∀ l, Deviation s (fun b => bounds b + ℓ) (after l) goal

/-- It also suffices to retain a suitable old channel for each extension. -/
theorem Grows.of_coupling {I L : Type*} {ℓ : ℕ} {s : B → O}
    {goal : Act Q (side B R) (side B R)}
    {before : I → Act Q (side B R) (side B R)}
    {after : L → Act Q (side B R) (side B R)}
    (h : ∀ l, ∃ i, ∀ bounds, Deviation s bounds (before i) goal →
      Deviation s (fun b => bounds b + ℓ) (after l) goal) :
    Grows s ℓ goal before after := by
  intro bounds hb l
  obtain ⟨i, hi⟩ := h l
  exact hi bounds (hb i)

/-- Definition 17 of Aharonov and Ben-Or as printed: with `f` damaged sites in every block of the
input and faults at `F`, where `(f + |F|) ℓ ≤ q - ℓ`, one more fault damages at most `ℓ` more sites
in every block of the output. -/
def StepwiseSpread (q ℓ : ℕ) (p : A → J) (s : B → O)
    (E : Act Q A X) (u : Script G A B) :=
  ∃ ht : u.Timed,
    let z := schedule u ht
    ∀ (R : Ports) (ρ : Act Q (side X R) (side X R)), ρ.PosSemidef → ρ.trace = 1 →
    ∀ (σ : Act Q (side A R) (side A R)), σ.PosSemidef → σ.trace = 1 →
    let base := withReference (KrausFamily.single E) ρ
    ∀ f : ℕ, Deviation p (fun _ => f) σ base →
    ∀ (F : Finset z.net.Live) (j : z.net.Live), j ∉ F → (f + F.card) * ℓ ≤ q - ℓ →
    Grows s ℓ (withReference u.ideal base)
      (fun d : z.Fault F => withReference (z.operate (z.flags F) d) σ)
      (fun e : z.Fault (insert j F) =>
        withReference (z.operate (z.flags (insert j F)) e) σ)

/-- The spread condition, with all faults counted at once: with `f` damaged sites in every block of
the input and `n` faults, where `(f + n) ℓ ≤ q`, the faults damage at most `n ℓ` more sites in every
block of the output than the circuit without faults leaves damaged.

The printed condition, `StepwiseSpread`, adds one fault at a time and implies this one
(`StepwiseSpread.spread`), but not conversely (`spread_not_stepwise`). The threshold theorems use
only this condition. -/
def Spread (q ℓ : ℕ) (p : A → J) (s : B → O)
    (E : Act Q A X) (u : Script G A B) :=
  ∃ ht : u.Timed,
    let z := schedule u ht
    ∀ (R : Ports) (ρ : Act Q (side X R) (side X R)), ρ.PosSemidef → ρ.trace = 1 →
    ∀ (σ : Act Q (side A R) (side A R)), σ.PosSemidef → σ.trace = 1 →
    let base := withReference (KrausFamily.single E) ρ
    ∀ f : ℕ, Deviation p (fun _ => f) σ base →
    ∀ F : Finset z.net.Live, (f + F.card) * ℓ ≤ q →
    ∀ bounds : O → ℕ,
      Deviation s bounds (withReference u.ideal σ) (withReference u.ideal base) →
    ∀ d : z.Fault F, Deviation s (fun b => bounds b + F.card * ℓ)
      (withReference (z.operate (z.flags F) d) σ) (withReference u.ideal base)

end ComputationCode

end

/-!
## Wire balance for a clean correction circuit

If no gate increases the wire count, or if no gate decreases it,
an overall equality forces equality at every transition. The proof
tracks the image of the identity through series, parallel and wire
composition.
-/

namespace Net

def moves (up : Bool) (m n : ℕ) := if up then m ≤ n else n ≤ m

def Balance (up : Bool) (u : Net G J A B) :=
  moves up (Fintype.card A) (Fintype.card B) ∧
    (Fintype.card A = Fintype.card B → u.ideal.map 1 = 1)

/-- Two identities beside each other form the identity. -/
theorem beside_one (Q A B : Ports) :
    beside (1 : Act Q A A) (1 : Act Q B B) = 1 := by
  rw [beside, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

theorem balance {up : Bool}
    (h : ∀ g, moves up (Fintype.card (G.input g)) (Fintype.card (G.output g)) ∧
      (Fintype.card (G.input g) = Fintype.card (G.output g) → (G.gate g).map 1 = 1))
    (u : Net G J A B) : u.Balance up := by
  induction u with
  | gate _ g => exact h g
  | thenDo u v hu hv =>
    obtain ⟨pu, eu⟩ := hu
    obtain ⟨pv, ev⟩ := hv
    unfold moves at pu pv
    refine ⟨by unfold moves; split_ifs at * <;> omega, fun he => ?_⟩
    change (v.ideal.comp u.ideal).map 1 = 1
    rw [KrausFamily.map_comp, eu (by split_ifs at * <;> omega), ev (by split_ifs at * <;> omega)]
  | @both A B C D u v hu hv =>
    obtain ⟨pu, eu⟩ := hu
    obtain ⟨pv, ev⟩ := hv
    have hs (A B : Ports) : Fintype.card (side A B) = Fintype.card A + Fintype.card B :=
      Fintype.card_sum
    unfold moves at pu pv
    rw [Balance, hs, hs]
    refine ⟨by unfold moves; split_ifs at * <;> omega, fun he => ?_⟩
    change (tensorDevice u.ideal v.ideal).map 1 = 1
    rw [← forward_product, ← beside_one Q A C, pullPair_apply,
      eu (by split_ifs at * <;> omega), ev (by split_ifs at * <;> omega), beside_one]
  | wires u i o hu =>
    rw [Balance, Fintype.card_congr i, Fintype.card_congr o]
    refine ⟨hu.1, fun he => ?_⟩
    change (u.ideal.reindex (move Q i) (move Q o)).map 1 = 1
    rw [← forward_route, realign_apply, rename, rename, Matrix.submatrix_one_equiv,
      hu.2 he, Matrix.submatrix_one_equiv]

end Net

section

open scoped ComplexOrder

namespace ComputationCode

/-!
## The clean range clause of Definition 20 forces nonunitality

A single logical letter occupies a proper subspace. Testing
correction on the maximally mixed input rules out preservation of
the identity. No noisy spread property is used here.
-/

section

/-- A consequence of the clean correction requirement alone.
The circuit may already contain the waits of Definition 5. -/
structure RangeWitness (G : Alphabet Q) where
  sites : Ports
  longer : 1 < Fintype.card sites
  encode : Act Q sites one
  gram : encodeᴴ * encode = 1
  correction : Script G sites sites
  range : ∀ ρ : Act Q sites sites, ρ.PosSemidef → ρ.trace = 1 →
    ∃ σ : Act Q one one, correction.ideal.map ρ = encode * σ * encodeᴴ

variable (c : RangeWitness G) [Nontrivial Q]

theorem RangeWitness.proper : c.encode * c.encodeᴴ ≠ 1 := by
  intro he
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_mul_comm, c.gram, Matrix.trace_one, Matrix.trace_one] at ht
  have h : Fintype.card (Wire one Q) = Fintype.card (Wire c.sites Q) := by
    exact_mod_cast ht
  rw [Fintype.card_fun, Fintype.card_fun, show Fintype.card one = 1 by decide] at h
  exact (pow_lt_pow_right₀ (Fintype.one_lt_card (α := Q)) c.longer).ne h

theorem RangeWitness.nonunital : c.correction.ideal.map 1 ≠ 1 := by
  intro he
  let n : ℝ := Fintype.card (Wire c.sites Q)
  have hp : 0 < n := by unfold n; positivity
  let z : ℂ := ↑n⁻¹
  have hz : z ≠ 0 := by unfold z; positivity
  let ρ : Act Q c.sites c.sites := z • 1
  have hρ : ρ.PosSemidef := Matrix.PosSemidef.one.smul
    (show 0 ≤ z from Complex.zero_le_real.mpr (by positivity))
  have ht : ρ.trace = 1 := by
    rw [show ρ = z • (1 : Act Q c.sites c.sites) from rfl,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
    change z * (Fintype.card (Wire c.sites Q) : ℂ) = 1
    simp only [z, n, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨σ, hs⟩ := c.range ρ hρ ht
  rw [show ρ = z • (1 : Act Q c.sites c.sites) from rfl, map_smul, he] at hs
  have hh := congrArg (fun M => (c.encode * c.encodeᴴ) * M) hs
  change c.encode * c.encodeᴴ * (z • 1) =
    c.encode * c.encodeᴴ * (c.encode * σ * c.encodeᴴ) at hh
  rw [Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc c.encode, c.gram, Matrix.mul_one, ← hs] at hh
  exact c.proper (smul_right_injective _ hz hh)

end

/-!
## Matrix units and code words in Definitions 9 and 20

A code contains one logical qudit. Recovery handles every channel
supported on the indicated sites and every matrix unit including
off-diagonal ones. The clean range test is separate.
-/

section

structure Code (Q S : Ports) where
  longer : 1 < Fintype.card S
  embed : Act Q S one
  gram : embedᴴ * embed = 1

variable (c : Code Q S)

/-- Definition 9 on the logical matrix units. -/
def Corrects (q : ℕ) (R : Script G S S) :=
  ∀ s : Finset S, s.card ≤ q → ∀ N : Device Q S S, N.IsTP →
    (∀ i, Matrix.IsSupportedOn (X := fun _ : S => Q) (N.op i) s) →
    ∀ i j : Wire one Q,
      let M := c.embed * Matrix.single i j (1 : ℂ) * c.embedᴴ
      R.ideal.map (N.map M) = M

/-- A word is a density operator supported on the encoding range. -/
def Word (X : Act Q S S) :=
  ∃ ρ : Act Q one one, ρ.PosSemidef ∧ ρ.trace = 1 ∧ X = c.embed * ρ * c.embedᴴ

def RecoveryRange (R : Script G S S) :=
  ∀ ρ : Act Q S S, ρ.PosSemidef → ρ.trace = 1 → Word c (R.ideal.map ρ)

open scoped ComplexOrder in
/-- The channel has its range in the code if all its operators do. -/
theorem range_of_ops {d : Code Q S} {w : Script G S S}
    (h : ∀ i, ∃ L : Act Q one S, w.ideal.op i = d.embed * L) : RecoveryRange d w := by
  intro ρ hρ ht
  let σ := d.embedᴴ * w.ideal.map ρ * d.embed
  have hfix (i) : d.embed * d.embedᴴ * w.ideal.op i = w.ideal.op i := by
    obtain ⟨L, hl⟩ := h i
    rw [hl, Matrix.mul_assoc, ← Matrix.mul_assoc _ d.embed, d.gram, Matrix.one_mul]
  have he : w.ideal.map ρ = d.embed * σ * d.embedᴴ := by
    have h₁ : d.embed * d.embedᴴ * w.ideal.map ρ * (d.embed * d.embedᴴ)ᴴ = w.ideal.map ρ := by
      rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      calc _ = d.embed * d.embedᴴ * w.ideal.op i * ρ *
            (d.embed * d.embedᴴ * w.ideal.op i)ᴴ := by
            rw [Matrix.conjTranspose_mul (d.embed * d.embedᴴ)]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hfix]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h₁
    rw [← h₁]
    simp only [σ, Matrix.mul_assoc]
  refine ⟨σ, (w.ideal.map_posSemidef hρ).conjTranspose_mul_mul_same _, ?_, he⟩
  have h₂ := KrausFamily.trace_map w.ideal_tp ρ
  rw [he, Matrix.trace_mul_comm, ← Matrix.mul_assoc, d.gram, Matrix.one_mul, ht] at h₂
  exact h₂

def witness (R : Script G S S) (h : RecoveryRange c R) : RangeWitness G where
  sites := S
  longer := c.longer
  encode := c.embed
  gram := c.gram
  correction := R
  range ρ hp ht := by
    obtain ⟨σ, _, _, hs⟩ := h ρ hp ht
    exact ⟨σ, hs⟩

def Code.columns (A : Ports) : Act Q (grid A S) A :=
  let E : Mat (words S Q) Q := c.embed.submatrix id (oneBasis Q).symm
  (bank (fun _ : A => E)).submatrix (collect A S Q) id

def Code.repeat (Q S : Ports) : Act Q S one :=
  Matrix.of fun i y => if i = fun _ => oneBasis Q y then 1 else 0

/-- Equality of channels on all encoded matrix units permits the
irrelevant global phase in Definition 19. -/
def Performs (u : Script G A B) (E : Act Q A X) (V : Act Q B X) :=
  ∀ M : Act Q X X, u.ideal.map (E * M * Eᴴ) = V * M * Vᴴ

def parallelRecovery (R : Script G S S) (A : Ports) [Nonempty A] :
    Script G (grid A S) (grid A S) :=
  (Panel.assemble (Script.place R le_rfl) (B := A) (fun _ _ => ())).net

end

end ComputationCode

end

/-!
## Gate families and absent operations in Sections 2 and 7

Waiting is a physical location on one wire. Each non-wait symbol
is a supplied gate. The classification permits every unitary and
more generally any square unital channel in addition to the two
changes of width specified on page 1223.
-/

namespace Alphabet

def idle (Q : Ports) : Device Q one one := KrausFamily.single (1 : Act Q one one)

def clocked (G : Alphabet Q) : Alphabet Q where
  Symbol := Option G.Symbol
  input := fun g => Option.elim g one G.input
  output := fun g => Option.elim g one G.output
  gate
    | none => idle Q
    | some g => G.gate g
  complete
    | none => Coding.identity_tp _ _
    | some g => G.complete g

def Represents (G : Alphabet Q) (g : G.Symbol) (M : Device Q A B) :=
  ∃ (i : A ≃ G.input g) (o : B ≃ G.output g),
    ((G.gate g).reindex (move Q i) (move Q o)).map = M.map

theorem Represents.own (G : Alphabet Q) (g : G.Symbol) : G.Represents g (G.gate g) := by
  refine ⟨Equiv.refl _, Equiv.refl _, ?_⟩
  rw [← forward_route]
  rfl

theorem Has.clocked {M : Device Q A B} (h : G.Has M) : G.clocked.Has M := by
  obtain ⟨g, he⟩ := h
  exact ⟨some g, he⟩

theorem clocked_idle (G : Alphabet Q) : G.clocked.Has (idle Q) :=
  ⟨none, Represents.own G.clocked none⟩

theorem clocked_bound (hg : G.Bounded b) : G.clocked.Bounded (max 1 b) := by
  intro g
  rcases g with _ | g
  · change 0 < arity one one ∧ arity one one ≤ _
    rw [show arity one one = 1 by decide]
    exact ⟨Nat.one_pos, le_max_left _ _⟩
  exact ⟨(hg g).1, (hg g).2.trans (le_max_right _ _)⟩

end Alphabet

namespace Target

/-- More letters give a larger target alphabet. -/
theorem contains_of_subset {T : SetUp Q} {S : Set (Matrix.unitaryGroup (Wire T.arity Q) ℂ)}
    (h : T.letters ⊆ S) : (alphabet { T with letters := S }).Contains (alphabet T) := by
  let G := alphabet { T with letters := S }
  rintro (u | _ | _ | _)
  · exact Alphabet.contains_self G (.apply ⟨u.val, h u.property⟩)
  · exact Alphabet.contains_self G .wait
  · exact Alphabet.contains_self G .fresh
  exact Alphabet.contains_self G .discard

/-- The clocked target hardware of a finite set of letters has finitely many instructions. -/
theorem finite_symbol {T : SetUp Q} (h : T.letters.Finite) :
    Finite (alphabet T).clocked.Symbol := by
  have : Finite T.letters := h
  let f : Option (T.letters ⊕ Fin 3) → (alphabet T).clocked.Symbol
    | none => none
    | some (.inl u) => some (.apply u)
    | some (.inr 0) => some .wait
    | some (.inr 1) => some .fresh
    | some (.inr 2) => some .discard
  refine Finite.of_surjective f ?_
  rintro (_ | u | _ | _ | _)
  · exact ⟨none, rfl⟩
  · exact ⟨some (.inl u), rfl⟩
  · exact ⟨some (.inr 0), rfl⟩
  · exact ⟨some (.inr 1), rfl⟩
  exact ⟨some (.inr 2), rfl⟩

end Target

namespace ComputationCode

open Target

variable (W : SetUp Q)

/-- The two nonsquare gate types have their actual channel semantics. -/
def Basic (G : Alphabet Q) :=
  ∀ g : G.Symbol,
    (Fintype.card (G.input g) = Fintype.card (G.output g) ∧ (G.gate g).map 1 = 1) ∨
      G.Represents g (Instruction.operation (T := W) .fresh) ∨
      G.Represents g (Instruction.operation (T := W) .discard)

theorem Basic.clocked (h : Basic W G) : Basic W G.clocked := by
  intro g
  rcases g with _ | g
  · left
    change Fintype.card one = Fintype.card one ∧ (Alphabet.idle Q).map 1 = 1
    exact ⟨rfl, by simp [Alphabet.idle, KrausFamily.map_single]⟩
  exact h g

theorem target_basic : Basic W (alphabet W) := by
  intro g
  rcases g with u | _ | _ | _
  · left
    change Fintype.card W.arity = Fintype.card W.arity ∧
      (KrausFamily.single u.val.val).map 1 = 1
    rw [KrausFamily.map_single, Matrix.mul_one]
    exact ⟨rfl, u.val.property.2⟩
  · left
    change Fintype.card one = Fintype.card one ∧ (Alphabet.idle Q).map 1 = 1
    exact ⟨rfl, by simp [Alphabet.idle, KrausFamily.map_single]⟩
  · exact Or.inr (Or.inl (Alphabet.Represents.own _ _))
  exact Or.inr (Or.inr (Alphabet.Represents.own _ _))

end ComputationCode

namespace ComputationCode

open Target

/-!
## Why a computation code supplies the laboratory operations

Definition 20 requires a same-alphabet correction on every density
matrix. In the primitive model of page 1223 this forces both adding
a blank and discarding. Waits are occupied locations as in Definition 5.
-/

section

private theorem smaller {g : G.Symbol} {M : Device Q A B}
    (h : G.Represents g M) (ht : Fintype.card A < Fintype.card B) :
    Fintype.card (G.input g) < Fintype.card (G.output g) := by
  obtain ⟨i, o, _⟩ := h
  rw [← Fintype.card_congr i, ← Fintype.card_congr o]
  exact ht

private theorem larger {g : G.Symbol} {M : Device Q A B}
    (h : G.Represents g M) (ht : Fintype.card B < Fintype.card A) :
    Fintype.card (G.output g) < Fintype.card (G.input g) := by
  obtain ⟨i, o, _⟩ := h
  rw [← Fintype.card_congr i, ← Fintype.card_congr o]
  exact ht

variable {W : SetUp Q}

theorem RangeWitness.blank [Nontrivial Q] (c : RangeWitness G) (h : Basic W G) :
    G.Has (Instruction.operation (T := W) .fresh) := by
  by_contra hn
  apply c.nonunital
  refine (Net.balance (up := false) ?_ c.correction).2 rfl
  intro g
  rcases h g with ⟨he, hu⟩ | hf | hd
  · exact ⟨he.ge, fun _ => hu⟩
  · exact (hn ⟨g, hf⟩).elim
  have hlt := larger hd (show Fintype.card start < Fintype.card one by decide)
  exact ⟨hlt.le, fun he => (hlt.ne he.symm).elim⟩

theorem RangeWitness.discard [Nontrivial Q] (c : RangeWitness G) (h : Basic W G) :
    G.Has (Instruction.operation (T := W) .discard) := by
  by_contra hn
  apply c.nonunital
  refine (Net.balance (up := true) ?_ c.correction).2 rfl
  intro g
  rcases h g with ⟨he, hu⟩ | hf | hd
  · exact ⟨he.le, fun _ => hu⟩
  · have hlt := smaller hf (show Fintype.card start < Fintype.card one by decide)
    exact ⟨hlt.le, fun he => (hlt.ne he).elim⟩
  exact (hn ⟨g, hd⟩).elim

/-- The universal letters are actual gates of the given family.
This premise says nothing about adding, resetting or removing space. -/
def Letters (G : Alphabet Q) (W : SetUp Q) :=
  ∀ u : W.letters, G.Has (Instruction.operation (T := W) (.apply u))

theorem RangeWitness.available (c : RangeWitness G.clocked)
    (h : Basic W G) (hw : W.Valid) (hu : Letters G W) : G.clocked.UniversalFamily := by
  let : Nontrivial Q := hw.alphabet_size
  refine ⟨W, hw, ?_⟩
  intro g
  rcases g with u | _ | _ | _
  · exact (hu u).clocked
  · exact G.clocked_idle
  · exact c.blank (Basic.clocked W h)
  exact c.discard (Basic.clocked W h)

end

/-!
## The computation-code data of Section 7.1

The procedures are circuits over the same alphabet with the explicit
wait convention. Unit spread concerns individual procedures. For
larger spread, the test is on the procedure preceded by parallel
correction. The proof of existence below uses only a projection of
these data and does not infer the induction of Lemma 9.
-/

section

def rectangle (R : Script G S S) (u : Script G (grid A S) (grid A S)) (h : Nontrivial A) :
    Script G (grid A S) (grid A S) :=
  let : Nonempty A := @Nontrivial.to_nonempty A h
  (parallelRecovery R A).thenDo u

def oneBlock (S : Ports) : S → Unit := fun _ => ()

def blocksOf (A S : Ports) : grid A S → A := Prod.fst

/-- Definitions 9, 13 and 20 together with the larger-spread
paragraph on page 1263. The parameter q counts correctable sites.
The spread is bounded for all faults together (`Spread`). The printed clauses, which add the faults
one at a time, are `Definition20.Stepwise` and imply the ones here.
The separate numerical restriction for Lemma 9 is not needed for
the existence proof via universal compilation. -/
structure Definition20 (G : Alphabet Q) (W : SetUp Q) (S : Ports) (q ℓ : ℕ) where
  code : Code Q S
  positive : 0 < ℓ
  universal : W.Valid
  uses : Letters G W
  recovery : Script G.clocked S S
  repairTime : recovery.Timed
  corrects : Corrects code q recovery
  range : RecoveryRange code recovery
  prepare : Script G.clocked start S
  zero : Performs prepare (1 : Act Q start start)
    (code.embed * loadWord (A := one) (Q := Q) (fun _ => W.blank))
  prepareSpread : Spread q ℓ (oneBlock start) (oneBlock S) (1 : Act Q start start) prepare
  decode : Script G.clocked S S
  copies : Performs decode code.embed (Code.repeat Q S)
  readSpread : Spread q ℓ (oneBlock S) (oneBlock S) code.embed decode
  procedure : W.letters → Script G.clocked (grid W.arity S) (grid W.arity S)
  timed : ∀ g, (procedure g).Timed
  realizes : ∀ g, Performs (procedure g) (code.columns W.arity)
    (code.columns W.arity * g.val.val)
  repairSpread : ℓ = 1 → Spread q 1 (oneBlock S) (oneBlock S) code.embed recovery
  gateSpread : ℓ = 1 → ∀ g, Spread q 1 (blocksOf W.arity S) (blocksOf W.arity S)
    (code.columns W.arity) (procedure g)
  rectangleSpread : 1 < ℓ → ∀ g, Spread q ℓ (blocksOf W.arity S) (blocksOf W.arity S)
    (code.columns W.arity) (rectangle recovery (procedure g) universal.fan_in)

variable {W : SetUp Q} {u ℓ : ℕ}

/-- The spread clauses of Definition 20 as printed, with the faults added one at a time. -/
structure Definition20.Stepwise (c : Definition20 G W S u ℓ) : Prop where
  prepare : StepwiseSpread u ℓ (oneBlock start) (oneBlock S) (1 : Act Q start start) c.prepare
  read : StepwiseSpread u ℓ (oneBlock S) (oneBlock S) c.code.embed c.decode
  repair : ℓ = 1 → StepwiseSpread u 1 (oneBlock S) (oneBlock S) c.code.embed c.recovery
  gate : ℓ = 1 → ∀ g, StepwiseSpread u 1 (blocksOf W.arity S) (blocksOf W.arity S)
    (c.code.columns W.arity) (c.procedure g)
  rectangle : 1 < ℓ → ∀ g, StepwiseSpread u ℓ (blocksOf W.arity S) (blocksOf W.arity S)
    (c.code.columns W.arity)
    (ComputationCode.rectangle c.recovery (c.procedure g) c.universal.fan_in)

def Definition20.clean (c : Definition20 G W S u ℓ) : RangeWitness G.clocked :=
  witness c.code c.recovery c.range

theorem Definition20.hardware (c : Definition20 G W S u ℓ) (h : Basic W G) :
    G.clocked.UniversalFamily :=
  c.clean.available h c.universal c.uses

end

/-!
## Positive and negative tests for the range hypothesis

Appending a fixed second symbol realizes the clean range condition.
This witness is deliberately too weak to correct the first symbol.
Unitary letters and waits alone cannot realize even this condition.
-/

section

variable (W : SetUp Q)

theorem target_letters : Letters (alphabet W) W := by
  intro g
  exact ⟨Instruction.apply g, Alphabet.Represents.own (alphabet W) (Instruction.apply g)⟩

private def removeEmpty : one ≃ side one start where
  toFun x := Sum.inl x
  invFun := Sum.elim id Empty.elim
  left_inv x := rfl
  right_inv x := by cases x with
    | inl _ => rfl
    | inr a => exact Empty.elim a

private def rest : Script (alphabet W).clocked one one :=
  Net.gate (G := (alphabet W).clocked) () none

private def add : Script (alphabet W).clocked one (side one one) :=
  ((rest W).both (Net.gate (G := (alphabet W).clocked) () (some Instruction.fresh))).wires
    removeEmpty (Equiv.refl _)

private def remove : Script (alphabet W).clocked (side one one) one :=
  ((rest W).both (Net.gate (G := (alphabet W).clocked) () (some Instruction.discard))).wires
    (Equiv.refl _) removeEmpty

local instance rcUniquePair : Unique (Unit × Unit) where
  default := ((),())
  uniq _ := Subsingleton.elim _ _

def trailing : RangeWitness (alphabet W).clocked where
  sites := side one one
  longer := by decide
  encode := (add W).ideal.op ((),())
  gram := by
    have hh := KrausFamily.isTP_iff_effect_eq_one.mp (add W).ideal_tp
    change (∑ j : Unit × Unit, ((add W).ideal.op j)ᴴ * (add W).ideal.op j) = 1 at hh
    rw [Fintype.sum_unique] at hh
    exact hh
  correction := (remove W).thenDo (add W)
  range ρ _ _ := by
    refine ⟨(remove W).ideal.map ρ, ?_⟩
    rw [Script.ideal_then, LinearMap.comp_apply, KrausFamily.map_apply]
    change (∑ j : Unit × Unit, (add W).ideal.op j * (remove W).ideal.map ρ *
      ((add W).ideal.op j)ᴴ) = _
    rw [Fintype.sum_unique]
    rfl

theorem trailing_timed : (trailing W).correction.Timed :=
  ⟨⟨True.intro, True.intro, rfl⟩, ⟨True.intro, True.intro, rfl⟩⟩

theorem no_reset [Nontrivial Q] : IsEmpty (RangeWitness (source W)) := by
  constructor
  intro c
  apply c.nonunital
  refine (Net.balance (up := true) ?_ c.correction).2 rfl
  intro g
  refine ⟨(congrArg (fun A : Ports => Fintype.card A) (source_fixed W g)).ge, fun _ => ?_⟩
  rcases g with _ | u
  · change (Alphabet.idle Q).map 1 = 1
    simp [Alphabet.idle, KrausFamily.map_single]
  change (KrausFamily.single u.val.val).map 1 = 1
  rw [KrausFamily.map_single, Matrix.mul_one]
  exact u.val.property.2

end

end ComputationCode

/-!
## Source locations in the same alphabet

Every nonempty square instruction of bounded arity can appear.
The source uses only actual gates or single-wire waits. Its peak
wire count equals its number of input symbols.
-/

namespace Alphabet

def letters (G : Alphabet Q) (b : ℕ) : Alphabet Q where
  Symbol := {g : G.Symbol // 0 < Fintype.card (G.input g) ∧
    Fintype.card (G.input g) ≤ b ∧ Fintype.card (G.input g) = Fintype.card (G.output g)}
  input g := G.input g.val
  output g := G.output g.val
  gate g := G.gate g.val
  complete g := G.complete g.val

theorem letters_bounded (G : Alphabet Q) (b : ℕ) :
    (G.letters b).clocked.Bounded (max 1 b) := by
  apply clocked_bound
  rintro ⟨g, h, hb, he⟩
  change 0 < arity (G.input g) (G.output g) ∧ arity (G.input g) (G.output g) ≤ b
  rw [arity, ← he, max_self]
  exact ⟨h, hb⟩

theorem letters_size (g : (G.letters b).clocked.Symbol) :
    Fintype.card ((G.letters b).clocked.input g) =
      Fintype.card ((G.letters b).clocked.output g) := by
  rcases g with _ | g
  · rfl
  exact g.property.2.2

theorem letters_width (u : Net (G.letters b).clocked J A B) :
    u.space = Fintype.card A ∧ Fintype.card B = Fintype.card A := by
  induction u with
  | gate _ g =>
    rw [Net.space, ← letters_size g, max_self]
    exact ⟨rfl, rfl⟩
  | thenDo u v hu hv =>
    rw [Net.space, hu.1, hv.1, hv.2, hu.2, max_self]
    exact ⟨rfl, rfl⟩
  | @both A B C D u v hu hv =>
    have he (A B : Ports) : Fintype.card (side A B) = Fintype.card A + Fintype.card B :=
      Fintype.card_sum
    rw [Net.space, hu.1, hv.1, he, he, hu.2, hv.2]
    exact ⟨rfl, rfl⟩
  | wires u i o hu =>
    rw [Net.space, Fintype.card_congr i, Fintype.card_congr o]
    exact hu

theorem letters_ports (u : Net (G.letters b).clocked J A B) :
    Nonempty A ∧ Nonempty B := by
  have hp : 0 < u.space := by
    induction u with
    | gate _ g => exact (letters_bounded G b g).1
    | thenDo u v hu _ => exact hu.trans_le (le_max_left _ v.space)
    | both u v hu _ => exact Nat.add_pos_left hu v.space
    | wires u i o hu => exact hu
  obtain ⟨he, hf⟩ := letters_width u
  rw [he] at hp
  exact ⟨Fintype.card_pos_iff.mp hp, Fintype.card_pos_iff.mp (hf.symm ▸ hp)⟩

end Alphabet

end

end FTQCLean.AharonovBenOr.Network

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {c : Code Q S} {u : Script G S S}

/-!
## The clean correction is exact on all encoded matrix units
-/

theorem Code.channel (c : Code Q S) : (KrausFamily.single c.embed).IsTP := by
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, c.gram]

theorem Corrects.exact (h : Corrects c q u) (s : Finset S) (hs : s.card ≤ q)
    (N : Device Q S S) (ht : N.IsTP)
    (hl : ∀ i, Matrix.IsSupportedOn (X := fun _ : S => Q) (N.op i) s) :
    (u.ideal.comp (N.comp (KrausFamily.single c.embed))).map =
      (KrausFamily.single c.embed).map := by
  apply Calibrate.table_injective
  ext ⟨a, i⟩ ⟨b, j⟩
  change (u.ideal.comp (N.comp (KrausFamily.single c.embed))).map
    (Matrix.single i j 1) a b =
      (KrausFamily.single c.embed).map (Matrix.single i j 1) a b
  rw [KrausFamily.map_comp, KrausFamily.map_comp, KrausFamily.map_single, h s hs N ht hl i j]

theorem Corrects.clean (h : Corrects c q u) :
    (u.ideal.comp (KrausFamily.single c.embed)).map =
      (KrausFamily.single c.embed).map := by
  have hp : Matrix.IsSupportedOn (X := fun _ : S => Q) (1 : Act Q S S) ∅ := by
    have e := product_support (s := (∅ : Finset S)) (R := fun _ => (1 : Mat Q Q))
      (fun _ _ => rfl)
    rwa [bank_one] at e
  have he := h.exact ∅ (by simp) (KrausFamily.single 1) (Coding.identity_tp Q S)
    (fun _ => hp)
  refine Eq.trans ?_ he
  apply LinearMap.ext
  intro M
  simp only [KrausFamily.map_comp, KrausFamily.map_single, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one]

theorem Performs.channel {E : Act Q A X} {V : Act Q B X} {v : Script G A B}
    (h : Performs v E V) :
    (v.ideal.comp (KrausFamily.single E)).map = (KrausFamily.single V).map := by
  apply LinearMap.ext
  intro M
  rw [KrausFamily.map_comp, KrausFamily.map_single, KrausFamily.map_single, h]

/-!
## An unrestricted physical input is reset on every clean Kraus branch
-/

theorem clean_branch {v : Script G A B} {M : Act Q B A} (h : Branch v 0 M) :
    ∃ i, M = v.ideal.op i := by
  induction v with
  | gate =>
    rcases h with ⟨_, i, rfl⟩ | he
    · exact ⟨i, rfl⟩
    omega
  | thenDo u v hu hv =>
    obtain ⟨a, b, X, Y, e, hx, hy, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
    obtain ⟨i, rfl⟩ := hu hx
    obtain ⟨j, rfl⟩ := hv hy
    exact ⟨(j, i), rfl⟩
  | both u v hu hv =>
    obtain ⟨a, b, X, Y, e, hx, hy, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
    obtain ⟨i, rfl⟩ := hu hx
    obtain ⟨j, rfl⟩ := hv hy
    exact ⟨(i, j), rfl⟩
  | wires u i o hu =>
    obtain ⟨N, hN, rfl⟩ := h
    obtain ⟨a, rfl⟩ := hu hN
    exact ⟨a, rfl⟩

theorem RecoveryRange.mixed [Nonempty Q] (h : RecoveryRange c u) :
    ∃ σ : Act Q one one, u.ideal.map 1 = c.embed * σ * c.embedᴴ := by
  let n : ℝ := Fintype.card (Wire S Q)
  have hn : 0 < n := by unfold n; positivity
  let z : ℂ := ↑n⁻¹
  have hz : z ≠ 0 := by unfold z; positivity
  let ρ : Act Q S S := z • 1
  have hρ : ρ.PosSemidef :=
    Matrix.PosSemidef.one.smul (show 0 ≤ z from Complex.zero_le_real.mpr (by positivity))
  have ht : ρ.trace = 1 := by
    rw [show ρ = z • (1 : Act Q S S) from rfl, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul]
    simp only [z, n, Complex.ofReal_inv, Complex.ofReal_natCast]
    exact inv_mul_cancel₀ (by positivity)
  obtain ⟨σ, _, _, he⟩ := h ρ hρ ht
  rw [show ρ = z • (1 : Act Q S S) from rfl, map_smul] at he
  refine ⟨z⁻¹ • σ, ?_⟩
  rw [Matrix.mul_smul, Matrix.smul_mul, ← he, inv_smul_smul₀ hz]

theorem RecoveryRange.branch [Nonempty Q] (h : RecoveryRange c u)
    {M : Act Q S S} (hm : Branch u 0 M) : ∃ L : Act Q one S, M = c.embed * L := by
  obtain ⟨σ, he⟩ := h.mixed
  obtain ⟨i, rfl⟩ := clean_branch hm
  exact codedRange_of_mixed (X := words S Q) (Q := words one Q) (K := u.ideal)
    (E := c.embed) (ρ := σ) he i

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
