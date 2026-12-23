/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Tagging
import FTQCLean.FT.AharonovBenOr.Network.Channel.Preparation
import FTQCLean.FT.AharonovBenOr.Network.Induction.Columns

/-!
# Typed register interfaces for flat physical programs

Each layout presents a register as the full computational basis on
a finite set of physical wires. The program carries an ordinary net
over the original alphabet and a proof of synchronization.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

structure Layout (Q : Ports) (X : Type) where
  ports : Ports
  unpack : Wire ports Q ≃ X

namespace Layout

def word (Q : Ports) (I : Type) [Fintype I] [DecidableEq I] : Layout Q (I → Q) :=
  ⟨Ports.of I, Equiv.refl _⟩

def atom (Q : Ports) : Layout Q Q := ⟨one, oneBasis Q⟩

def nil (Q : Ports) : Layout Q Unit where
  ports := start
  unpack := ⟨fun _ => (), fun _ x => Empty.elim x,
    fun _ => funext fun i => Empty.elim i, fun _ => rfl⟩

def pair (L : Layout Q X) (R : Layout Q Y) : Layout Q (X × Y) :=
  ⟨side L.ports R.ports, (split _ _ _).trans (L.unpack.prodCongr R.unpack)⟩

def many (I : Type) [Fintype I] [DecidableEq I] (L : Layout Q X) : Layout Q (I → X) :=
  ⟨grid L.ports (Ports.of I),
    (columns _ _ _).trans (Equiv.piCongrRight fun _ : I => L.unpack)⟩

end Layout

structure Program (G : Alphabet Q) {X Y : Type} (L : Layout Q X) (R : Layout Q Y) where
  net : Script G L.ports R.ports
  timed : net.Timed

namespace Program

variable {L : Layout Q X} {M : Layout Q Y} {N : Layout Q Z}
    {U : Layout Q T} {V : Layout Q W}

def act (P : Program G L M) (a : ℕ) (T : Matrix Y X ℂ) : Prop :=
  ∃ t, Branch P.net a t ∧ T = t.submatrix M.unpack.symm L.unpack.symm

def time (P : Program G L M) : ℕ := P.net.ticks

def size (P : Program G L M) : ℕ := P.net.events.length

def space (P : Program G L M) : ℕ := P.net.space

def Exact (P : Program G L M) (V : Matrix Y X ℂ) : Prop :=
  ∀ T, P.act 0 T → T = V

def Line (P : Program G L M) (V : Matrix Y X ℂ) : Prop :=
  ∀ T, P.act 0 T → ∃ z : ℂ, T = z • V

theorem Exact.line {P : Program G L M} {V : Matrix Y X ℂ} (h : P.Exact V) :
    P.Line V := fun T ht => ⟨1, (h T ht).trans (one_smul _ _).symm⟩

def seq (P : Program G L M) (R : Program G M N) : Program G L N :=
  ⟨P.net.thenDo R.net, P.timed, R.timed⟩

theorem seq_time (P : Program G L M) (R : Program G M N) :
    (P.seq R).time = P.time + R.time := rfl

def par (P : Program G L M) (R : Program G U V) (h : P.time = R.time) :
    Program G (L.pair U) (M.pair V) :=
  ⟨P.net.both R.net, P.timed, R.timed, h⟩

theorem par_time (P : Program G L M) (R : Program G U V) (h : P.time = R.time) :
    (P.par R h).time = P.time :=
  show max P.time R.time = P.time by rw [h, max_self]

theorem seq_act [Fintype Y] {P : Program G L M} {R : Program G M N}
    {k : ℕ} {F : Matrix Z X ℂ} (h : (P.seq R).act k F) :
    ∃ a b A B, a + b = k ∧ P.act a A ∧ R.act b B ∧ F = B * A := by
  obtain ⟨t, ht, rfl⟩ := h
  change Branch (P.net.thenDo R.net) _ _ at ht
  rw [Branch] at ht
  obtain ⟨_, _, _, _, rfl, ha, hb, rfl⟩ := ht
  refine ⟨_, _, _, _, rfl, ⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, ?_⟩
  rw [Matrix.submatrix_mul_equiv]

theorem par_act {P : Program G L M} {R : Program G U V}
    {e : P.time = R.time} {k : ℕ} {F : Matrix (Y × W) (X × T) ℂ}
    (h : (P.par R e).act k F) :
    ∃ a b A B, a + b = k ∧ P.act a A ∧ R.act b B ∧ F = A ⊗ₖ B := by
  obtain ⟨t, ht, rfl⟩ := h
  change ∃ a b A B, a + b = k ∧ Branch P.net a A ∧ Branch R.net b B ∧
    t = beside A B at ht
  obtain ⟨_, _, _, _, rfl, ha, hb, rfl⟩ := ht
  refine ⟨_, _, _, _, rfl, ⟨_, ha, rfl⟩, ⟨_, hb, rfl⟩, ?_⟩
  rfl

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
