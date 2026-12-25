/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.Compiler
import QICLean.Channel.KrausMap.KrausFamilyEncoding

/-!
# Registers of digits and reset of leakage

One symbol as a fixed number of digits, encoded registers, and a circuit that resets leakage at
every gate boundary.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network

noncomputable section

variable {Q A B C D E F S : Ports} {G H K : Alphabet Q} {J O : Type}
    {s t w d m k r b : ℕ} {μ η ε δ q : ℝ}

section

variable {T X : Ports}

/-!
## A leakage reset for changing local dimension

The valid subspace is carried coherently. Outside it the decoder
returns a fixed symbol and keeps the discarded basis label in its
Kraus index. It is trace preserving on the entire receiving space.
-/

structure Adapter (Q T : Ports) where
  embed : Q ↪ T
  fallback : Q

namespace Adapter

variable (a : Adapter Q T)

def report (x : T) : Q :=
  if h : x ∈ Set.range a.embed then h.choose else a.fallback

abbrev Mark := Unit ⊕ {x // x ∉ Set.range a.embed}

def mark (x : T) : a.Mark :=
  if h : x ∈ Set.range a.embed then .inl () else .inr ⟨x, h⟩

theorem report_embed (x : Q) : a.report (a.embed x) = x := by
  have hx : a.embed x ∈ Set.range a.embed := ⟨x, rfl⟩
  rw [report, dite_eq_left hx]
  exact a.embed.injective hx.choose_spec

theorem mark_embed (x : Q) : a.mark (a.embed x) = .inl () :=
  dite_eq_left (show a.embed x ∈ Set.range a.embed from ⟨x, rfl⟩)

theorem unique {x y : T} (h : a.mark x = a.mark y) (g : a.report x = a.report y) :
    x = y := by
  by_cases hx : x ∈ Set.range a.embed <;> by_cases hy : y ∈ Set.range a.embed
  · obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    rw [report_embed, report_embed] at g
    rw [g]
  · simp [mark, hx, hy] at h
  · simp [mark, hx, hy] at h
  simpa [mark, hx, hy, Subtype.ext_iff] using h

def decoder : KrausFamily T Q := KrausFamily.decode a.embed a.fallback

theorem decoder_tp : a.decoder.IsTP := KrausFamily.isTP_decode _ _

theorem decoder_entry (j : a.Mark) (y : Q) (x : T) :
    a.decoder.op j y x = if j = a.mark x ∧ y = a.report x then 1 else 0 := by
  by_cases hx : x ∈ Set.range a.embed
  · obtain ⟨u, rfl⟩ := hx
    rw [mark_embed, report_embed]
    cases j with
    | inl t => simp [decoder, Matrix.basisInclusion, Matrix.one_apply, eq_comm]
    | inr b =>
      have hb : a.embed u ≠ b.val := fun h => b.property ⟨u, h⟩
      simp [decoder, Ne.symm hb]
  cases j with
  | inl t =>
    have hb : x ≠ a.embed y := fun h => hx ⟨y, h.symm⟩
    simp [decoder, Matrix.basisInclusion, hb, mark, hx]
  | inr b =>
    simp [decoder, Matrix.single_apply, mark, report, hx, Subtype.ext_iff, and_comm, eq_comm]

def cut : Boundary Q T where
  read D := ∃ j, D = a.decoder.op j
  write E := E = Matrix.basisInclusion a.embed
  pair := by
    rintro _ _ ⟨j, rfl⟩ rfl
    rcases j with t | b
    · exact ⟨1, (KrausFamily.decode_op_inl_mul _ _ t).trans (one_smul _ _).symm⟩
    exact ⟨0, (KrausFamily.decode_op_inr_mul _ _ b).trans (zero_smul _ _).symm⟩

end Adapter

namespace Adapter

variable (a : Adapter Q T)

/-!
## Encoding and resetting complete registers

The input map is a basis inclusion. The output map is a tensor product,
so a leaked symbol never triggers a reset at an unaffected symbol.
-/

def input (x : Wire A Q) : Wire A T := a.embed ∘ x

def output (y : Wire A T) : Wire A Q := a.report ∘ y

def tag (y : Wire A T) : A → a.Mark := a.mark ∘ y

theorem output_input (x : Wire A Q) : a.output (a.input x) = x :=
  funext fun _ => a.report_embed _

theorem tag_input (x : Wire A Q) : a.tag (a.input x) = fun _ => .inl () :=
  funext fun _ => a.mark_embed _

theorem input_injective : Function.Injective (a.input (A := A)) :=
  Function.LeftInverse.injective a.output_input

def inclusion (A : Ports) : Wire A Q ↪ Wire A T := ⟨a.input, a.input_injective⟩

def pack (A : Ports) : KrausFamily (Wire A Q) (Wire A T) :=
  KrausFamily.embed (a.inclusion A)

def unpack (A : Ports) : KrausFamily (Wire A T) (Wire A Q) :=
  ManyBody.prodFamily (fun _ : A => a.decoder)

theorem pack_tp (A : Ports) : (a.pack A).IsTP := KrausFamily.isTP_embed _

theorem unpack_tp (A : Ports) : (a.unpack A).IsTP := KrausFamily.IsTP.prodFamily fun _ =>
    a.decoder_tp

theorem inclusion_bank (A : Ports) :
    Matrix.basisInclusion (a.inclusion A) = bank (fun _ : A => Matrix.basisInclusion a.embed) := by
  ext x y
  simp only [bank, Matrix.piKronecker_apply, Matrix.basisInclusion, Matrix.submatrix_apply,
    Matrix.one_apply, id_eq, Fintype.prod_boole, ← funext_iff]
  rfl

theorem pack_density (x : Wire A Q) :
    (a.pack A).map (Entrance.density x) = Entrance.density (a.input x) := by
  let : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩
  rw [pack, KrausFamily.map_embed_apply, Entrance.density_formula, Entrance.density_formula]
  have he : Matrix.basisInclusion (a.inclusion A) * loadWord x =
      (loadWord (a.input x)).submatrix id (fun _ (e : start) => isEmptyElim e) := by
    ext y z
    simp [Matrix.mul_apply, loadWord, Matrix.basisInclusion, Matrix.one_apply, inclusion]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.conjTranspose_mul, he]
  ext y z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
    id_eq, Fintype.sum_unique]
  rfl

theorem unpack_entry (j : A → a.Mark) (x : Wire A Q) (y : Wire A T) :
    (a.unpack A).op j x y = if j = a.tag y ∧ x = a.output y then 1 else 0 := by
  change (∏ i, a.decoder.op (j i) (x i) (y i)) = _
  simp only [decoder_entry, Fintype.prod_boole, forall_and, ← funext_iff]
  rfl

theorem unpack_born [DecidableEq O] (f : Wire A Q → O) (M : Act T A A) :
    SupportedChannel.born f ((a.unpack A).map M) =
      SupportedChannel.born (f ∘ a.output) M := by
  let R (y : Wire A T) (x : Wire A Q) := x = a.output y
  have h (j : A → a.Mark) (y : Wire A T) (x : Wire A Q)
      (hj : (a.unpack A).op j x y ≠ 0) : R y x := by
    rw [a.unpack_entry j x y] at hj
    by_contra he
    exact hj (ite_eq_right fun e => he e.2)
  let D : SupportedChannel R := ⟨a.unpack A, a.unpack_tp A, h⟩
  exact SupportedChannel.born_map D (f ∘ a.output) f (fun _ _ e => congrArg f e) M

/-!
## Compatibility of per-symbol resets with discarding outputs

The environment keeps exactly the pattern and values of the leaked
symbols. Forgetting a physical output requires equality of both its
retained letter and its environment record on the two matrix indices.
-/

theorem unpack_pull (M : Act Q A A) (x y : Wire A T) :
    (a.unpack A).adjoint.map M x y =
      if a.tag x = a.tag y then M (a.output x) (a.output y) else 0 := by
  rw [KrausFamily.map_apply, Matrix.sum_apply]
  change (∑ j : A → a.Mark,
    (((a.unpack A).op j)ᴴ * M * (((a.unpack A).op j)ᴴ)ᴴ) x y) = _
  rw [Finset.sum_eq_single_of_mem (a.tag x) (mem_univ _)]
  · by_cases h : a.tag x = a.tag y <;>
      simp [Matrix.mul_apply, unpack_entry, h, Matrix.conjTranspose_apply]
  intro j _ hj
  simp [Matrix.mul_apply, unpack_entry, hj, Matrix.conjTranspose_apply]

theorem pack_pull (M : Act T A A) (x y : Wire A Q) :
    (a.pack A).adjoint.map M x y = M (a.input x) (a.input y) := by
  change (KrausFamily.single (Matrix.basisInclusion (a.inclusion A))ᴴ).map M x y = _
  rw [KrausFamily.map_single, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_basisInclusion_apply, Matrix.conjTranspose_basisInclusion_mul_apply]
  rfl

theorem pack_unpack_pull (M : Act Q A A) :
    (a.pack A).adjoint.map ((a.unpack A).adjoint.map M) = M := by
  ext x y
  rw [pack_pull, unpack_pull, tag_input, tag_input, ite_eq_left rfl, output_input, output_input]

theorem unpack_expose (i : B → A) (M : Act Q B B) :
    (a.unpack A).adjoint.map (expose i M) = expose i ((a.unpack B).adjoint.map M) := by
  ext x y
  rw [unpack_pull, expose_apply, expose_apply, unpack_pull]
  by_cases ht : a.tag x = a.tag y
  · have ht' : a.tag (x ∘ i) = a.tag (y ∘ i) := congrArg (fun t => t ∘ i) ht
    have he : HiddenEq i (a.output x) (a.output y) ↔ HiddenEq i x y :=
      ⟨fun h b g => a.unique (congrFun ht b) (h b g),
        fun h b g => congrArg a.report (h b g)⟩
    rw [ite_eq_left ht, ite_eq_left ht', he]
    rfl
  rw [ite_eq_right ht]
  split
  · rename_i h
    have h' : HiddenEq (Q := Ports.of a.Mark) i (a.tag x) (a.tag y) :=
      fun b g => congrArg a.mark (h b g)
    exact (ite_eq_right (fun e => ht (h'.eq e))).symm
  rfl

end Adapter

/-!
## Comparison at a boundary between different dimensions

Only the endpoints use these extra comparison maps. They turn the
actual leaked state into a probability law for the specified readout.
-/

theorem mixed_pull_comp {U V W : Type} [Fintype V] [Fintype W]
    (L : KrausFamily U V) (R : KrausFamily V W) (M : Matrix W W ℂ) :
    (R.comp L).adjoint.map M = L.adjoint.map (R.adjoint.map M) := by
  change ∑ p : R.Index × L.Index,
    (R.op p.1 * L.op p.2)ᴴ * M * ((R.op p.1 * L.op p.2)ᴴ)ᴴ =
      ∑ i, (L.op i)ᴴ * (∑ j, (R.op j)ᴴ * M * ((R.op j)ᴴ)ᴴ) * ((L.op i)ᴴ)ᴴ
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]

namespace Adapter

variable (a : Adapter Q T)

def compress (N : Device T A B) : Device Q A B :=
  (a.unpack B).comp (N.comp (a.pack A))

theorem compress_tp {N : Device T A B} (h : N.IsTP) : (a.compress N).IsTP :=
  (a.unpack_tp B).comp (h.comp (a.pack_tp A))

theorem compress_pull (N : Device T A B) (M : Act Q B B) :
    (a.compress N).adjoint.map M =
      (a.pack A).adjoint.map (N.adjoint.map ((a.unpack B).adjoint.map M)) := by
  rw [compress, mixed_pull_comp, mixed_pull_comp]

theorem compress_born [DecidableEq O] (N : Device T A B) (x : Wire A Q)
    (f : Wire B Q → O) :
    SupportedChannel.born f ((a.compress N).map (Entrance.density x)) =
      SupportedChannel.born (f ∘ a.output) (N.map (Entrance.density (a.input x))) := by
  rw [compress, KrausFamily.map_comp, KrausFamily.map_comp, unpack_born, pack_density]

theorem pack_pair (M : Act T A A) (N : Act T B B) :
    (a.pack (side A B)).adjoint.map (beside M N) =
      beside ((a.pack A).adjoint.map M) ((a.pack B).adjoint.map N) := by
  ext x y
  simp only [beside, pack_pull, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
  rfl

theorem pack_move (i : A ≃ B) (M : Act T B B) :
    (a.pack A).adjoint.map (rename i i M) = rename i i ((a.pack B).adjoint.map M) := by
  ext x y
  simp only [rename, pack_pull, Matrix.submatrix_apply]
  rfl

end Adapter

end

section

variable {L : Alphabet (words S Q)}

/-!
## Replacing each symbol by a fixed number of digits

A word-valued gate is one mixed gate on a larger set of ports. This
operation is exact, even when the two arities are different.
-/

def Alphabet.unroll (L : Alphabet (words S Q)) : Alphabet Q where
  Symbol := L.Symbol
  input g := grid (L.input g) S
  output g := grid (L.output g) S
  gate g := (L.gate g).reindex (collect _ S Q) (collect _ S Q)
  complete g := (L.complete g).reindex _ _

theorem grid_card (A S : Ports) : Fintype.card (grid A S) = Fintype.card A * Fintype.card S :=
  Fintype.card_prod A S

theorem grid_arity (A B S : Ports) :
    arity (grid A S) (grid B S) = arity A B * Fintype.card S := by
  rw [arity, arity, grid_card, grid_card, max_mul_of_nonneg _ _ (Nat.zero_le _)]

theorem Alphabet.Bounded.unroll [Nonempty S] (h : L.Bounded b) :
    L.unroll.Bounded (b * Fintype.card S) := by
  intro g
  change 0 < arity (grid (L.input g) S) (grid (L.output g) S) ∧
    arity (grid (L.input g) S) (grid (L.output g) S) ≤ _
  rw [grid_arity]
  exact ⟨Nat.mul_pos (h g).1 Fintype.card_pos, Nat.mul_le_mul_right _ (h g).2⟩

namespace Net

def unroll : {A B : Ports} → Net L J A B → Net L.unroll J (grid A S) (grid B S)
  | _, _, .gate j g => .gate (G := L.unroll) j g
  | _, _, .thenDo u v => .thenDo u.unroll v.unroll
  | _, _, .both u v => .wires (.both u.unroll v.unroll) (splitGrid _ _ S) (splitGrid _ _ S)
  | _, _, .wires u i o => .wires u.unroll (gridMove S i) (gridMove S o)

theorem unroll_events (u : Net L J A B) : u.unroll.events = u.events := by
  induction u <;> simp only [unroll, events, *]

theorem unroll_ticks (u : Net L J A B) : u.unroll.ticks = u.ticks := by
  induction u <;> simp only [unroll, ticks, *]

theorem unroll_space (u : Net L J A B) : u.unroll.space = u.space * Fintype.card S := by
  induction u with
  | gate _ g => exact grid_arity _ _ _
  | thenDo u v hu hv =>
    rw [unroll, space, space, hu, hv, max_mul_of_nonneg _ _ (Nat.zero_le _)]
  | both u v hu hv => rw [unroll, space, space, space, hu, hv, add_mul]
  | wires _ _ _ hu => exact hu

theorem unroll_timed (u : Net L J A B) : u.unroll.Timed ↔ u.Timed := by
  induction u <;> simp only [unroll, Timed, unroll_ticks, *]

end Net

/-!
## Regrouping a faulty implementation

The same replacement on the entire digit register is allowed to couple
all digits. Neither an extra small-rate hypothesis nor any independence
within that register is needed.
-/

def regroup (N : Device Q (grid A S) (grid B S)) : Device (words S Q) A B :=
  N.reindex (collect A S Q).symm (collect B S Q).symm

theorem regroup_gate (g : L.Symbol) : regroup (L.unroll.gate g) = L.gate g := rfl

theorem regroup_comp (M : Device Q (grid B S) (grid C S))
    (N : Device Q (grid A S) (grid B S)) :
    regroup (M.comp N) = (regroup M).comp (regroup N) := by
  unfold regroup KrausFamily.comp KrausFamily.reindex
  congr 1
  funext i
  exact blocks_mul _ _

def Hardware.grouped (d : Hardware L.unroll J) : Hardware L J where
  replace j g := regroup (d.replace j g)
  complete j g := (d.complete j g).reindex _ _

theorem Net.unroll_run (u : Net L J A B) (h : J → Bool) (d : Hardware L.unroll J) :
    regroup (u.unroll.run h d) = u.run h d.grouped := by
  induction u with
  | gate j g =>
    change regroup (if h j then d.replace j g else L.unroll.gate g) =
      if h j then d.grouped.replace j g else L.gate g
    cases h j <;> rfl
  | thenDo u v hu hv => rw [unroll, run, run, regroup_comp, hu, hv]
  | both u v hu hv =>
    rw [unroll, run, run, run, ← hu, ← hv]
    rfl
  | wires u i o hu =>
    rw [unroll, run, run, ← hu]
    rfl

theorem regroup_apply (M : Device Q (grid A S) (grid B S)) (X : Act (words S Q) A A) :
    (regroup M).map X =
      blocks (M.map (X.submatrix (collect A S Q) (collect A S Q))) := by
  have he : X = blocks (X.submatrix (collect A S Q) (collect A S Q)) := rfl
  conv => lhs; rw [he]
  ext x y
  simp only [regroup, blocks, KrausFamily.map_apply, KrausFamily.reindex, Matrix.sum_apply,
    Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_apply]

theorem Hardware.Close.grouped {d : Hardware L.unroll J} (hd : d.Close η) (hη : 0 ≤ η) :
    d.grouped.Close η := by
  intro i g
  have he := (hd i g).route (collect (L.input g) S Q).symm (collect (L.output g) S Q).symm hη
  rw [← regroup_gate (L := L) g]
  suffices (d.grouped.replace i g).map - (regroup (L.unroll.gate g)).map =
      (rebase (collect (L.output g) S Q).symm (collect (L.output g) S Q).symm).comp
        (((d.replace i g).map - (L.unroll.gate g).map).comp
          (rebase (collect (L.input g) S Q) (collect (L.input g) S Q))) by rwa [this]
  apply LinearMap.ext
  intro X
  change (regroup (d.replace i g)).map X - (regroup (L.unroll.gate g)).map X = _
  rw [regroup_apply (A := L.input g) (B := L.output g) (d.replace i g) X,
    regroup_apply (A := L.input g) (B := L.output g) (L.unroll.gate g) X]
  rfl

end

/-!
## Input digits and arbitrary classical readout

Regrouping is just a permutation of the basis, at both the ideal
source and the noisy physical target.
-/

section

open SupportedChannel

variable {L : Alphabet (words S Q)} [DecidableEq O]

theorem Entrance.density_unroll (x : Wire A (words S Q)) :
    density ((collect A S Q).symm x) =
      (density x).submatrix (collect A S Q) (collect A S Q) := by
  let : IsEmpty start.Carrier := ⟨fun e => Empty.elim e⟩
  rw [density_formula, density_formula]
  ext y z
  simp only [loadWord, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Equiv.eq_symm_apply, Fintype.sum_unique]

theorem born_blocks (X : Act Q (grid B S) (grid B S)) (f : Wire B (words S Q) → O) :
    born (f ∘ collect B S Q) X = born f (blocks X) := by
  funext z
  unfold born mass
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Fintype.sum_equiv (collect B S Q) _ _ (fun _ => rfl)

theorem Net.unroll_born (u : Net L J A B) (h : J → Bool) (d : Hardware L.unroll J)
    (x : Wire A (words S Q)) (f : Wire B (words S Q) → O) :
    born (f ∘ collect B S Q) ((u.unroll.run h d).map (Entrance.density ((collect A S Q).symm x))) =
      born f ((u.run h d.grouped).map (Entrance.density x)) := by
  rw [Entrance.density_unroll, born_blocks, ← regroup_apply, unroll_run]

theorem Entrance.expected_unroll (u : Net L J A B)
    (x : Wire A (words S Q)) (f : Wire B (words S Q) → O) :
    expected u.unroll ((collect A S Q).symm x) (f ∘ collect B S Q) = expected u x f :=
  u.unroll_born (fun _ => false) (L.unroll.intact J) x f

theorem Net.LocalOutput.unroll [Fintype O] {u : Net L J A B}
    {x : Wire A (words S Q)} {f : Wire B (words S Q) → O} {p : O → ℝ}
    (h : u.LocalOutput x f p q ε) :
    u.unroll.LocalOutput ((collect A S Q).symm x) (f ∘ collect B S Q) p q ε := by
  intro η hη hr d hd
  rw [noisy, u.unroll_born]
  exact h _ hη hr _ (hd.grouped hη)

end

section

variable {T X : Ports}

/-!
## Resetting at every gate boundary

A guard is part of the mixed transition to be synthesized, including
at an idle. Every incident input is reset independently before it
interacts with the other inputs. The output always uses the chosen
basis inclusion unless the transition itself is faulty.
-/

section

variable (a : Adapter Q T)

def Alphabet.guard (G : Alphabet Q) : Alphabet T where
  Symbol := G.Symbol
  input := G.input
  output := G.output
  gate g := (a.pack _).comp ((G.gate g).comp (a.unpack _))
  complete g := (a.pack_tp _).comp ((G.complete g).comp (a.unpack_tp _))

theorem Alphabet.Bounded.guard (h : G.Bounded b) : (G.guard a).Bounded b := h

namespace Net

def guard : {A B : Ports} → Net G J A B → Net (G.guard a) J A B
  | _, _, .gate j g => .gate (G := G.guard a) j g
  | _, _, .thenDo u v => .thenDo (guard u) (guard v)
  | _, _, .both u v => .both (guard u) (guard v)
  | _, _, .wires u i o => .wires (guard u) i o

theorem guard_events (u : Net G J A B) : (u.guard a).events = u.events := by
  induction u <;> simp only [guard, events, *]

theorem guard_ticks (u : Net G J A B) : (u.guard a).ticks = u.ticks := by
  induction u <;> simp only [guard, ticks, *]

theorem guard_space (u : Net G J A B) : (u.guard a).space = u.space := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => rw [guard, space, space, hu, hv]
  | both u v hu hv => rw [guard, space, space, hu, hv]
  | wires _ _ _ hu => exact hu

theorem guard_timed (u : Net G J A B) : (u.guard a).Timed ↔ u.Timed := by
  induction u <;> simp only [guard, Timed, guard_ticks, *]

theorem guard_index {I : Type} (u : Net G J A B) (e : J → I) :
    (u.index e).guard a = (u.guard a).index e := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv => rw [index, guard, guard, index, hu, hv]
  | both u v hu hv => rw [index, guard, guard, index, hu, hv]
  | wires u i o hu => rw [index, guard, guard, index, hu]

end Net

end

/-!
## Exact ideal semantics for arbitrary mixed source gates

The comparison is for every observable, before restricting to
computational-basis inputs and classical readout.
-/

section

open SupportedChannel

variable (a : Adapter Q T)

theorem Net.guard_ideal (u : Net G J A B) (M : Act T B B) :
    (a.pack A).adjoint.map ((u.guard a).ideal.adjoint.map M) =
      u.ideal.adjoint.map ((a.pack B).adjoint.map M) := by
  induction u with
  | gate j g =>
    change (a.pack _).adjoint.map (((a.pack _).comp
      ((G.gate g).comp (a.unpack _))).adjoint.map M) = (G.gate g).adjoint.map _
    rw [mixed_pull_comp, mixed_pull_comp, a.pack_unpack_pull]
  | thenDo u v hu hv =>
    change (a.pack _).adjoint.map (((v.guard a).ideal.comp (u.guard a).ideal).adjoint.map M) =
      (v.ideal.comp u.ideal).adjoint.map _
    rw [pull_comp, pull_comp, hu, hv]
  | both u v hu hv =>
    change (a.pack _).adjoint.map
      ((tensorDevice (u.guard a).ideal (v.guard a).ideal).adjoint.map M) =
        (tensorDevice u.ideal v.ideal).adjoint.map _
    rw [Matrix.matrix_eq_sum_single M]
    simp only [map_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [side_single, pull_tensor, a.pack_pair, hu, hv, a.pack_pair, pull_tensor]
  | wires u i o hu =>
    change (a.pack _).adjoint.map
      (((u.guard a).ideal.reindex (move T i) (move T o)).adjoint.map M) =
        (u.ideal.reindex (move Q i) (move Q o)).adjoint.map _
    rw [← move_back o M, pull_move, a.pack_move, hu, a.pack_move o, pull_move]

theorem Entrance.expected_guard [DecidableEq O] (u : Net G J A B) (x : Wire A Q)
    (f : Wire B Q → O) :
    expected (u.guard a) (a.input x) (f ∘ a.output) = expected u x f := by
  unfold expected
  rw [← a.compress_born]
  funext z
  rw [born, born, Terminal.Records.mass_at, Terminal.Records.mass_at,
    a.compress_pull, u.guard_ideal, a.pack_unpack_pull]

end

/-!
## Packing one local alphabet into another

Loading and reporting have no implicit quantum gates. They specify
the basis preparation supplied to the experiment and the deterministic
interpretation of the measured digits.
-/

namespace Adapter

variable (a : Adapter Q (words S T))

def load (x : Wire A Q) : Wire (grid A S) T := (collect A S T).symm (a.input x)

def read (y : Wire (grid B S) T) : Wire B Q := a.output (collect B S T y)

theorem read_load (x : Wire A Q) : a.read (a.load x) = x := a.output_input x

def gates (G : Alphabet Q) : Alphabet T := (G.guard a).unroll

def expand (u : Net G J A B) : Net (a.gates G) J (grid A S) (grid B S) :=
  (u.guard a).unroll

theorem bounded [Nonempty S] (h : G.Bounded b) :
    (a.gates G).Bounded (b * Fintype.card S) := (h.guard a).unroll

theorem events (u : Net G J A B) : (a.expand u).events = u.events :=
  (Net.unroll_events (u.guard a)).trans (u.guard_events a)

theorem ticks (u : Net G J A B) : (a.expand u).ticks = u.ticks :=
  (Net.unroll_ticks (u.guard a)).trans (u.guard_ticks a)

theorem timed (u : Net G J A B) : (a.expand u).Timed ↔ u.Timed :=
  (Net.unroll_timed (u.guard a)).trans (u.guard_timed a)

theorem space (u : Net G J A B) : (a.expand u).space = u.space * Fintype.card S :=
  (Net.unroll_space (u.guard a)).trans (congrArg (· * Fintype.card S) (u.guard_space a))

theorem expected [DecidableEq O] (u : Net G J A B) (x : Wire A Q) (f : Wire B Q → O) :
    Entrance.expected (a.expand u) (a.load x) (f ∘ a.read) = Entrance.expected u x f :=
  (Entrance.expected_unroll (u.guard a) (a.input x) (f ∘ a.output)).trans
    (Entrance.expected_guard a u x f)

end Adapter

end

end

end FTQCLean.AharonovBenOr.Network
