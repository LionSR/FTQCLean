/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Distance
import FTQCLean.FT.AharonovBenOr.Computation.Concatenation.Base.BlockEncoder

/-!
# The polynomial code as a one-level computation code

The logical letter `a` is encoded as the uniform superposition of the values of the polynomials of
degree at most `d` with value `a` at zero. The gadgets of the polynomial library are proved correct
for a boundary written with Pauli errors, `PolynomialFrame.nativeBoundary`. Here this boundary is
identified with the boundary `cut` of Definition 9, where at most `k` sites carry an arbitrary
operator, and the exact recovery circuit of the library is shown to satisfy the correction and range
clauses of Definition 20.
-/

open Matrix Finset

namespace FTQCLean.AharonovBenOr

open LevelReduction PolynomialMachine ReversibleArithmetic

noncomputable section

/-! ### The letter of a word -/

namespace TwoBlockSumBoundary.PolynomialFrame

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

/-- The words of the encoded letter `a` interpolate to `a` at zero. -/
theorem evalWord_of_encoded (x : I → ZMod p) (a : ZMod p) (h : f.encodeWord x a ≠ 0) :
    f.evalWord x = a := by
  classical
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  change polynomialLabelKet f.points f.nz f.degree a x ≠ 0 at h
  rw [f.label_entry hd] at h
  by_contra hn
  exact h (ite_eq_right fun hh => hn hh.2)

omit [DecidableEq I] in
/-- Adding the constant word `a` sends the encoded letter `0` to the encoded letter `a`. -/
theorem encodeWord_translate (x : I → ZMod p) (a : ZMod p) :
    f.encodeWord (x + fun _ => a) a = f.encodeWord x 0 := by
  classical
  have hd : f.degree < Fintype.card I := by rw [f.length]; omega
  change polynomialLabelKet f.points f.nz f.degree a _ =
    polynomialLabelKet f.points f.nz f.degree 0 x
  rw [f.label_entry hd, f.label_entry hd]
  refine ite_congr (propext (and_congr (Submodule.add_mem_iff_left _ (f.const_rs _ _)) ?_))
    (fun _ => rfl) fun _ => rfl
  rw [f.eval_add, f.eval_const, add_eq_right]

end TwoBlockSumBoundary.PolynomialFrame

/-! ### The code -/

namespace LevelReduction.ComputationCode.PolynomialBase

open TwoBlockSumBoundary TwoBlockSumBoundary.PolynomialFrame

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

/-- The polynomial code of the library, with one site for each evaluation point. -/
def polynomialCode (hd : 0 < f.degree) : Code (fieldPorts p) (positionsOf I) :=
  blockCode (by rw [f.length]; omega) f.encodeWord f.encodeWord_gram

variable (hd : 0 < f.degree)

theorem embed_block : outputBlock (polynomialCode f hd).embed = blockEncoder f.encodeWord :=
  blockCode_embed

/-- The operators with at most `n` damaged sites are the span of the Pauli errors of weight at most
`n` on the encoding operator. -/
theorem sector_iff (n : ℕ) (T : Act (fieldPorts p) (positionsOf I) one) :
    T ∈ sector (polynomialCode f hd) n ↔
      (show Matrix (I → ZMod p) (ZMod p) ℂ from outputBlock T) ∈ f.sector n := by
  rw [sector_siteImages, embed_block]
  exact (SetLike.ext_iff.mp (f.sector_as_sites n) _).symm

/-! ### Recovery -/

variable [Nonempty I]

/-- The recovery circuit of the library on the sites of one block. -/
def recovery : Script (polynomialAlphabet p) (positionsOf I) (positionsOf I) :=
  onSites f.physicalRepair

theorem recovery_timed : (recovery f).Timed := onSites_timed

theorem recovery_act {n : ℕ} {M : Act (fieldPorts p) (positionsOf I) (positionsOf I)}
    (h : Branch (recovery f) n M) : f.physicalRepair.act n M := onSites_act h

/-- Without faults the recovery circuit corrects as many errors as the distance of the code allows.
It does not depend on the error budget of the frame. -/
theorem recovery_corrects {q : ℕ} (hq : 2 * q ≤ f.degree) :
    Corrects (polynomialCode f hd) q (recovery f) := by
  refine corrects_of_sector fun i T ht => ?_
  obtain ⟨z, hz⟩ := f.sector_zero (f.repair_sector (n := 0) hq (Nat.zero_le 1)
    (recovery_act f (ideal_branch _ i)) ((sector_iff f hd _ T).mp ht))
  exact ⟨z, output_injective ((output_mul _ T).trans (hz.trans
    (congrArg (z • ·) (embed_block f hd).symm)))⟩

omit [Nonempty I] in
/-- No circuit corrects more than `d / 2` errors, because `d + 1` sites determine the letter. -/
theorem two_mul_le {G : Alphabet (fieldPorts p)} {q : ℕ}
    {v : Script G (positionsOf I) (positionsOf I)} (h : Corrects (polynomialCode f hd) q v) :
    2 * q ≤ f.degree := by
  obtain ⟨s, -, hs⟩ := exists_subset_card_eq (s := (univ : Finset I)) (n := f.degree + 1)
    (by rw [card_univ, f.length]; omega)
  let g (x : I → ZMod p) : ZMod p := (Lagrange.interpolate s f.points x).eval 0
  have hg (x y : I → ZMod p) (hxy : ∀ i ∈ s, x i = y i) : g x = g y :=
    congrArg (Polynomial.eval 0) (Lagrange.interpolate_eq_of_values_eq_on x y hxy)
  have ha (x : I → ZMod p) (a : ZMod p) (hx : f.encodeWord x a ≠ 0) : g x = a := by
    obtain ⟨r, hr⟩ := f.fiber_of_nonzero hx
    exact (congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate_of_eval_eq x f.inj.injOn
      (by rw [hs]; exact Polynomial.mem_degreeLT.mp r.val.property) fun i _ => hr i)).symm.trans
      r.property
  have : Nontrivial (fieldPorts p) := inferInstanceAs (Nontrivial (ZMod p))
  have hn : 2 * q < s.card := h.two_mul_lt (s := s) g hg fun x a => ha x (a ())
  rw [hs] at hn
  omega

/-- The recovery circuit corrects `q` errors exactly when `2q ≤ d`, and no circuit corrects more. -/
theorem recovery_corrects_iff {q : ℕ} :
    Corrects (polynomialCode f hd) q (recovery f) ↔ 2 * q ≤ f.degree :=
  ⟨two_mul_le f hd, recovery_corrects f hd⟩

/-- Fault-free recovery sends every state to a code word. -/
theorem recovery_range : RecoveryRange (polynomialCode f hd) (recovery f) :=
  onSites_range fun _ => f.physical_repair_reset

/-- One arbitrary fault during recovery leaves a correctable block correctable. -/
theorem recovery_confines (hk : 0 < f.budget) {n : ℕ} (hn : n ≤ 1)
    {M : Act (fieldPorts p) (positionsOf I) (positionsOf I)} (h : Branch (recovery f) n M)
    {T : Act (fieldPorts p) (positionsOf I) one}
    (ht : T ∈ sector (polynomialCode f hd) f.budget) :
    M * T ∈ sector (polynomialCode f hd) n := by
  rw [sector_iff, output_mul]
  exact f.physical_repair_sector hk hn (recovery_act f h) ((sector_iff f hd _ T).mp ht)

/-- The library satisfies the local rule for the boundary of Definition 9: a gadget with at most
one fault acts as its gate between blocks with at most `budget` arbitrary errors. -/
theorem library_cut_rule (hk : 0 < f.budget) (hb : f.budget = 1) :
    (f.physicalLibrary hd hk hb).book.LocalRule (cut (polynomialCode f hd) 1) 1 :=
  cut_rule (f.single_site hd hk hb) (embed_block f hd).symm (f.library_rule hd hk hb)

end LevelReduction.ComputationCode.PolynomialBase

end

end FTQCLean.AharonovBenOr
