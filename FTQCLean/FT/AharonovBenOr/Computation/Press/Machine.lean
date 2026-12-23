/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.File

/-!
# A single polynomial-time stack machine including both synthesis boundaries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

open Selector

variable [Nonempty S] (x : Q) (D : Bank (Launch.symbols G x) K w d)
    (P : Book K S m) (R : Reader K S m)
    (Y : Implementation (menu K x) H s)
    (k c : ℕ) {period : ℕ} (ht : 0 < period)

include ht in
theorem repetitions_fast (a : G.Symbol → Bits) :
    Fast (input a) unary (repetitions (G := G) S w d k period c) := by
  have ha : Fast (input a) unary (fun u => u.1.1) := Fast.fst.comp Fast.fst
  have hv := size_fast_at (G := G) k a
  have hr := rounds_fast c ha hv
  have hb := rounds_bound c ha hv
  exact copies_fast_at hr hb (Fast₂.mul.comp ((clock_fast w d).comp (local_fast c ha hv))
    (power_fast period ht hr hb))

include ht in
theorem paper_fast (e : G.Symbol ≃ Fin n) (f : K.Symbol ≃ Fin r)
    (b : (menu K x).Symbol → Bits) :
    Fast (input (symbol e)) (file b) (paper x D P R k period c) := by
  let _ := Fintype.ofEquiv (Fin n) e.symm
  let _ := finite_symbols G x
  let _ := Fintype.ofFinite (Launch.symbols G x).Symbol
  let a := Fintype.equivFin (Launch.symbols G x).Symbol
  have ha : Fast (input (symbol e)) unary (fun u => u.1.1) := Fast.fst.comp Fast.fst
  have hx : Fast (input (symbol e)) unary (fun u => u.1.2.1) :=
    Fast.fst.comp (Fast.snd.comp Fast.fst)
  have hy : Fast (input (symbol e)) unary (fun u => u.1.2.2) :=
    Fast.snd.comp (Fast.snd.comp Fast.fst)
  have hv := size_fast_at (G := G) k (symbol e)
  have hr := rounds_fast c ha hv
  have hb := rounds_bound c ha hv
  have hj := local_fast c ha hv
  have hd := Fast₂.mul.comp ((clock_fast w d).comp hj) (power_fast period ht hr hb)
  have hn := D.expand_fast a (symbol f)
  have hl := hn.comp hj ((input_fast G x (symbol a)).comp hx)
  have hu := hn.comp hj ((use_fast G x e (symbol a)).comp hx
    ((normalize_fast _).comp Fast.snd))
  exact body_fast P R x f b hr hb hd hx hy hl hu

include ht in
theorem machine [Finite G.Symbol] [Finite K.Symbol] :
    ∃ M : Printer G H, ∀ u, M.Halts u (printed x D P R Y k period c u) := by
  let _ := Fintype.ofFinite G.Symbol
  let _ := Fintype.ofFinite K.Symbol
  let _ := menu_finite K x
  let _ := Fintype.ofFinite (menu K x).Symbol
  let e := Fintype.equivFin G.Symbol
  let f := Fintype.equivFin K.Symbol
  let g := Fintype.equivFin (menu K x).Symbol
  obtain ⟨U, hs, hv⟩ := finite_menu (bodyFile Y)
  obtain ⟨b, hb⟩ := dictionary hs
  have h := (expand_fast Y g b).comp (paper_fast x D P R k c ht e f _)
  obtain ⟨M, q, hq⟩ := h.budget (Bound.same _)
  exact ⟨⟨symbol e, b, U, M, q, input_inj (symbol_inj e), hs, restricted_file hb⟩,
    fun u => ⟨hv 1 _, hq u⟩⟩

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
