/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.TripartiteLatin.Panels.Layout

/-!
# Moving a panel into a larger register

The large-label condition and the exact work are invariant under
an embedding, including when the panel has three nonempty parts.
-/

open Finset Function

namespace Symp.Checks.TripartiteLatin

open PairedLatin Piece

variable {V U J : Type*} (e : V ↪ U) (p : Piece V)

def embed : Piece U := ⟨p.a.map e, p.b.map e, p.c.map e⟩

@[simp] theorem embed_price : (embed e p).price = p.price := by
  simp [embed, price]

theorem embed_total (f : U → U → F2) :
    total (embed e p) f = total p (fun x y => f (e x) (e y)) := by
  simp only [total, embed, sum_map]

variable [DecidableEq V] [DecidableEq U]

omit [DecidableEq V] [DecidableEq U] in
theorem embed_valid (hp : p.Valid) : (embed e p).Valid := by
  simpa [embed, Valid] using hp

theorem embed_cuts (t : Fin 3) : (embed e p).cuts t = (p.cuts t).map e := by
  fin_cases t <;> simp [embed, cuts, map_union]

omit [DecidableEq V] in
theorem embed_sign (j k : U) :
    (embed e p).sign j k = total p (fun x y => edgeSign j k (e x, e y)) := by
  simp only [sign, embed, wedge_map, total]

def liftSites (B : Heavy V J) : Heavy U J where
  sites i := embed e (B.sites i)
  valid i := embed_valid _ _ (B.valid i)
  large i a := by rw [embed_cuts, card_map]; exact B.large i a
  unique := by
    rintro ⟨i, a⟩ ⟨j, b⟩ he
    simp only [embed_cuts] at he
    exact B.unique (map_injective e he)

end Symp.Checks.TripartiteLatin
