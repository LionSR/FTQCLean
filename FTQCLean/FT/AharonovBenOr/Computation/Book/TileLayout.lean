/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.Tile
import FTQCLean.FT.AharonovBenOr.Network.Circuit.Step

/-!
# A common time and disjoint physical slots for all replacements
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

def Recipes (G : Alphabet Q) (c : Code Q S) (k : ℕ) (radius : ℕ := k) :=
  ∀ g, Tile G c k (alphabetSpace G g) radius

structure Layout (G : Alphabet Q) (c : Code Q S) (k : ℕ) (radius : ℕ := k) where
  script : ∀ g, Script G (grid (G.input g) S) (grid (G.output g) S)
  time : ℕ
  count : ℕ
  width : ℕ
  timed : ∀ g, (script g).Timed
  ticks : ∀ g, (script g).ticks = time
  size : ∀ g, (script g).events.length ≤ count
  space : ∀ g, (script g).space ≤ width
  protects : ∀ g, Protects c k (alphabetSpace G g) (script g) radius

variable {c : Code Q S}

def Recipes.layout [Finite G.Symbol] (v : Recipes G c k ρ) : Layout G c k ρ := by
  let _ := Fintype.ofFinite G.Symbol
  let w := univ.sup (fun g => (v g).duration)
  let t := fun g => w - (v g).duration
  let u := fun g => (v g).make (t g)
  refine ⟨u, w, univ.sup (fun g => (u g).events.length), univ.sup (fun g => (u g).space),
    fun g => (v g).timed (t g), ?_, ?_, ?_, fun g => (v g).protects (t g)⟩
  · intro g
    have h : (v g).duration ≤ w := le_sup (f := fun j => (v j).duration) (mem_univ g)
    exact ((v g).ticks (t g)).trans (Nat.add_sub_of_le h)
  · exact fun g => le_sup (f := fun i => (u i).events.length) (mem_univ g)
  exact fun g => le_sup (f := fun i => (u i).space) (mem_univ g)

theorem Protects.place {Y : Space Q B A} {u : Script G (grid A S) (grid B S)}
    (h : Protects c k Y u ρ) (he : u.events.length ≤ m)
    (a : Fin m → Bool) (ha : tally a ≤ k) :
    grouping ((Script.place u he).path a) ≤ (cut c ρ).through (Clean A) (Clean B) Y := by
  rintro _ ⟨M, hm, rfl⟩
  rw [Net.path_eq_span_histories _ _ (Script.place_once _ _)] at hm
  let V := (cut c ρ).through (Clean A) (Clean B) Y
  refine Submodule.span_induction (p := fun m _ => blocks m ∈ V) ?_ V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun z _ _ => V.smul_mem z) hm
  rintro _ ⟨d, i, rfl⟩
  obtain ⟨n, hn, ht⟩ := Script.place_branch u he a d i
  exact h (hn.trans ha) ht

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
