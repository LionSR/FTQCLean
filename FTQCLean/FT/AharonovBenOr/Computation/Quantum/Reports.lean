/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Quantum.Result
import FTQCLean.FT.AharonovBenOr.Computation.Response.QuantumJoint
import FTQCLean.FT.AharonovBenOr.Computation.Response.ReplacedRead

/-!
# Exact probabilities for every operator on the input code
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

open PhysicalClock SignedClock RecordChronology

variable [DecidableEq J] [Fintype J] [Nonempty S] [Nonempty B]
    {u : Net G J A B} {o : B ↪ J} {U : Finset J} {s : Chain m w r U}
    {t : Chain m w r (univ : Finset J)} {F : Finset (J × Address m r)}
    [Finite O] [DecidableEq O]

omit [Nonempty B] [Nonempty S] [Finite O] in
theorem Logical.mass (h : Logical c v P u t) (ht : t.project F = ∅)
    {K : Device Q (region S r A) (region S r B)} (hk : K.IsTP)
    (ha : Admitted (P.compile r u) (flatten m r (marks F)) K)
    (ρ : Act Q A A) (f : Wire B Q → O) :
    born f ((repeatedRead c v r B).map (K.map ((repeatedEncode c r A).map ρ))) =
      born f (u.ideal.map ρ) := by
  funext z
  rw [born, born, Terminal.Records.mass_at, Terminal.Records.mass_at, K.trace_map_mul,
    (repeatedEncode c r A).trace_map_mul, h F ht K hk ha]

theorem Visible.mass (h : Visible c v P R u o s) (hs : s.project F = ∅)
    (ρ : Act Q (region S r A) (region S r A)) (f : Wire B Q → O)
    (d : Hardware G (sites m r J)) :
    let a := flatten m r (marks F)
    let T := (Terminal.root G o).compile P R r
    let b := P.compile r u
    born (f ∘ R.ballot r B) (((T.finish b).run a d).map ρ) =
      born f ((repeatedRead c v r B).map ((b.run a d).map ρ)) := by
  intro a T b
  funext z
  rw [born, born, Terminal.Records.mass_at, Terminal.Records.mass_at, (b.run a d).trace_map_mul,
    (h F hs O f).replaced d z]

theorem exact_state (h : Logical c v P u t) (g : Visible c v P R u o s)
    (ht : t.project F = ∅) (hs : s.project F = ∅) (ρ : Act Q A A) (f : Wire B Q → O) :
    let a := flatten m r (marks F)
    let T := (Terminal.root G o).compile P R r
    let b := P.compile r u
    ∀ (hn : (T.finish b).Timed) (d : (T.timeline b hn).Noise a),
      born (f ∘ R.ballot r B) (((T.timeline b hn).operate a d).map
        ((repeatedEncode c r A).map ρ)) = born f (u.ideal.map ρ) := by
  intro a T b hn d
  obtain ⟨K, Y, hK, hY, hK', hY', he⟩ := T.factor b hn a d
  have hh := (g F hs O f).pull_complete hY' (pull_one _ hY) (b.response_le _ hK')
  rw [he, ← h.mass ht hK (.inl hK') ρ f]
  funext z
  rw [born, born, Terminal.Records.mass_at, Terminal.Records.mass_at, pull_comp, hh,
    K.trace_map_mul]

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
