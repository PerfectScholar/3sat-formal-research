import ResidualAffineObservationRankPrivateDirection

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (Query Satisfiable)

set_option maxHeartbeats 2300000
set_option maxRecDepth 14500
attribute [local irreducible] ComputableInPolyTime

private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := encList (encPair encNat encBool)
private abbrev Q := encPair G C
private abbrev O := encOption encBool

theorem without_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => without p.1 p.2) (encPair C R) C := by
  let ctx := encPair C R
  let clause := snd ctx R
  let target := (fst ctx R).snd'
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) r => r != p.2)
    (fst C R) (bool_not.comp (beq clause target))

attribute [local irreducible] without observationRank in
theorem removable_poly :
    ComputableInPolyTime (fun p : Query × Clause Nat => removable p.1 p.2) (encPair Q R) encBool := by
  let q := fst Q R
  let reduced := without_poly.comp (q.snd'.prod (snd Q R))
  exact unary_lt' (observationRank_poly.comp (q.fst'.prod reduced)) (observationRank_poly.comp q)

attribute [local irreducible] removable in
theorem step_poly : ComputableInPolyTime step Q Q := by
  let kept := filterWithInput (test := fun (q : Query) r => !(removable q r))
    (snd G C) (bool_not.comp removable_poly)
  exact (fst G C).prod kept

attribute [local irreducible] step in
theorem close_poly : ComputableInPolyTime close Q Q := by
  let count := (length_list R).comp (snd G C)
  refine iterateWith (par := id) (step := fun (_ : Query) => step) id' count id'
    (step_poly.comp (snd Q Q)) PolyBounded.self ?_
  intro q i _
  have body := length_encList_sublist R (iterate_sublist q i)
  show (Q (step^[i] q)).length ≤ (Q q).length
  simp only [length_encPair,iterate_board]
  exact Nat.add_le_add_left body _

open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors in
def prepare (q : Query) : Query := close (RankOneClosure.close q)

open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors in
theorem prepare_exact (q : Query) : Satisfiable (prepare q) ↔ Satisfiable q :=
  (close_exact (RankOneClosure.close q)).trans (Absorbed.closed_sat q)

open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors in
theorem prepare_poly : ComputableInPolyTime prepare Q Q :=
  close_poly.comp RankOneClosure.close_poly

def solve (k cap : Nat) (q : Query) : Option Bool :=
  (Absorbed.finish k cap (prepare q)).orElse fun _ => Absorbed.solve k cap q

theorem solve_exact {k cap : Nat} {q : Query} {b : Bool} (hit : solve k cap q = some b) :
    b = true ↔ Satisfiable q := by
  cases first : Absorbed.finish k cap (prepare q) with
  | none => exact Absorbed.solve_exact (by simpa [solve,first] using hit)
  | some found =>
    have equal : found = b := by simpa [solve,first] using hit
    subst b
    exact (Absorbed.finish_exact first).trans (prepare_exact q)

theorem solve_retains {k cap : Nat} {q : Query} {b : Bool} (hit : Absorbed.solve k cap q = some b) :
    solve k cap q = some b := by
  cases first : Absorbed.finish k cap (prepare q) with
  | none => simp [solve,first,hit]
  | some found =>
    have equal := Bool.eq_iff_iff.mpr
      (((Absorbed.finish_exact first).trans (prepare_exact q)).trans (Absorbed.solve_exact hit).symm)
    simp [solve,first,equal]

theorem solve_of_cleared {k cap : Nat} {q : Query} (empty : (prepare q).2 = []) :
    solve k cap q = some (XORSAT.solve (prepare q).1) := by
  simp [solve,Absorbed.finish,empty]

attribute [local irreducible] Absorbed.finish Absorbed.solve prepare in
theorem solve_poly (k cap : Nat) : ComputableInPolyTime (solve k cap) Q O := by
  let first := (Absorbed.finish_poly k cap).comp prepare_poly
  apply (optionElimWithInput (body := fun (_ : Query) b => some b) first
    (Absorbed.solve_poly k cap) ((optionSome encBool).comp (snd Q encBool))).of_enc_eq
  intro q
  cases first : Absorbed.finish k cap (prepare q) <;> simp [solve,first]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateDirection

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

open CanonicalResidual.PhaseJoin

attribute [local irreducible] ComputableInPolyTime

def solve (k cap : Nat) (f : CNF Nat) : Option Bool :=
  PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection.solve k cap (SharedStack.query f)

theorem solve_exact {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : solve k cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection.solve_exact hit).trans (SharedStack.query_exact f)

theorem solve_retains {k cap : Nat} {f : CNF Nat} {b : Bool} (hit : Absorbed.solve k cap f = some b) :
    solve k cap f = some b := PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection.solve_retains hit

attribute [local irreducible] PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection.solve SharedStack.query in
theorem solve_poly (k cap : Nat) : ComputableInPolyTime (solve k cap) encCNF (encOption encBool) := by
  unfold solve
  exact (PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateDirection.solve_poly k cap).comp SharedStack.query_poly

theorem P_eq_NP_of_positive_coverage {k cap : Nat}
    (covers : ∀ f ∈ ThreeSAT, solve k cap f = some true) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc := by
  let decision := fun f => (solve k cap f).getD false
  have time : ComputableInPolyTime decision encCNF encBool :=
    optionGetDWithInput (solve_poly k cap) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decision time _ enc
  intro f
  constructor
  · intro yes
    cases found : solve k cap f with
    | none => simp [decision,found] at yes
    | some b => exact (solve_exact found).mp (by simpa [decision,found] using yes)
  · intro positive
    simp [decision,covers f positive]

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateDirection

