import ResidualAffineObservationRankPrivateGroupTight

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineRows (encSystem)
open AffineClauseVolume (Query Satisfiable)
open PrivateGroupMass (dropGroup remainder directions)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 3400000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

def findGroup (q : Query) : Option (CNF Nat) :=
  (SharedCoverMass.packets 8 q.2.dedup).find? (eligible q)

theorem findGroup_none_iff (q : Query) : findGroup q = none ↔
    ∀ g : CNF Nat, g.Sublist q.2.dedup → eligible q g = false := by
  rw [findGroup,List.find?_eq_none]
  constructor
  · intro absent g sub
    have out (yes : eligible q g = true) : False := by
      have tight := (isTight_exact _).mp (eligible_exact.mp yes).1 |>.2
      have small := group_length_le_bill 3 (directions q.1 (remainder q.2 g).distinctVars) g
      rw [tight] at small
      exact absent g (SharedCoverMass.packets_mem.mpr ⟨small,sub⟩) yes
    exact Bool.eq_false_iff.mpr out
  · intro absent g seen
    simp [absent g (SharedCoverMass.packets_mem.mp seen).2]

private theorem findGroup_spec {q : Query} {g : CNF Nat} (hit : findGroup q = some g) :
    g.Sublist q.2.dedup ∧ eligible q g = true :=
  ⟨(SharedCoverMass.packets_mem.mp (List.mem_of_find?_eq_some hit)).2,List.find?_some hit⟩

def step (q : Query) : Query := (findGroup q).elim q (dropGroup q)

theorem step_exact (q : Query) : Satisfiable (step q) ↔ Satisfiable q := by
  cases hit : findGroup q with
  | none => simp [step,hit]
  | some g => simpa [step,hit] using drop_exact (findGroup_spec hit).2

theorem step_shape (q : Query) : (step q).1 = q.1 ∧ (step q).2.Sublist q.2 := by
  cases hit : findGroup q with
  | none => exact (by simp [step,hit])
  | some g => simpa [step,hit] using
      (show (dropGroup q g).1 = q.1 ∧ (dropGroup q g).2.Sublist q.2 from ⟨rfl,List.filter_sublist⟩)

private theorem step_shortens {q : Query} {g : CNF Nat} (hit : findGroup q = some g) :
    (step q).2.length < q.2.length := by
  obtain ⟨sub,yes⟩ := findGroup_spec hit
  have tight := (isTight_exact _).mp (eligible_exact.mp yes).1 |>.2
  cases g with
  | nil => simp [PrivateGroupMass.bill] at tight
  | cons c cs =>
    have chosen := sub.subset (show c ∈ c::cs from List.mem_cons_self)
    simp only [step,hit,Option.elim_some,dropGroup,remainder]
    exact List.length_filter_lt_length_iff_exists.mpr
      ⟨c,List.mem_dedup.mp chosen,by simp⟩

def close (q : Query) : Query := step^[q.2.length] q

theorem close_exact (q : Query) : Satisfiable (close q) ↔ Satisfiable q := by
  have iter (i : Nat) : Satisfiable (step^[i] q) ↔ Satisfiable q := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact iter _

theorem close_no_group (q : Query) :
    ∀ g : CNF Nat, g.Sublist (close q).2.dedup → eligible (close q) g = false := by
  have exhausted (i : Nat) (p : Query) (budget : p.2.length ≤ i) : findGroup (step^[i] p) = none := by
    induction i generalizing p with
    | zero =>
      cases hit : findGroup p with
      | none => exact hit
      | some g =>
        have shorter := step_shortens hit
        omega
    | succ i ih =>
      cases hit : findGroup p with
      | none =>
        have fixed : step p = p := by simp [step,hit]
        simpa only [Function.iterate_fixed fixed] using hit
      | some g =>
        rw [Function.iterate_succ_apply]
        exact ih (step p) (by have shorter := step_shortens hit; omega)
  exact (findGroup_none_iff _).mp (exhausted _ q le_rfl)

private abbrev N := encNat
private abbrev B := encBool
private abbrev G := encSystem
private abbrev C := encCNF
private abbrev R := encList (encPair N B)
private abbrev Q := encPair G C
private abbrev O := encOption B

attribute [local irreducible] eligible SharedCoverMass.packets in
theorem findGroup_poly : ComputableInPolyTime findGroup Q (encOption C) :=
  findWithInput (test := fun (q : Query) g => eligible q g)
    ((SharedCoverMass.packets_poly 8).comp ((AutarkyProfile.dedup_poly R).comp (snd G C))) eligible_poly

theorem step_poly : ComputableInPolyTime step Q Q := by
  let ctx := fst Q C
  let group := snd Q C
  have drop := ctx.fst'.prod (PrivateGroupMass.remainder_poly.comp (ctx.snd'.prod group))
  exact optionElimWithInput (body := fun (q : Query) g => dropGroup q g) findGroup_poly id' drop

attribute [local irreducible] step in
theorem close_poly : ComputableInPolyTime close Q Q := by
  let fuel := (length_list R).comp (snd G C)
  refine iterateWith (par := id) (step := fun (_ : Query) => step) id' fuel id'
    (step_poly.comp (snd Q Q)) PolyBounded.self ?_
  intro q i _
  have shape (j : Nat) : (step^[j] q).1 = q.1 ∧ (step^[j] q).2.Sublist q.2 := by
    induction j with
    | zero => exact ⟨rfl,List.Sublist.refl _⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have s := step_shape (step^[j] q)
      exact ⟨s.1.trans ih.1,s.2.trans ih.2⟩
  simp only [length_encPair,(shape i).1]
  exact Nat.add_le_add_left (length_encList_sublist R (shape i).2) _

def solve (groupCap k cap : Nat) (q : Query) : Option Bool :=
  (Readings.solve groupCap k cap q).orElse fun _ => Readings.onSignals groupCap k cap (close q)

theorem solve_exact {groupCap k cap : Nat} {q : Query} {b : Bool}
    (hit : solve groupCap k cap q = some b) : b = true ↔ Satisfiable q := by
  cases first : Readings.solve groupCap k cap q with
  | none => exact (Readings.onSignals_exact (by simpa [solve,first] using hit)).trans (close_exact q)
  | some v =>
    have same : v = b := by simpa [solve,first] using hit
    subst b
    exact Readings.solve_exact first

attribute [local irreducible] Readings.solve Readings.onSignals close in
theorem solve_poly (groupCap k cap : Nat) : ComputableInPolyTime (solve groupCap k cap) Q O := by
  apply (optionElimWithInput (body := fun (_ : Query) b => some b) (Readings.solve_poly groupCap k cap)
    ((Readings.onSignals_poly groupCap k cap).comp close_poly) ((optionSome B).comp (snd Q B))).of_enc_eq
  intro q
  cases h : Readings.solve groupCap k cap q <;> simp [solve,h]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupProjection.Tight

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin

set_option maxHeartbeats 3400000
set_option maxRecDepth 19000
attribute [local irreducible] ComputableInPolyTime

def solve (groupCap k cap : Nat) (f : CNF Nat) : Option Bool :=
  AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight.solve groupCap k cap (SharedStack.query f)

theorem solve_exact {groupCap k cap : Nat} {f : CNF Nat} {b : Bool}
    (hit : solve groupCap k cap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight.solve_exact hit).trans
    (SharedStack.query_exact f)

attribute [local irreducible] AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight.solve SharedStack.query in
theorem solve_poly (groupCap k cap : Nat) :
    ComputableInPolyTime (solve groupCap k cap) encCNF (encOption encBool) :=
  (AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Tight.solve_poly groupCap k cap).comp
    SharedStack.query_poly

theorem P_eq_NP_of_positive_coverage {groupCap k cap : Nat}
    (covers : ∀ f ∈ ThreeSAT, solve groupCap k cap f = some true) {A : Type} (enc : A ↪ List Bool) :
    P enc = NP enc := by
  let decision := fun f => (solve groupCap k cap f).getD false
  have time : ComputableInPolyTime decision encCNF encBool :=
    optionGetDWithInput (solve_poly groupCap k cap) (const false)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decision time _ enc
  intro f
  constructor
  · intro yes
    cases found : solve groupCap k cap f with
    | none => simp [decision,found] at yes
    | some b => exact (solve_exact found).mp (by simpa [decision,found] using yes)
  · intro positive
    simp [decision,covers f positive]

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.PrivateGroupProjection.Tight

