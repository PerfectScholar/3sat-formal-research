import ResidualAffineObservationRankSharedPlan
import ResidualAffineObservationRankBalanceNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineClauseVolume (Query)
open ClosedComponentSqueeze (assignments_poly)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev K := encList N
private abbrev G := AffineRows.encSystem
private abbrev E := AffineRows.encEqn
private abbrev C := encCNF
private abbrev R := encList (encPair N encBool)
private abbrev Q := encPair G C
private abbrev D := encList Q
private abbrev M := encList D
private abbrev W := encList encBool
private abbrev T := encPair Q K
private abbrev B := encBool
private abbrev U := encUnary
private abbrev O := encOption B
private abbrev P := encPair K M
private abbrev A := encPair Q O
private abbrev S := encList A

attribute [local irreducible] cutBasis phasePackets in
theorem rawMenus_poly (k : Nat) :
    ComputableInPolyTime (fun p : Query × List Nat => rawMenus k p.1 p.2) T M := by
  let basis := cutBasis_poly.comp ((fst Q K).fst'.prod (snd Q K))
  let words := (assignments_poly k).comp basis
  exact mapWithInput (f := fun (p : Query × List Nat) word => phasePackets p.1 p.2 word)
    words phasePackets_poly

theorem pool_poly : ComputableInPolyTime pool D Q := by
  let equations := (AutarkyProfile.dedup_poly E).comp ((flatten E).comp (map (fst G C)))
  let clauses := (AutarkyProfile.dedup_poly R).comp ((flatten R).comp (map (snd G C)))
  exact equations.prod clauses

private theorem reorder_poly {α : Type} [BEq α] [LawfulBEq α] (e : α ↪ List Bool) :
    ComputableInPolyTime (fun p : List α × List α => p.1.filter fun row => p.2.contains row)
      (encPair (encList e) (encList e)) (encList e) := by
  let rs := encList e
  let frame := encPair rs rs
  let seen := contains (fst frame e).snd' (snd frame e)
  exact filterWithInput (test := fun (p : List α × List α) r => p.2.contains r) (fst rs rs) seen

theorem key_poly : ComputableInPolyTime (fun p : Query × Query => key p.1 p.2) (encPair Q Q) Q := by
  let source := fst Q Q
  let row := snd Q Q
  have rules := (reorder_poly E).comp (source.fst'.prod row.fst')
  have clauses : ComputableInPolyTime (fun p : Query × Query => p.1.2.filter fun c => p.2.2.contains c)
      (encPair Q Q) C := by
    change ComputableInPolyTime _ (encPair Q Q) (encList R)
    exact (reorder_poly R).comp (source.snd'.prod row.snd')
  exact rules.prod clauses

attribute [local irreducible] key in
private theorem normalizePhase_poly :
    ComputableInPolyTime (fun p : Query × List Query => p.2.map (key p.1)) (encPair Q D) D := by
  let input := encPair Q D
  have rename := key_poly.comp ((fst input Q).fst'.prod (snd input Q))
  exact mapWithInput (f := fun (p : Query × List Query) q => key p.1 q) (snd Q D) rename

attribute [local irreducible] pool key rawMenus in
theorem menus_poly (k : Nat) : ComputableInPolyTime (fun p : Query × List Nat => menus k p.1 p.2) T M := by
  let ctx := encPair Q M
  have rows := mapWithInput (f := fun (p : Query × Menus) rs => rs.map (key p.1))
    (snd Q M) (normalizePhase_poly.comp ((fst ctx D).fst'.prod (snd ctx D)))
  exact rows.comp (((pool_poly.comp (flatten Q)).prod (id' (encIn := M))).comp (rawMenus_poly k))

theorem keys_poly : ComputableInPolyTime keys M D :=
  (AutarkyProfile.dedup_poly Q).comp (flatten Q)

private theorem sumUnary_poly : ComputableInPolyTime (List.sum : List Nat → Nat) (encList U) U := by
  let inp := encList U
  let args := fst (encPair inp U) U
  let row := snd (encPair inp U) U
  have add : ComputableInPolyTime (fun q : (List Nat × Nat) × Nat => q.1.2 + q.2)
      (encPair (encPair inp U) U) U := unary_add' args.snd' row
  have loop : ComputableInPolyTime (fun q : List Nat => q.foldl (· + ·) 0) inp U := by
    refine foldlWithInput_of_bounded_growth (encA := U) (encL := inp) (encB := U)
      (list := id) (step := fun (_ : List Nat) acc x => acc+x) (const 0)
      ⟨id',add,inferInstance,inferInstance⟩
      (growth := fun q => (inp q).length) ⟨PolyBounded.self,?_⟩
    intro src acc n used
    have h : (U n).length ≤ (inp src).length := length_le_encList_of_mem U used
    simpa only [encUnary_apply,List.length_replicate,Nat.add_le_add_iff_left] using h
  exact loop.of_enc_eq (fun q => by rw [List.sum_eq_foldl])

attribute [local irreducible] keys observationRank in
theorem charge_poly (k : Nat) : ComputableInPolyTime (charge k) M U :=
  sumUnary_poly.comp ((map ((unary_pow (k+1)).comp observationRank_poly)).comp keys_poly)

attribute [local irreducible] menus charge rank observationRank in
theorem offer_poly (k : Nat) : ComputableInPolyTime (fun p : Query × List Nat => offer k p.1 p.2) T (encOption P) := by
  let active := rank_poly.comp ((fst Q K).fst'.prod (snd Q K))
  let pos := unary_lt' (const (encOut := U) 0) active
  let input := fst T M
  let phases := snd T M
  let budget := (unary_pow (k+1)).comp (observationRank_poly.comp input.fst')
  let fit := unary_lt' ((charge_poly k).comp phases) budget
  let report := (optionSome P).comp (input.snd'.prod phases)
  let accepted := (fit.ite report (const none)).comp ((id' (encIn := T)).prod (menus_poly k))
  exact (pos.ite accepted (const none)).of_enc_eq (fun _ => by
    simp only [offer,Function.comp_apply,decide_eq_true_eq])

attribute [local irreducible] offer in
theorem choose_poly (k : Nat) : ComputableInPolyTime (choose k) Q (encOption P) := by
  let active := (CNF.computableInPolyTime_distinctVars N).comp (snd G C)
  exact findSome_poly (offer := offer k) ((catalogue_poly k).comp active) (offer_poly k)

theorem lookup_poly : ComputableInPolyTime (fun p : List Reply × Query => lookup p.1 p.2)
    (encPair S Q) O := by
  let inp := encPair S Q
  let values := fst S Q
  let row := snd inp A
  let query := (fst inp A).snd'
  have matched := findWithInput (test := fun (p : List Reply × Query) entry => entry.1 == p.2)
    values (beq row.fst' query)
  exact (snd Q O).comp (optionGetDWithInput matched (const ((([],[]) : Query), none)))

attribute [local irreducible] lookup in
private theorem readPhase_poly :
    ComputableInPolyTime (fun p : List Reply × List Query => GuardFactor.collect (p.2.map (lookup p.1)))
      (encPair S D) O := by
  let input := encPair S D
  have read := lookup_poly.comp ((fst input Q).fst'.prod (snd input Q))
  exact GuardFactor.collect_poly.comp
    (mapWithInput (f := fun (p : List Reply × List Query) q => lookup p.1 q) (snd S D) read)

attribute [local irreducible] Separator.somePhase GuardFactor.collect lookup in
theorem collectRows_poly : ComputableInPolyTime (fun p : List Reply × Menus => collectRows p.1 p.2)
    (encPair S M) O := by
  let input := encPair S M
  have read : ComputableInPolyTime
      (fun p : (List Reply × Menus) × List Query => GuardFactor.collect (p.2.map (lookup p.1.1)))
        (encPair input D) O :=
    readPhase_poly.comp ((fst input D).fst'.prod (snd input D))
  have scan := mapWithInput (f := fun (p : List Reply × Menus) (ps : List Query) =>
    GuardFactor.collect (ps.map (lookup p.1))) (snd S M) read
  exact Separator.somePhase_poly.comp scan

attribute [local irreducible] collectRows keys in
theorem evaluate_poly {answer : Query → Option Bool} (time : ComputableInPolyTime answer Q O) :
    ComputableInPolyTime (evaluate answer) M O :=
  collectRows_poly.comp ((((map ((id' (encIn := Q)).prod time)).comp keys_poly)).prod (id' (encIn := M)))

attribute [local irreducible] Conditioned.solve choose evaluate in
theorem solveFuel_poly (k cap fuel : Nat) : ComputableInPolyTime (solveFuel k cap fuel) Q O := by
  induction fuel with
  | zero => exact Conditioned.solve_poly k cap
  | succ fuel ih =>
    have next := (evaluate_poly ih).comp (snd K M)
    have recursive : ComputableInPolyTime (fun q : Query =>
        (choose k q).bind fun plan => evaluate (solveFuel k cap fuel) plan.2) Q O := by
      apply (optionElimWithInput (body := fun (_ : Query) (plan : Plan) => evaluate (solveFuel k cap fuel) plan.2)
        (choose_poly k) (const none) (next.comp (snd Q P))).of_enc_eq
      intro q
      cases choose k q <;> rfl
    apply (optionElimWithInput (body := fun (_ : Query) b => some b)
      (Conditioned.solve_poly k cap) recursive ((optionSome B).comp (snd Q B))).of_enc_eq
    intro q
    cases h : Conditioned.solve k cap q <;> simp only [solveFuel,h,Option.orElse_none,Option.orElse_some,Option.elim]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared