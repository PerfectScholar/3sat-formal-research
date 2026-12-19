import ResidualBinaryTorsoPairSearch

/-! Try a directly recognized covering pair on the whole residual and on
its closed components, enlarging the earlier scheduled-pair entry. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.ComponentSearch

open Cslib.Logic.PL Cslib.Complexity
open _root_.CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components
  (Piece pieces pieces_exact pieces_poly)
open CanonicalResidual.ProjectionWidth.HullSplit (meet)

set_option maxHeartbeats 1550000

def pieceAnswer (f : CNF Nat) : Option Bool :=
  (attempt f).orElse (fun _ => CoveringPhases.solve f)

theorem piece_answer_sound {f : CNF Nat} {b : Bool} (out : pieceAnswer f = some b) :
    b = true ↔ f.Satisfiable := by
  cases result : attempt f with
  | none =>
    exact CoveringPhases.solve_sound (by simpa only [pieceAnswer,result,Option.orElse_none] using out)
  | some a =>
    have eq : a = b := by simpa only [pieceAnswer,result,Option.orElse_some,Option.some.injEq] using out
    exact eq ▸ attempt_sound result

theorem piece_answer_retains {f : CNF Nat} {b : Bool} (old : CoveringPhases.solve f = some b) :
    pieceAnswer f = some b := by
  cases result : attempt f with
  | none => simpa only [pieceAnswer,result,Option.orElse_none] using old
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr ((attempt_sound result).trans (CoveringPhases.solve_sound old).symm)
    simp only [pieceAnswer,result,Option.orElse_some,eq]

def replies (ps : List Piece) : List (Option Bool) := ps.map fun p => pieceAnswer p.2

private theorem meet_sound {f : CNF Nat} (noEmpty : [] ∉ f) {b : Bool}
    (out : meet (replies (pieces f)) = some b) : b = true ↔ f.Satisfiable := by
  unfold meet at out
  split at out
  · rename_i denied
    obtain rfl := Option.some.inj out
    obtain ⟨p,hp,failed⟩ := List.mem_map.mp (List.contains_iff_mem.mp denied)
    constructor
    · intro impossible
      cases impossible
    · intro model
      exact Bool.noConfusion ((piece_answer_sound failed).mpr ((pieces_exact noEmpty).mp model p hp))
  · split at out
    · rename_i everyone
      obtain rfl := Option.some.inj out
      refine ⟨fun _ => (pieces_exact noEmpty).mpr ?_,fun _ => rfl⟩
      intro p hp
      exact (piece_answer_sound (beq_iff_eq.mp (List.all_eq_true.mp everyone _ (List.mem_map_of_mem hp)))).mp rfl
    · contradiction

private theorem meet_retains (ps : List Piece) {b : Bool}
    (old : meet (CoveringPhases.Components.localAnswers ps) = some b) :
    meet (replies ps) = some b := by
  unfold meet at old
  split at old
  · rename_i denied
    obtain rfl := Option.some.inj old
    obtain ⟨p,hp,failed⟩ := List.mem_map.mp (List.contains_iff_mem.mp denied)
    have new : (replies ps).contains (some false) = true :=
      List.contains_iff_mem.mpr (List.mem_map.mpr ⟨p,hp,piece_answer_retains failed⟩)
    rw [meet,ite_eq_left new]
  · split at old
    · rename_i everyone
      obtain rfl := Option.some.inj old
      have each : (replies ps).all (· == some true) = true := by
        apply List.all_eq_true.mpr
        intro r used
        obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
        have previous := beq_iff_eq.mp (List.all_eq_true.mp everyone _ (List.mem_map_of_mem hp))
        exact beq_iff_eq.mpr (piece_answer_retains previous)
      have none : (replies ps).contains (some false) ≠ true := by
        intro found
        have contradiction := List.all_eq_true.mp each _ (List.contains_iff_mem.mp found)
        simp at contradiction
      rw [meet,ite_eq_right none,ite_eq_left each]
    · contradiction

def finish (p : CNF Nat × List Piece) : Option Bool :=
  if p.2.length ≤ 1 then CoveringPhases.solve p.1 else
    (meet (replies p.2)).orElse (fun _ => CoveringPhases.solve p.1)

def solve (f : CNF Nat) : Option Bool :=
  if f.contains [] then some false else
    (attempt f).orElse (fun _ => finish (f,pieces f))

theorem solve_sound {f : CNF Nat} {b : Bool} (out : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold solve at out
  split at out
  · rename_i empty
    obtain rfl := Option.some.inj out
    refine ⟨fun h => (Bool.false_ne_true h).elim,?_⟩
    rintro ⟨a,model⟩
    exact Bool.noConfusion ((CNF.eval_eq_true_iff ..).mp model [] (List.contains_iff_mem.mp empty))
  · rename_i empty
    cases early : attempt f with
    | some a =>
      exact attempt_sound (early.trans (by simpa only [early,Option.orElse_some] using out))
    | none =>
      rw [early,Option.orElse_none,finish] at out
      split at out
      · exact CoveringPhases.solve_sound out
      · cases later : meet (replies (pieces f)) with
        | none =>
          exact CoveringPhases.solve_sound (by simpa only [later,Option.orElse_none] using out)
        | some a =>
          exact meet_sound (fun h => empty (List.contains_iff_mem.mpr h))
            (later.trans (by simpa only [later,Option.orElse_some] using out))

theorem solve_retains {f : CNF Nat} {b : Bool} (old : CoveringPhases.Components.solve f = some b) :
    solve f = some b := by
  cases new : solve f with
  | some a =>
    have eq : a = b := Bool.eq_iff_iff.mpr ((solve_sound new).trans (CoveringPhases.Components.solve_sound old).symm)
    exact congrArg some eq
  | none =>
    exfalso
    by_cases empty : f.contains [] = true
    · rw [solve,ite_eq_left empty] at new
      cases new
    · rw [solve,ite_eq_right empty] at new
      cases early : attempt f with
      | some a => simp only [early,Option.orElse_some,reduceCtorEq] at new
      | none =>
        rw [early,Option.orElse_none,finish] at new
        rw [CoveringPhases.Components.solve,ite_eq_right empty,CoveringPhases.Components.finish] at old
        by_cases small : (pieces f).length ≤ 1
        · rw [ite_eq_left small] at new old
          rw [new] at old
          cases old
        · rw [ite_eq_right small] at new old
          cases prev : meet (CoveringPhases.Components.localAnswers (pieces f)) with
          | some a =>
            have hit := meet_retains (pieces f) prev
            simp only [hit,Option.orElse_some,reduceCtorEq] at new
          | none =>
            rw [prev,Option.orElse_none] at old
            cases now : meet (replies (pieces f)) <;> simp only [now,Option.orElse_none,Option.orElse_some,old,reduceCtorEq] at new

theorem solve_of_whole_cover {f : CNF Nat} (width : WidthThree f) (covers : ∃ p,Covers f p) :
    ∃ b : Bool,solve f = some b := by
  by_cases empty : f.contains [] = true
  · exact ⟨false,by rw [solve,ite_eq_left empty]⟩
  · obtain ⟨b,hit⟩ := attempt_of_cover width covers
    exact ⟨b,by rw [solve,ite_eq_right empty,hit,Option.orElse_some]⟩

theorem solve_of_component_covers {f : CNF Nat} (width : WidthThree f) (many : 1 < (pieces f).length)
    (covers : ∀ p ∈ pieces f,∃ border,Covers p.2 border) :
    ∃ b : Bool,solve f = some b := by
  by_cases empty : f.contains [] = true
  · exact ⟨false,by rw [solve,ite_eq_left empty]⟩
  · rw [solve,ite_eq_right empty]
    cases first : attempt f with
    | some b => exact ⟨b,rfl⟩
    | none =>
      rw [Option.orElse_none,finish,ite_eq_right (Nat.not_le_of_gt many)]
      unfold meet
      split
      · exact ⟨false,rfl⟩
      · rename_i all
        have yes : (replies (pieces f)).all (· == some true) = true := by
          apply List.all_eq_true.mpr
          intro r received
          obtain ⟨p,seen,rfl⟩ := List.mem_map.mp received
          have smaller : WidthThree p.2 := by
            obtain ⟨names,_,rfl⟩ := List.mem_map.mp seen
            exact fun r hr => width r (TwoTerminal.mem_local.mp hr).1
          obtain ⟨b,hit⟩ := attempt_of_cover smaller (covers p seen)
          cases b
          · have denied : some false ∈ replies (pieces f) :=
              List.mem_map.mpr ⟨p,seen,by simp only [pieceAnswer,hit,Option.orElse_some]⟩
            exact (all (List.contains_iff_mem.mpr denied)).elim
          · simp only [pieceAnswer,hit,Option.orElse_some,beq_self_eq_true]
        exact ⟨true,by rw [ite_eq_left yes]; rfl⟩

section Native

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev C := encCNF
private abbrev B := encBool
private abbrev O := encOption B
private abbrev R := BatchBinary.encRow
private abbrev L := encPair (encList encNat) C
private abbrev G := encList L
private abbrev E := encPair C G
private abbrev T := encList O

attribute [local irreducible] attempt CoveringPhases.solve ComputableInPolyTime in
theorem piece_answer_poly : ComputableInPolyTime pieceAnswer C O :=
  (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly CoveringPhases.solve_poly
    ((optionSome B).comp (snd C B))).of_enc_eq (fun f => by unfold pieceAnswer; cases attempt f <;> rfl)

attribute [local irreducible] pieceAnswer ComputableInPolyTime encList encPair in
theorem replies_poly : ComputableInPolyTime replies G T :=
  map (piece_answer_poly.comp (snd (encList encNat) C))

private theorem meet_poly : ComputableInPolyTime meet T O := by
  have no := contains (id' (encIn := T)) (const (some false))
  have all := allWithInput (test := fun (_ : List (Option Bool)) r => r == some true) id'
    (beq (snd T O) (const (some true)))
  exact no.ite (const (some false)) (all.ite (const (some true)) (const none))

attribute [local irreducible] CoveringPhases.solve replies meet ComputableInPolyTime encList encPair in
theorem finish_poly : ComputableInPolyTime finish E O := by
  let groups := snd C G
  have small := unary_le' ((length_list L).comp groups) (const 1)
  have old := CoveringPhases.solve_poly.comp (fst C G)
  have joined := meet_poly.comp (replies_poly.comp groups)
  have merged := optionElimWithInput (body := fun (_ : CNF Nat × List Piece) b => some b) joined old
    ((optionSome B).comp (snd E B))
  exact (small.ite old merged).of_enc_eq (fun p => by
    unfold finish
    dsimp only [Function.comp_apply]
    by_cases h : p.2.length ≤ 1
    · simp [h]
    · simp only [h,ite_false,decide_false,Bool.false_eq_true]
      cases meet (replies p.2) <;> rfl)

attribute [local irreducible] finish pieces attempt ComputableInPolyTime encList encPair in
theorem solve_poly : ComputableInPolyTime solve C O := by
  have empty := contains (id' (encIn := C)) (const (encOut := R) ([] : Clause Nat))
  have later := finish_poly.comp (id'.prod pieces_poly)
  have selective := optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly later
    ((optionSome B).comp (snd C B))
  exact (empty.ite (const (some false)) selective).of_enc_eq (fun f => by
    unfold solve
    cases f.contains [] <;> cases attempt f <;> rfl)

end Native

-- Separate connected four-edge paths require different pairs of nonadjacent pivots.
#eval [path 4,path 4 ++ (path 4).relabel (· + 20),path 5].map fun f =>
  (CoveringPhases.Components.solve f,solve f)

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.ComponentSearch

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Padding (Gadget)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces)

local notation "searchLocal" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.ComponentSearch.solve
local notation "searchLocalSound" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.ComponentSearch.solve_sound
local notation "searchLocalRetains" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.ComponentSearch.solve_retains
local notation "searchLocalPoly" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.ComponentSearch.solve_poly
local notation "wholeCover" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.ComponentSearch.solve_of_whole_cover
local notation "eachCover" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.ComponentSearch.solve_of_component_covers
local notation "coversTernaries" =>
  CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.Covers

def withPairSearch (g : Gadget) (f : CNF Nat) : Option Bool :=
  (hardCoveringResult g f).orElse (fun _ => searchLocal (directHardResidual g f))

theorem pair_search_sound {g : Gadget} {f : CNF Nat} {b : Bool}
    (out : withPairSearch g f = some b) : b = true ↔ f ∈ EUThreeSAT := by
  cases prior : hardCoveringResult g f with
  | some c =>
    have same : c = b := by simpa only [withPairSearch,prior,Option.orElse_some,Option.some.injEq] using out
    exact same ▸ hard_covering_result_exact prior
  | none =>
    have solved : searchLocal (directHardResidual g f) = some b := by
      simpa only [withPairSearch,prior,Option.orElse_none] using out
    exact (searchLocalSound solved).trans (hard_table_exact g f)

theorem pair_search_retains {g : Gadget} {f : CNF Nat} {b : Bool}
    (old : withPhaseCover g f = some b) : withPairSearch g f = some b := by
  cases prior : hardCoveringResult g f with
  | some c => simpa only [withPhaseCover,withPairSearch,prior,Option.orElse_some] using old
  | none =>
    have known := searchLocalRetains (by simpa only [withPhaseCover,prior,Option.orElse_none] using old)
    simpa only [withPairSearch,prior,Option.orElse_none] using known

attribute [local irreducible] hardCoveringResult directHardResidual ComputableInPolyTime in
theorem pair_search_poly (g : Gadget) :
    ComputableInPolyTime (withPairSearch g) encCNF (encOption encBool) := by
  have fallback := ComputableInPolyTime.comp searchLocalPoly (hard_table_poly g)
  have run := optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (hard_covering_result_poly g) fallback ((optionSome encBool).comp (snd encCNF encBool))
  exact run.of_enc_eq (fun f => by unfold withPairSearch; cases hardCoveringResult g f <;> rfl)

theorem P_eq_NP_of_covered_unscheduled_pairs (g : Gadget)
    (covers : ∀ f,hardCoveringResult g f = none →
      (∃ p,coversTernaries (directHardResidual g f) p) ∨
        (1 < (pieces (directHardResidual g f)).length ∧
          ∀ r ∈ pieces (directHardResidual g f),∃ p,coversTernaries r.2 p))
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  let ask (r : CNF Nat) : Bool := (searchLocal r).getD false
  have cost : ComputableInPolyTime ask encCNF encBool :=
    optionGetDWithInput searchLocalPoly (const false)
  apply P_eq_NP_of_unresolved_table_solver g ask cost _ enc
  intro f prior
  have decided : ∃ b,searchLocal (directHardResidual g f) = some b := by
    rcases covers f prior with both | ⟨many,each⟩
    · exact wholeCover (actual_direct_width g f) both
    · exact eachCover (actual_direct_width g f) many each
  obtain ⟨b,hit⟩ := decided
  simpa only [ask,hit,Option.getD_some] using searchLocalSound hit

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.DetachImage.ActualCoverage
