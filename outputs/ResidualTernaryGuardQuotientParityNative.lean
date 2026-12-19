import ResidualTernaryGuardQuotientParity

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.QuotientParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.SemanticSupport
open PhaseJoin.AffineRows (encSystem)

private abbrev F := encCNF
private abbrev V := encList encNat
private abbrev E := encSystem
private abbrev C := BatchBinary.encRow
private abbrev L := encPair (encPair F V) encBank
private abbrev P := encPair L (encPair F E)
private abbrev I := encPair encState F
private abbrev O := encOption encBool

theorem recovered_poly : ComputableInPolyTime (fun p : Form × Form => recovered p.1 p.2) (encPair F F) E :=
  ParityCatalog.extract_poly.comp (BinaryQuotient.prepare_poly.comp (listAppend' (fst F F) (snd F F)))

theorem plan_poly : ComputableInPolyTime (fun p : State × Form => plan p.1 p.2) I P := by
  let f := snd encState F
  exact (Learning.plan_poly.comp (fst encState F)).prod (f.prod (ParityCatalog.extract_poly.comp f))

theorem equations_poly :
    ComputableInPolyTime (fun p : (Plan × Form) × Form => equations p.1.1 p.1.2 p.2)
      (encPair (encPair P F) F) E := by
  let data := fst (encPair P F) F
  let layout := data.fst'.fst'.fst'.snd'
  let stored := data.fst'.snd'.snd'
  let gained := recovered_poly.comp (data.fst'.snd'.fst'.prod data.snd')
  exact AffineExchange.extend_poly.comp ((layout.prod (listAppend' stored gained)).prod (snd (encPair P F) F))

set_option maxHeartbeats 1200000 in
theorem step_poly : ComputableInPolyTime (fun p : Plan × Form => step p.1 p.2) (encPair P F) F := by
  let par := fst P F
  let update := Learning.cycle_poly.comp (par.fst'.prod (snd P F))
  let data := fst (encPair P F) F
  let bins := data.fst'.fst'.fst'.fst'
  let query := bins.prod ((snd (encPair P F) F).prod equations_poly)
  have run := AffineExchange.exchange_poly.comp' (encMid := encPair F (encPair F E)) query
  exact (run.comp' (encMid := encPair (encPair P F) F) (id'.prod update)).of_enc_eq (fun _ => rfl)

theorem close_poly : ComputableInPolyTime (fun p : State × Form => close p.1 p.2) I F := by
  let s := fst encState F
  let pool := plan_poly.fst'.fst'.fst'
  exact iterateWith (par := fun p : State × Form => plan p.1 p.2) (step := step)
    plan_poly ((length_list C).comp pool) (Learning.initial_poly.comp s) step_poly pool.polyBounded_length
    (fun p i _ => length_encList_sublist C (rounds_bounded p.1 p.2 i))

set_option maxHeartbeats 1200000 in
theorem state_poly : ComputableInPolyTime state F encState := by
  let input := prepare_poly.prod BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize_poly
  let bank := (fst encState F).snd'
  exact ((close_poly.prod bank).comp' (encMid := I) input).of_enc_eq (fun _ => rfl)

theorem attempt_poly : ComputableInPolyTime attempt F O :=
  (Learning.finish_poly.comp' (encMid := encState) state_poly).of_enc_eq (fun _ => rfl)

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) F O := by
  have code := optionElimWithInput (body := fun (_ : Form) b => some b) attempt_poly
    (AffineExchange.decideCNF_poly k cap) ((optionSome encBool).comp (snd F encBool))
  exact code.of_enc_eq fun f => by cases h : attempt f <;> simp [decideCNF,h]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.QuotientParity
