import ResidualAffineLocalBinaryInterface

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SourceBackdoor (Names)
open PhaseJoin
open CanonicalResidual.PinSummary.ExteriorScope
open GuardImplicationTable (Oracle)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection (clauseCheck clauseCheck_poly)

private abbrev N := encNat
private abbrev B := encBool
private abbrev V := encList N
private abbrev C := encCNF
private abbrev G := XORSAT.encoding
private abbrev M := encPair G C
private abbrev E := encOption G
private abbrev O := GuardImplicationTable.encOracle
private abbrev W := encList V
private abbrev L := encPair W C
private abbrev I := encPair M L
private abbrev R := BatchBinary.encRow
private abbrev S := encOption C
private abbrev T := encList S
private abbrev J := encPair V S
private abbrev Js := encList J

set_option maxHeartbeats 1600000
attribute [local irreducible] boundaryCNF direct complete directory build compile SharedScaffold.inspect

private theorem visible_ports_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => visiblePorts p.1 p.2) (encPair C V) V := by
  let env := fst (encPair C V) N
  let seen := (CNF.computableInPolyTime_vars N).comp env.fst'
  exact filterWithInput (test := fun (p : CNF Nat × Names) v => p.1.vars.contains v)
    (snd C V) (contains seen (snd (encPair C V) N))

theorem boundary_cnf_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => boundaryCNF p.1 p.2) (encPair C V) C := by
  let table := GuardImplicationTable.build_poly.comp (fst C V)
  let input := encPair O V
  let candidates := GuardPrivate.catalog_poly.comp (snd O V)
  let test := clauseCheck_poly.comp ((fst input R).fst'.prod (snd input R))
  have collect := filterWithInput (test := fun (p : Oracle × Names) r => clauseCheck p.1 r) candidates test
  exact (collect.comp (table.prod visible_ports_poly)).of_enc_eq (fun _ => by rw [boundaryCNF]; rfl)

theorem prepared_poly :
    ComputableInPolyTime (fun p : Mixed × Names => prepared p.1 p.2) (encPair M V) G :=
  (fst G C).comp (AffineFrameFeedback.enrich_poly.comp LocalRank.project_poly)

theorem direct_poly :
    ComputableInPolyTime (fun p : Mixed × Names => direct p.1 p.2) (encPair M V) S := by
  let P := encPair M V
  let data := fst P G
  let ready := AffineWidthTwo.replace_poly.comp prepared_poly
  let localCNF := listAppend' data.fst'.snd' (Cofactor.AffineHorn.asCNF_poly.comp (snd P G))
  let summarize := boundary_cnf_poly.comp (localCNF.prod data.snd')
  exact (optionMapWithInput (f := fun (p : Mixed × Names) e =>
    boundaryCNF (p.1.2 ++ AffineWidthTwo.asCNF e) p.2) ready summarize).of_enc_eq
      (fun p => by simp only [direct,Function.comp_apply])

private theorem directory_poly :
    ComputableInPolyTime (fun p : Mixed × Layout => directory p.1 p.2) I Js := by
  let args := fst I V
  let b := snd I V
  let names := (CNF.computableInPolyTime_distinctVars N).comp args.snd'.snd'
  let view := boundary_poly.comp (names.prod b)
  let localModel := piece_poly.comp (args.fst'.prod b)
  let report := direct_poly.comp (localModel.prod view)
  have prepared := mapWithInput
    (f := fun (p : Mixed × Layout) b => (b,localDirect p.1 p.2 b)) (snd M L).fst' (b.prod report)
  exact prepared.of_enc_eq (fun _ => by rw [directory])

private theorem complete_poly (k cap : Nat) :
    ComputableInPolyTime (fun p : (Mixed × Oracle × Names) × Report =>
      complete k cap p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair (encPair M (encPair O V)) J) S := by
  let H := encPair M (encPair O V)
  let a := fst H J
  let r := snd H J
  let view := boundary_poly.comp (a.snd'.snd'.prod r.fst')
  let localModel := piece_poly.comp (a.fst'.prod r.fst')
  let later := (SharedScaffold.inspect_poly k cap).comp
    (a.snd'.fst'.prod (localModel.prod view))
  let receipt := r.snd'
  let resume := (optionSome C).comp (snd (encPair H J) C)
  exact (optionElimWithInput (body := fun (_ : (Mixed × Oracle × Names) × Report) g => some g)
    receipt later resume).of_enc_eq (fun p => by
      unfold complete SharedScaffold.packet
      cases p.2.2 <;> simp only [Function.comp_apply,Option.elim_some,Option.elim_none,
        Option.orElse_some,Option.orElse_none])

theorem build_poly (k cap : Nat) :
    ComputableInPolyTime (fun p : Mixed × Layout => build k cap p.1 p.2) I T := by
  let K := encPair I Js
  let H := encPair M (encPair O V)
  let source := fst I Js
  let reports := snd I Js
  let all := allWithInput (test := fun (_ : (Mixed × Layout) × List Report) r => r.2.isSome)
    reports (optionIsSome ((snd K J).snd'))
  let immediate := (map (snd V S)).comp reports
  let ext := source.snd'.snd'
  let o := Table.build_poly.comp ext
  let names := (CNF.computableInPolyTime_distinctVars N).comp ext
  let shipment := (source.fst'.prod (o.prod names)).prod reports
  let run := (complete_poly k cap).comp ((fst (encPair H Js) J).fst'.prod (snd (encPair H Js) J))
  let fallback := mapWithInput (f := fun (p : (Mixed × Oracle × Names) × List Report) r =>
      complete k cap p.1.1 p.1.2.1 p.1.2.2 r) (snd H Js) run
  exact ((all.ite immediate (fallback.comp shipment)).comp (id'.prod directory_poly)).of_enc_eq
    (fun _ => by rw [build]; rfl)

theorem compile_poly (k cap : Nat) : ComputableInPolyTime (compile k cap) M S := by
  let thin := (computableInPolyTime_all_length_le 2).comp (snd G C)
  let live := XORSAT.computableInPolyTime_solve.comp (fst G C)
  let data := (id' (encIn := M)).prod layout_poly
  let finish := Context.finish_poly.comp ((snd M L).snd'.prod (build_poly k cap))
  exact (thin.ite (live.ite (finish.comp data) (const (some ([[]] : CNF Nat)))) (const none)).of_enc_eq
    (fun _ => by rw [compile]; rfl)

theorem attempt_poly (k cap : Nat) : ComputableInPolyTime (attempt k cap) M (encOption B) := by
  let read := bool_not.comp ((Table.build_poly.comp (snd M C)).fst')
  exact optionMapWithInput (f := fun (_ : Mixed) g => !(Table.build g).1) (compile_poly k cap) read

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.SharedScaffold.BinaryInterface
