import ResidualImplicationSyndromeLeafHistoryComponents

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Components

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)

set_option maxHeartbeats 3400000
set_option maxRecDepth 15000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev Ss := encList S
private abbrev M := encPair B R
private abbrev O := encOption M
private abbrev Os := encList O
private abbrev OB := encOption B
private abbrev J := encPair S Ns
private abbrev W := encPair J Ns
private abbrev F := encPair W S
private abbrev D := encPair Ss Ss
private abbrev I := encPair D S

private theorem boundary_poly :
    ComputableInPolyTime (fun p : Query × Names => boundary p.1 p.2) J Ns := by
  let own := (AutarkyProfile.dedup_poly N).comp (SharedFrame.names_poly.comp (fst S Ns))
  exact filterWithInput (test := fun (p : Query × Names) v => p.2.contains v)
    own (contains (fst J N).snd' (snd J N))

private theorem rejects_poly : ComputableInPolyTime rejects O B := by
  refine (optionElimWithInput (body := fun (_ : Status) (m : Message) => !m.1)
    (id' (encIn := O)) (const false) (bool_not.comp (snd O M).fst')).of_enc_eq ?_
  intro s
  cases s <;> rfl

private theorem units_poly : ComputableInPolyTime units O R :=
  optionGetDWithInput (optionMapWithInput (f := fun (_ : Status) (m : Message) => m.2)
    (id' (encIn := O)) (snd O M).snd') (const [])

theorem combine_poly : ComputableInPolyTime combine Os O := by
  let bad := anyWithInput (test := fun (_ : List Status) o => rejects o)
    (id' (encIn := Os)) (rejects_poly.comp (snd Os O))
  let pending := contains (id' (encIn := Os)) (const (encOut := O) none)
  let pins := flatMapWithInput (f := fun (_ : List Status) s => units s)
    (id' (encIn := Os)) (units_poly.comp (snd Os O))
  let live := (optionSome M).comp ((const (encOut := B) true).prod pins)
  exact bad.ite' (const (some (false,[]))) (pending.ite' (const none) live)

private theorem reportPart_poly (k : Nat) :
    ComputableInPolyTime (fun p : (Job × Names) × Query =>
      reportPart k p.1.1.2 p.1.2 p.2) F O := by
  let args := fst W S
  let q := snd W S
  let live := boundary_poly.comp (q.prod args.fst'.snd')
  let prev := boundary_poly.comp (q.prod args.snd')
  exact (History.recover_poly k).comp ((q.prod live).prod prev)

theorem gather_poly (k : Nat) :
    ComputableInPolyTime (fun p : Job × Names => gather k p.1.1 p.1.2 p.2) W Os :=
  mapWithInput (f := fun (p : Job × Names) q => reportPart k p.1.2 p.2 q)
    (Partition.layout_poly.comp (fst J Ns).fst') (reportPart_poly k)

theorem factor_poly (k : Nat) :
    ComputableInPolyTime (fun p : Job × Names => factor k p.1.1 p.1.2 p.2) W O :=
  combine_poly.comp (gather_poly k)

theorem reply_poly (k : Nat) :
    ComputableInPolyTime (fun p : (List Query × List Query) × Query =>
      reply k p.1.1 p.1.2 p.2) I O := by
  let lists := fst D S
  let q := snd D S
  let live := Batch.port_poly.comp (lists.snd'.prod q)
  let prev := Batch.port_poly.comp (lists.fst'.prod q)
  exact (factor_poly k).comp ((q.prod live).prod prev)

theorem repair_poly (k : Nat) :
    ComputableInPolyTime (fun p : List Query × List Query => repair k p.1 p.2) D S := by
  let choices := (AutarkyProfile.dedup_poly S).comp (snd Ss Ss)
  let offer := (snd D S).prod (reply_poly k)
  exact Batch.pack_poly.comp
    (mapWithInput (f := fun (p : List Query × List Query) q => Batch.summarize (q,reply k p.1 p.2 q))
      choices (Batch.summarize_poly.comp offer))

theorem finishPrior_poly (k : Nat) :
    ComputableInPolyTime (fun p : List Query × List Query => finishPrior k p.1 p.2) D OB := by
  let immediate := (Batch.finish_poly k).comp (Batch.pack_poly.comp (snd Ss Ss))
  let backup := (Batch.finish_poly k).comp (History.repair_poly k)
  refine (optionElimWithInput (body := fun (_ : List Query × List Query) (b : Bool) => some b)
    immediate backup ((optionSome B).comp (snd D B))).of_enc_eq ?_
  intro p
  unfold finishPrior
  simp only [Function.comp_apply]
  cases Batch.finish k (Partition.pack p.2) <;> rfl

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Ss OB := by
  let prepare := (id' (encIn := Ss)).prod (History.first_poly k)
  let backup := (Batch.finish_poly k).comp (repair_poly k)
  let run := optionElimWithInput (body := fun (_ : List Query × List Query) (b : Bool) => some b)
    (finishPrior_poly k) backup ((optionSome B).comp (snd D B))
  refine (run.comp prepare).of_enc_eq ?_
  intro qs
  unfold solve
  simp only [Function.comp_apply]
  cases finishPrior k qs (History.first k qs) <;> rfl

theorem solveRaw_poly (k : Nat) : ComputableInPolyTime (solveRaw k) Cs OB :=
  (solve_poly k).comp (map extract_poly)

theorem solveWith_poly (k : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × List (CNF Nat) => solveWith k p.1 p.2) (encPair C Cs) OB :=
  (Batch.sameRows_poly.comp ((fst C Cs).prod ((flatten R).comp (snd C Cs)))).ite'
    ((solveRaw_poly k).comp (snd C Cs)) (const none)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Components
