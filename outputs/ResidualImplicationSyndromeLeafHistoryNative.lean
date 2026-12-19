import ResidualImplicationSyndromeLeafHistory
import ResidualProbeSharedSeedPairCoverEliminateBlockOrderNative

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineClauseVolume (Query)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev C := encCNF
private abbrev Cs := encList C
private abbrev G := XORSAT.encoding
private abbrev S := encPair G C
private abbrev Ss := encList S
private abbrev M := encPair B R
private abbrev M2 := encPair M M
private abbrev O := encOption M
private abbrev OB := encOption B
private abbrev BB := encPair B B
private abbrev J := encPair S Ns
private abbrev T := encPair J N
private abbrev D := encPair Ss Ss
private abbrev I := encPair D S
private abbrev JH := encPair J Ns
private abbrev Join := encPair Ns M2
private abbrev E := encPair S O
private abbrev Es := encList E

private theorem pin_poly (b : Bool) :
    ComputableInPolyTime (fun p : Query × Nat => pin p.1 p.2 b) (encPair S N) S := by
  let lit := (snd S N).prod (const (encOut := B) b)
  exact Ground.rewrite_poly.comp ((fst S N).prod (cons' lit (const (encOut := R) [])))

private theorem scalar_poly :
    ComputableInPolyTime (fun p : Nat × (Bool × Bool) => scalar p.1 p.2) (encPair N BB) M := by
  let bits := snd N BB
  let v := fst N BB
  let unit := (const (encOut := B) true).prod
    (cons' (v.prod bits.snd') (const (encOut := R) []))
  exact ((beq bits.fst' bits.snd').ite'
    (bits.fst'.prod (const (encOut := R) [])) unit).of_enc_eq
    (fun p => by rcases p with ⟨v,l,h⟩; cases l <;> cases h <;> rfl)

private theorem allowed_poly (b : Bool) :
    ComputableInPolyTime (fun m : Message => allowed m b) M B := by
  let yes := allWithInput (test := fun (_ : Message) l => b == l.2)
    (snd B R) (beq (const (encOut := B) b) (snd M L).snd')
  exact bool_and' (fst B R) yes

theorem join_poly : ComputableInPolyTime (fun p : Names × (Message × Message) =>
    join p.1 p.2.1 p.2.2) Join M := by
  let sides := snd Ns M2
  let lo := sides.fst'
  let hi := sides.snd'
  let ns := fst Ns M2
  let v := listGetDWithInput ns (const (encOut := U) 0) 0
  let bit (b : Bool) := bool_or' ((allowed_poly b).comp lo) ((allowed_poly b).comp hi)
  let empty := (bool_or' lo.fst' hi.fst').prod (const (encOut := R) [])
  have unary : ComputableInPolyTime
      (fun p : Names × (Message × Message) => joinAt (p.1.headD 0) p.2.1 p.2.2) Join M :=
    (scalar_poly.comp (v.prod ((bit false).prod (bit true)))).of_enc_eq
      (fun p => by rcases p with ⟨xs,sides⟩; cases xs <;> rfl)
  exact ((listIsEmpty (encA := N) (encL := Ns)).comp ns).ite' empty unary

private theorem trialBranch_poly (k : Nat) (b : Bool) :
    ComputableInPolyTime (fun p : Job × Nat => report k (pin p.1.1 p.2 b) p.1.2) T O := by
  let job := fst J N
  let pinned := (pin_poly b).comp (job.fst'.prod (snd J N))
  exact (report_poly k).comp (pinned.prod job.snd')

theorem trial_poly (k : Nat) :
    ComputableInPolyTime (fun p : Job × Nat => trial k p.1.1 p.1.2 p.2) T O := by
  let low := trialBranch_poly k false
  let high := (trialBranch_poly k true).comp (fst T M)
  let Y := encPair T M
  let w := fst Y M
  let reg := w.fst'.fst'.snd'
  let assemble := join_poly.comp (reg.prod (w.snd'.prod (snd Y M)))
  let result := optionMapWithInput (f := fun (p : (Job × Nat) × Message) h => join p.1.1.2 p.2 h)
    high assemble
  let validate := unary_le' ((length_list N).comp (fst J N).snd') (const (encOut := U) 1)
  refine (validate.ite' (optionElimWithInput (body := fun (p : Job × Nat) l =>
    (report k (pin p.1.1 p.2 true) p.1.2).map fun h => join p.1.2 l h)
    low (const none) result) (const none)).of_enc_eq ?_
  intro p
  unfold trial
  simp only [Function.comp_apply]
  by_cases thin : p.1.2.length ≤ 1
  · simp only [ite_eq_left thin,decide_eq_true thin,ite_true]
    cases report k (pin p.1.1 p.2 false) p.1.2 <;> rfl
  · simp [thin]

private theorem retired_poly :
    ComputableInPolyTime (fun p : Job × Names => retired p.2 p.1.2) JH Ns := by
  let blocked := contains (fst JH N).fst'.snd' (snd JH N)
  exact filterWithInput (test := fun (p : Job × Names) v => !p.1.2.contains v)
    (snd J Ns) (bool_not.comp blocked)

theorem recover_poly (k : Nat) :
    ComputableInPolyTime (fun p : Job × Names => recover k p.1.1 p.1.2 p.2) JH O := by
  let immediate := (report_poly k).comp (fst J Ns)
  let w := fst JH N
  let offerEach := (trial_poly k).comp (w.fst'.prod (snd JH N))
  let scan := findSome_poly (offer := fun (p : Job × Names) v => trial k p.1.1 p.1.2 v) retired_poly offerEach
  refine (optionElimWithInput (body := fun (_ : Job × Names) (m : Message) => some m)
    immediate scan ((optionSome M).comp (snd JH M))).of_enc_eq ?_
  intro p
  unfold recover
  simp only [Function.comp_apply]
  cases report k p.1.1 p.1.2 <;> rfl

theorem first_poly (k : Nat) : ComputableInPolyTime (first k) Ss Ss :=
  (map Batch.summarize_poly).comp (Batch.survey_poly k)

theorem reply_poly (k : Nat) :
    ComputableInPolyTime (fun p : (List Query × List Query) × Query =>
      reply k p.1.1 p.1.2 p.2) I O := by
  let lists := fst D S
  let q := snd D S
  let live := Batch.port_poly.comp (lists.snd'.prod q)
  let prev := Batch.port_poly.comp (lists.fst'.prod q)
  exact (recover_poly k).comp ((q.prod live).prod prev)

theorem repair_poly (k : Nat) :
    ComputableInPolyTime (fun p : List Query × List Query => repair k p.1 p.2) D S := by
  let choices := (AutarkyProfile.dedup_poly S).comp (snd Ss Ss)
  let offer := (snd D S).prod (reply_poly k)
  exact Batch.pack_poly.comp
    (mapWithInput (f := fun (p : List Query × List Query) q => Batch.summarize (q,reply k p.1 p.2 q))
      choices (Batch.summarize_poly.comp offer))

theorem solve_poly (k : Nat) : ComputableInPolyTime (solve k) Ss OB := by
  let begin_ := (id' (encIn := Ss)).prod (first_poly k)
  let immediate := (Batch.finish_poly k).comp (Batch.pack_poly.comp (snd Ss Ss))
  let last := (Batch.finish_poly k).comp (repair_poly k)
  let done := optionElimWithInput (body := fun (_ : List Query × List Query) (b : Bool) => some b)
    immediate last ((optionSome B).comp (snd D B))
  refine (done.comp begin_).of_enc_eq ?_
  intro qs
  unfold solve
  simp only [Function.comp_apply]
  cases Batch.finish k (Partition.pack (first k qs)) <;> rfl

theorem solveRaw_poly (k : Nat) : ComputableInPolyTime (solveRaw k) Cs OB :=
  (solve_poly k).comp (map extract_poly)

theorem solveWith_poly (k : Nat) : ComputableInPolyTime
    (fun p : CNF Nat × List (CNF Nat) => solveWith k p.1 p.2) (encPair C Cs) OB :=
  (Batch.sameRows_poly.comp ((fst C Cs).prod ((flatten R).comp (snd C Cs)))).ite'
    ((solveRaw_poly k).comp (snd C Cs)) (const none)

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History
