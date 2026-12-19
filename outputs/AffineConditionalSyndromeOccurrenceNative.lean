import AffineConditionalSyndromeOccurrence
import AffineConditionalSyndromeClosureNative

namespace BooleanWitnessAlgebra.Conditional.Syndrome.Occurrence

open Cslib Cslib.Logic.PL Cslib.Complexity
open SpanQuotient (Mixed encMixed)
open Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams

private abbrev U := encUnary
private abbrev N := encNat
private abbrev W := encBits
private abbrev T := encBool
private abbrev S := encOptions
private abbrev B := encBlocks
private abbrev L := encPair N T
private abbrev C := encList L
private abbrev CI := encPair C U
private abbrev LI := encPair L U
private abbrev M := encPair U (encPair U L)
private abbrev O := encList M

private theorem rowMarks_poly : ComputableInPolyTime
    (fun p : Clause Nat × Nat => p.1.zipIdx.map fun l => (p.2, l.2, l.1)) CI O := by
  let tag := (fst CI LI).snd'
  let lit := snd CI LI
  exact mapWithInput (f := fun (p : Clause Nat × Nat) (l : Literal Nat × Nat) => (p.2,l.2,l.1))
    ((zipIdx L).comp (fst C U)) (tag.prod (lit.snd'.prod lit.fst'))

theorem marks_poly : ComputableInPolyTime marks encCNF O := by
  let body : ComputableInPolyTime (fun q : CNF Nat × (Clause Nat × Nat) =>
      q.2.1.zipIdx.map fun l : Literal Nat × Nat => (q.2.2,l.2,l.1)) (encPair encCNF CI) O :=
    rowMarks_poly.comp (snd encCNF CI)
  exact
  flatMapWithInput (f := fun (_ : CNF Nat) (p : Clause Nat × Nat) =>
    p.1.zipIdx.map (fun l : Literal Nat × Nat => (p.2,l.2,l.1))) (zipIdx C) body

private theorem names_poly : ComputableInPolyTime names encCNF (encList N) := by
  let xs := (map (fst N T)).comp ((flatten L).comp (id' (encIn := encCNF)))
  exact eraseDupsByWithInput (r := fun (_ : CNF Nat) a b => decide (a = b)) xs
    (decide_eq' (fst (encPair encCNF N) N).snd' (snd (encPair encCNF N) N))

private theorem variableSources_poly : ComputableInPolyTime variableSources encCNF
    (encList (encPair N (encList T))) :=
  (map (id'.prod (const (encOut := encList T) [false,true]))).comp names_poly

private theorem legal_poly : ComputableInPolyTime (fun q : Clause Nat × Bits => legal q.1 q.2)
    (encPair C W) T := by
  let q := fst (encPair C W) LI
  let lit := snd (encPair C W) LI
  let mask := bitsGetDWithInput q.snd' lit.snd' false
  exact anyWithInput (test := fun (a : Clause Nat × Bits) p => a.2.getD p.2 false == p.1.2)
    ((zipIdx L).comp (fst C W)) (beq mask lit.fst'.snd')

private theorem clauseEntry_poly :
    ComputableInPolyTime (fun p : Clause Nat × Nat => (p.2, patterns.filter (legal p.1)))
      CI (encPair U S) := by
  let q := fst CI W
  let v := snd CI W
  let filter := filterWithInput (test := fun (a : Clause Nat × Nat) m => legal a.1 m)
    (const (encOut := S) patterns) (legal_poly.comp (q.fst'.prod v))
  exact (snd C U).prod filter

private theorem clauseSources_poly : ComputableInPolyTime clauseSources encCNF
    (encList (encPair U S)) :=
  (map clauseEntry_poly).comp (zipIdx C)

set_option maxHeartbeats 750000 in
theorem paintBlocks_poly {β : Type} (K : Nat ↪ List Bool) (V : β ↪ List Bool)
    (key : Mark → Nat) (read : Mark → β → Bool)
    (keyPoly : ComputableInPolyTime key M K)
    (readPoly : ComputableInPolyTime (fun q : Mark × β => read q.1 q.2) (encPair M V) T) :
    ComputableInPolyTime
      (fun q : List Mark × List (Nat × List β) => paintBlocks q.1 key read q.2)
      (encPair O (encList (encPair K (encList V)))) B := by
  let R := encPair K (encList V)
  let F := encPair O (encList R)
  let D := encPair F R
  let I := encPair D V
  let outer := fst I M
  let mark := snd I M
  let tag := outer.fst'.snd'.fst'
  let payload := outer.snd'
  let test := decide_eq' (keyPoly.comp mark) tag
  let bit := readPoly.comp (mark.prod payload)
  let Args := (((List Mark × List (Nat × List β)) × (Nat × List β)) × β)
  have writeBit : ComputableInPolyTime (fun q : Args × Mark =>
      if key q.2 = q.1.1.2.1 then read q.2 q.1.2 else false) (encPair I M) T :=
    (test.ite bit (const false)).of_enc_eq (fun q => by
      simp only [Function.comp_apply, decide_eq_true_eq])
  let draw := mapWithInput
    (f := fun (q : Args) r =>
      if key r = q.1.2.1 then read r q.2 else false)
    (fst D V).fst'.fst' writeBit
  let word := listToBits.comp draw
  let options := mapWithInput
    (f := fun (q : (List Mark × List (Nat × List β)) × (Nat × List β)) v =>
      paint q.1.1 key read q.2.1 v) (snd F R).snd' word
  exact mapWithInput
    (f := fun (q : List Mark × List (Nat × List β)) s => s.2.map (paint q.1 key read s.1))
    (snd O (encList R)) options

attribute [local irreducible] marks variableSources clauseSources

theorem variableBlocks_poly : ComputableInPolyTime variableBlocks encCNF B :=
  (paintBlocks_poly N T (fun r => r.2.2.1) variableRead (snd U (encPair U L)).snd'.fst'
    (snd M T)).comp (marks_poly.prod variableSources_poly)

private theorem clauseBlocks_poly : ComputableInPolyTime clauseBlocks encCNF B :=
  (paintBlocks_poly U W Prod.fst clauseRead (fst U (encPair U L))
    (bitsGetDWithInput (snd M W) (fst M W).snd'.fst' false)).comp
    (marks_poly.prod clauseSources_poly)

private theorem target_poly : ComputableInPolyTime target encCNF W := by
  exact (bitsReplicate false).comp ((length_list M).comp marks_poly)

attribute [local irreducible] variableBlocks clauseBlocks target

theorem encode_poly : ComputableInPolyTime encode encCNF encMixed := by
  let inputs := listAppend' variableBlocks_poly clauseBlocks_poly
  let zero := target_poly.comp (fst encCNF S)
  let pair := (snd encCNF S).prod (cons' zero (const []))
  let all := mapWithInput (f := fun (f : CNF Nat) b => (b,[target f])) inputs pair
  exact target_poly.prod (all.prod (const (encOut := B) []))

def prepared (f : CNF Nat) : Mixed := encode (Barrier.prepare f)

theorem prepared_exact (f : CNF Nat) : PairClosure.HasSum (prepared f) ↔ f ∈ ThreeSAT :=
  (encode_exact _ (fun c hc => (Barrier.prepare_valid f c hc).2)).trans (Barrier.prepare_exact f)

theorem prepared_poly : ComputableInPolyTime prepared encCNF encMixed := by
  have format : ComputableInPolyTime Barrier.prepare encCNF encCNF :=
    CanonicalResidual.PhaseJoin.AffinePropagationBarrier.admissible_poly.ite id'
      (const ([[(0,true)],[(0,false)]] : CNF Nat))
  exact encode_poly.comp format

def probe (f : CNF Nat) : Option Bool := PairClosure.automatic (prepared f)

def probeCap (cap : Nat) (f : CNF Nat) : Option Bool := PairClosure.solve cap (prepared f)

theorem probe_exact {f : CNF Nat} {b : Bool} (found : probe f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (PairClosure.automatic_exact found).trans (prepared_exact f)

theorem probeCap_exact {f : CNF Nat} {cap : Nat} {b : Bool} (found : probeCap cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (PairClosure.solve_exact found).trans (prepared_exact f)

theorem probe_poly : ComputableInPolyTime probe encCNF (encOption T) :=
  PairClosure.automatic_poly.comp prepared_poly

theorem probeCap_poly : ComputableInPolyTime (fun q : Nat × CNF Nat => probeCap q.1 q.2)
    (encPair U encCNF) (encOption T) :=
  PairClosure.solve_poly.comp ((fst U encCNF).prod (prepared_poly.comp (snd U encCNF)))

def PacketSAT : Set Mixed := {q | PairClosure.HasSum q}

theorem packet_hard : NPHard encMixed PacketSAT :=
  ThreeSAT_npHard.trans ⟨prepared,prepared_poly,fun f => (prepared_exact f).symm⟩

theorem P_eq_NP_if_probe_total (total : ∀ f, ∃ b, probe f = some b)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (fun f => (probe f).getD false)
    (optionGetDWithInput probe_poly (const false)) _ enc
  intro f
  obtain ⟨b,out⟩ := total f
  simpa only [out, Option.getD_some] using (probe_exact out)

end BooleanWitnessAlgebra.Conditional.Syndrome.Occurrence
