import ResidualWidePairCapacity
import ResidualWidePairSupportNative
import ResidualSemanticSupportChoiceMatchingCapacityNative
import ResidualPhaseChoiceMatchingRelaxationNative

namespace CanonicalResidual.WidePairSupport.Capacity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ProjectionWidth
open TwoWideBinaryClosure.Cached (Family Lit)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev B := encBool
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encList R
private abbrev V := encPair encUnary L
private abbrev Vs := encList V
private abbrev Ds := encList (encPair R encUnary)
private abbrev T := encList (encPair V V)
private abbrev G := encList (encPair L L)
private abbrev S := encPair Ds T
private abbrev W := encPair C G
private abbrev Ctx := encPair C R
private abbrev P := encPair B (encPair Ctx G)
private abbrev OB := encOption B

theorem liveRows_poly : ComputableInPolyTime (fun p : CNF Nat × Family => liveRows p.1 p.2) W C := by
  let X := encPair W R
  let q := fst X L
  let l := snd X L
  let self := contains q.fst'.snd' (l.prod l)
  let trim := filterWithInput (test := fun (p : (CNF Nat × Family) × Clause Nat) l =>
    p.1.2.contains (l,l)) (snd W R) self
  exact mapWithInput (f := fun (p : CNF Nat × Family) r => r.filter fun l =>
    p.2.contains (l,l)) (fst C G) trim

theorem compat_poly : SemanticSupport.ChoiceMatching.Relations.Readable G compat := by
  let s := fst (encPair G V) V
  let a := s.snd'.snd'
  let b := (snd (encPair G V) V).snd'
  exact bool_and' (contains s.fst' (a.prod b)) (contains s.fst' (b.prod a))

theorem withEdges_poly : ComputableInPolyTime (fun p : Family × List ChoicePair.Choice =>
    withEdges p.1 p.2) (encPair G Vs) T := by
  let Y := encPair G Vs
  let X := encPair Y V
  let args := fst X V
  let pool := (fst Y V).snd'
  have kept : ComputableInPolyTime (fun p : (Family × List ChoicePair.Choice) × ChoicePair.Choice =>
      p.1.2.filter (compat p.1.1 p.2)) X Vs :=
    filterWithInput (test := fun (p : (Family × List ChoicePair.Choice) × ChoicePair.Choice) b =>
      compat p.1.1 p.2 b) pool (compat_poly.comp ((args.fst'.fst'.prod args.snd').prod (snd X V)))
  have paired := mapWithInput (f := fun (p : (Family × List ChoicePair.Choice) × ChoicePair.Choice) b =>
    (p.2,b)) kept (args.snd'.prod (snd X V))
  exact flatMapWithInput (f := fun (p : Family × List ChoicePair.Choice) a =>
    (p.2.filter (compat p.1 a)).map (a,·)) (snd G Vs) paired

theorem lift_poly : ComputableInPolyTime (fun p : Family × CNF Nat => lift p.1 p.2)
    (encPair G C) S := by
  let ds := (zipIdx R).comp (snd G C)
  exact ds.prod (withEdges_poly.comp ((fst G C).prod (ChoicePair.options_poly.comp ds)))

theorem tryAlloc_poly : ComputableInPolyTime (fun p : CNF Nat × Family => tryAlloc p.1 p.2) W OB := by
  let g := snd C G
  let first := (SemanticSupport.ChoiceMatching.Relations.Capacity.run_poly compat_poly).comp
    (g.prod liveRows_poly)
  let rejects := ChoicePair.MatchingRelaxation.refutes_poly.comp (lift_poly.comp (g.prod liveRows_poly))
  let fallback := rejects.ite (const (encOut := OB) (some false)) (const none)
  refine (optionElimWithInput (body := fun (_ : CNF Nat × Family) b => some b)
    first fallback ((optionSome B).comp (snd W B))).of_enc_eq ?_
  rintro ⟨wide,g⟩
  let rows := liveRows wide g
  let reply := allocation (compat g) rows
  let verdict := if relaxation (lift g rows) then some false else none
  change OB (reply.orElse fun _ => verdict) = OB (reply.elim verdict some)
  cases reply <;> rfl

theorem inspect_poly : ComputableInPolyTime inspect C OB := by
  let p := WidePairSupport.prepare_poly
  let checked := WidePairSupport.misses_poly.ite (const (some false)) tryAlloc_poly
  let prepared := p.snd'.fst'.fst'.prod (WidePairSupport.close_poly.comp p.snd')
  exact p.fst'.ite (const (some false)) (checked.comp prepared)

theorem afterInspect_poly (k cap : Nat) : ComputableInPolyTime (afterInspect k cap) C OB := by
  let prior := TwoWideBinaryClosure.Cached.decideCNF_poly k cap
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b)
    (prior.comp WidePairSupport.enrich_poly) prior ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  let result := TwoWideBinaryClosure.Cached.decideCNF k cap (enrich f)
  let fallback := TwoWideBinaryClosure.Cached.decideCNF k cap f
  change OB (result.orElse fun _ => fallback) = OB (result.elim fallback some)
  cases result <;> rfl

theorem decideCNF_poly (k cap : Nat) : ComputableInPolyTime (decideCNF k cap) C OB := by
  refine (optionElimWithInput (body := fun (_ : CNF Nat) b => some b) inspect_poly
    (afterInspect_poly k cap) ((optionSome B).comp (snd C B))).of_enc_eq ?_
  intro f
  unfold decideCNF
  cases inspect f <;> rfl

end CanonicalResidual.WidePairSupport.Capacity
