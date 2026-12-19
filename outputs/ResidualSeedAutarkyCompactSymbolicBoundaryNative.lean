import ResidualSeedAutarkyCompactSymbolicBoundary
import ResidualSeedAutarkyCompactBoundaryPairNative

namespace CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows_poly)
open TwoTerminal.SignedIncidence.Components (discover_poly)
open CanonicalResidual.PinSummary.ExteriorScope
open ConditionalHornPairs.Regional (local_packet_poly)
open GuardedRegions (collectAll)
open Paired.RegionalProjection (project_poly package_poly encRegionalPlan)
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover (check_poly)

set_option maxRecDepth 22000
set_option maxHeartbeats 7700000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev Q := encPair C Ns
private abbrev K := encPair N C
private abbrev Ks := encList K
private abbrev P := encPair C Ks
private abbrev Ps := encList P
abbrev encRoute := encPair Ns (encPair C Ks)

theorem scope_poly : ComputableInPolyTime (fun p : Query => scope p.1 p.2) Q Ns := by
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C Ns)
  let q := fst Q N
  let v := snd Q N
  unfold scope
  exact filterWithInput (test := fun (p : Query) v => p.2.contains v) names (contains q.snd' v)

theorem packet_poly :
    ComputableInPolyTime (fun p : Query => packet p.1 p.2) Q (encOption C) := by
  let payload := (fst C Ns).prod scope_poly
  let direct := (optionSome C).comp (project_poly.comp payload)
  let small := unary_le' ((length_list N).comp scope_poly) (const 2)
  let fallback := optionMapWithInput
    (f := fun (_ : Query) v => v.1) (package_poly.comp payload) (snd Q encRegionalPlan).fst'
  let width (n : Nat) := (computableInPolyTime_all_length_le n).comp (fst C Ns)
  refine ((width 2).ite direct ((width 3).ite
    (small.ite (local_packet_poly.comp payload) fallback) (const none))).of_enc_eq ?_
  intro p
  simp only [packet,Function.comp_apply,decide_eq_true_eq]
  split <;> rfl

private theorem unitRows_poly :
    ComputableInPolyTime (fun v : Nat => ([[(v,true)]] : CNF Nat)) N C := by
  let literal := (id' (encIn := N)).prod (const (encOut := B) true)
  exact cons' (cons' literal (const (encOut := R) [])) (const [])

private theorem observe_poly :
    ComputableInPolyTime (fun p : Query × Nat => observe p.1.1 p.1.2 p.2) (encPair Q N) (encOption K) := by
  let d := encPair Q N
  let q := fst Q N
  let v := snd Q N
  let guarded := listAppend' (unitRows_poly.comp v) q.fst'
  let folded := packet_poly.comp (guarded.prod q.snd')
  unfold observe
  exact optionMapWithInput (f := fun (p : Query × Nat) g => (p.2,g))
    folded ((fst d C).snd'.prod (snd d C))

theorem region_poly :
    ComputableInPolyTime (fun p : Query × Names => region p.1 p.2) (encPair Q Ns) (encOption P) := by
  let d := encPair Q Ns
  let q := fst Q Ns
  let s := snd Q Ns
  let instance_ := (localRows_poly.comp (q.fst'.prod s)).prod q.snd'
  let tagged := instance_.prod s
  let eq := encPair Q Ns
  let probes := mapWithInput (f := fun (p : Query × Names) v => observe p.1.1 p.1.2 v)
    (snd Q Ns) (observe_poly.comp ((fst eq N).fst'.prod (snd eq N)))
  let tables := (GuardedRegions.collectAll_poly K).comp probes
  let middle := encPair eq C
  let extract := (tables.comp (fst eq C))
  let selected := optionMapWithInput (f := fun (p : (Query × Names) × CNF Nat) ks => (p.2,ks))
    extract ((fst middle Ks).snd'.prod (snd middle Ks))
  have compiled := optionElimWithInput
    (body := fun (p : Query × Names) g => (collectAll (p.2.map (observe p.1.1 p.1.2))).map fun ks => (g,ks))
    (packet_poly.comp (fst Q Ns)) (const none) selected
  refine (compiled.comp tagged).of_enc_eq ?_
  rintro ⟨q,s⟩
  unfold region
  cases h : packet (TwoTerminal.localRows q.1 s) q.2 <;>
    simp only [Function.comp_apply,h,Option.bind_none,Option.bind_some,Option.elim_none,Option.elim_some]

private theorem assembled_poly :
    ComputableInPolyTime (fun p : Query × List Region => assembled p.1 p.2) (encPair Q Ps) encRoute := by
  let d := encPair Q Ps
  let r := snd d P
  let known := PairCut.guard_poly.comp (fst Q Ps)
  let base := flatMapWithInput (f := fun (_ : Query × List Region) s => s.1) (snd Q Ps) r.fst'
  let extras := flatMapWithInput (f := fun (_ : Query × List Region) s => s.2) (snd Q Ps) r.snd'
  unfold assembled
  exact (fst Q Ps).snd'.prod ((listAppend' known base).prod extras)

theorem compile_poly : ComputableInPolyTime compile Q (encOption encRoute) := by
  let regionList := discover_poly.comp PairCut.cutQuery_poly
  let inside := mapWithInput (f := region) regionList region_poly
  let collected := (GuardedRegions.collectAll_poly P).comp inside
  let done := optionMapWithInput (f := assembled) collected assembled_poly
  let yes := (computableInPolyTime_all_length_le 2).comp PairCut.guard_poly
  unfold compile
  exact yes.ite done (const none)

private theorem extra_poly :
    ComputableInPolyTime (fun p : Route × Nat => extra p.1 p.2) (encPair encRoute N) C := by
  let d := encPair encRoute N
  let q := fst encRoute N
  let v := snd encRoute N
  let test := beq (snd d K).fst' (fst d K).snd'
  let chosen := findWithInput (test := fun (p : Route × Nat) e => e.1 == p.2) q.snd'.snd' test
  let onBoundary := (contains q.fst' v).ite (unitRows_poly.comp v) (const [])
  refine (optionElimWithInput (body := fun (_ : Route × Nat) e => e.2) chosen onBoundary (snd d K).snd').of_enc_eq ?_
  intro p
  unfold extra
  cases h : p.1.2.2.find? (fun e => e.1 == p.2) <;> rfl

theorem reach_poly :
    ComputableInPolyTime (fun p : Route × Nat => reach p.1 p.2) (encPair encRoute N) B := by
  let base := (fst encRoute N).snd'.fst'
  let compiled := GuardImplicationTable.build_poly.comp (listAppend' base extra_poly)
  unfold reach formula
  exact check_poly.comp (compiled.prod (const (encOut := R) []))

private theorem ternaryRows_poly :
    ComputableInPolyTime (fun f : CNF Nat => f.filter fun r => r.length == 3) C C :=
  filter (beq (length_list L) (const 3))

theorem repeated_poly : ComputableInPolyTime repeated C Ns := by
  let cv := encPair C C
  let d := encPair cv N
  let q := fst cv N
  let names := (CNF.computableInPolyTime_distinctVars N).comp (fst C C)
  have occurs (b : Bool) : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat) × Nat =>
      decide (2 ≤ (p.1.2.filter fun r => r.contains (p.2,b)).length)) d B := by
    let row := snd d R
    let key := ((fst d R).snd').prod (const (encOut := B) b)
    let touched := filterWithInput (test := fun (p : (CNF Nat × CNF Nat) × Nat) r => r.contains (p.2,b))
      q.snd' (contains row key)
    let count := (length_list R).comp touched
    exact unary_le' (const 2) count
  let take := filterWithInput (test := fun (p : CNF Nat × CNF Nat) v =>
    decide (2 ≤ (p.2.filter fun r => r.contains (v,false)).length) ||
      decide (2 ≤ (p.2.filter fun r => r.contains (v,true)).length)) names (bool_or' (occurs false) (occurs true))
  unfold repeated
  exact take.comp ((id' (encIn := C)).prod ternaryRows_poly)

theorem attempt_poly : ComputableInPolyTime attempt C (encOption encRoute) :=
  compile_poly.comp (id'.prod repeated_poly)

#print axioms packet_poly
#print axioms compile_poly
#print axioms reach_poly
#print axioms repeated_poly
#print axioms attempt_poly

end CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Symbolic
