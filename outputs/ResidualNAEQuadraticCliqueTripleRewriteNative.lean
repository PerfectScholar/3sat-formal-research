import ResidualNAEQuadraticCliqueTripleRewriteEntry
import ResidualNAEQuadraticCliqueTripleBoundaryNative
import ResidualNAEQuadraticCliquePairSummaryNative
import CslibFrontier.Computability.PolyTime.Int.ExactDiv

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev K := encKey
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev Ns := encList N
private abbrev Ks := encList K
private abbrev E := encEnergy
private abbrev X := encOption E
private abbrev O := encOption B
private abbrev M := encProfile
private abbrev Ms := encList M
private abbrev C := encPair (encOption M) Ws
private abbrev Cs := encList C
private abbrev A := encPair U encPorts
private abbrev Q := encPair U E

private theorem numerators_poly : ComputableInPolyTime numerators M M := by
  let m := id' (encIn := M)
  let u := m.fst'
  let v := m.snd'.fst'
  let w := m.snd'.snd'.fst'
  let z := m.snd'.snd'.snd'
  let add := intBin_add' u v
  let sub := intBin_sub' u v
  let a := intBin_add' (intBin_add' add w) z
  let b := intBin_sub' (intBin_sub' add w) z
  let c := intBin_sub' (intBin_add' sub w) z
  let d := intBin_add' (intBin_sub' sub w) z
  exact a.prod (b.prod (c.prod d))

private theorem check_poly : ComputableInPolyTime (fun n : Profile => n.1 % 4 == 0) M B :=
  beq (intBin_mod' (id' (encIn := M)).fst' (const 4)) (const 0)

attribute [local irreducible] numerators in
private theorem integral_poly : ComputableInPolyTime integral M B := check_poly.comp numerators_poly

attribute [local irreducible] integral in
theorem scale_poly : ComputableInPolyTime scale M I := integral_poly.ite (const 1) (const 2)

attribute [local irreducible] numerators in
private theorem coefficients_poly : ComputableInPolyTime coefficients M M := by
  let n := id' (encIn := M)
  let d := check_poly.ite (const (encOut := I) 4) (const 2)
  let c := intBin_div' n.fst' d
  let x := intBin_div' n.snd'.fst' d
  let y := intBin_div' n.snd'.snd'.fst' d
  let z := intBin_div' n.snd'.snd'.snd' d
  exact (c.prod (x.prod (y.prod z))).comp numerators_poly

attribute [local irreducible] coefficients in
theorem emit_poly : ComputableInPolyTime (fun x : Ports × Profile => emit x.1 x.2) (encPair encPorts M) E := by
  let p := fst encPorts M
  let f := snd encPorts M
  let x := (p.fst'.prod p.snd'.fst').prod f.snd'.fst'
  let y := (p.fst'.prod p.snd'.snd').prod f.snd'.snd'.fst'
  let z := (p.snd'.fst'.prod p.snd'.snd').prod f.snd'.snd'.snd'
  have build := f.fst'.prod (cons' x (cons' y (cons' z (const []))))
  exact build.comp (p.prod (coefficients_poly.comp f))

attribute [local irreducible] profile pieces in
private theorem records_poly : ComputableInPolyTime (fun x : (Nat × Ports) × List Coupling => records x.1.1 x.1.2 x.2)
    (encPair A Ws) Cs := by
  let F := encPair A Ws
  let data := fst A Ws
  let ys := pieces_poly.comp (data.snd'.prod (snd A Ws))
  let body := profile_poly.comp ((fst F Ws).fst'.prod (snd F Ws))
  have entry : ComputableInPolyTime (fun z : ((Nat × Ports) × List Coupling) × List Coupling =>
      (profile z.1.1.1 z.1.1.2 z.2,z.2)) (encPair F Ws) C := body.prod (snd F Ws)
  exact mapWithInput (f := fun (z : (Nat × Ports) × List Coupling) ys => (profile z.1.1 z.1.2 ys,ys)) ys entry

private theorem menus_poly : ComputableInPolyTime menus Cs Ms := by
  have value := optionGetDWithInput (fst (encOption M) Ws) (const (encOut := M) (0,0,0,0))
  exact map value

theorem sum_profiles_poly : ComputableInPolyTime sumProfiles Ms M := by
  let m := id' (encIn := M)
  let a := intBin_sum.comp (map m.fst')
  let b := intBin_sum.comp (map m.snd'.fst')
  let c := intBin_sum.comp (map m.snd'.snd'.fst')
  let d := intBin_sum.comp (map m.snd'.snd'.snd')
  exact a.prod (b.prod (c.prod d))

private theorem retained_poly : ComputableInPolyTime retained Cs Ws := by
  let r := snd Cs C
  have select := optionElimWithInput (body := fun (_ : List Record × Record) (_ : Profile) => [])
    r.fst' r.snd' (const (encOut := Ws) [])
  have body : ComputableInPolyTime (fun x : List Record × Record => if x.2.1.isSome then [] else x.2.2)
      (encPair Cs C) Ws := select.of_enc_eq (fun x => by cases x.2.1 <;> rfl)
  exact flatMapWithInput (f := fun (_ : List Record) r => if r.1.isSome then [] else r.2) (id' (encIn := Cs)) body

theorem scale_rows_poly : ComputableInPolyTime (fun x : Int × List Coupling => scaleRows x.1 x.2) E Ws := by
  let r := snd E W
  let d := (fst E W).fst'
  exact mapWithInput (f := fun (x : Int × List Coupling) (r : Coupling) => (r.1,x.1*r.2))
    (snd I Ws) (r.fst'.prod (intBin_mul' d r.snd'))

attribute [local irreducible] menus sumProfiles retained emit scale scaleRows in
private theorem assemble_poly : ComputableInPolyTime (fun x : Ports × Int × List Record => assemble x.1 x.2.1 x.2.2)
    (encPair encPorts (encPair I Cs)) E := by
  let L := encPair I Cs
  let x := snd encPorts L
  let m := sum_profiles_poly.comp (menus_poly.comp x.snd')
  let p := fst encPorts L
  let U₀ := encPair I (encPair M Ws)
  let q := fst encPorts U₀
  let ctx := snd encPorts U₀
  let left := emit_poly.comp (q.prod ctx.snd'.fst')
  let d := scale_poly.comp ctx.snd'.fst'
  let right := scale_rows_poly.comp (d.prod ctx.snd'.snd')
  let threshold := intBin_sub' (intBin_mul' d ctx.fst') left.fst'
  let table := (listAppend W).comp (left.snd'.prod right)
  exact (threshold.prod table).comp (p.prod (x.fst'.prod (m.prod (retained_poly.comp x.snd'))))

attribute [local irreducible] assemble records in
private theorem raw_rewrite_poly : ComputableInPolyTime (fun x : (Nat × Energy) × Ports => rawRewrite x.1.1 x.2 x.1.2)
    (encPair Q encPorts) E := by
  let x := fst Q encPorts
  let p := snd Q encPorts
  let pack := records_poly.comp ((x.fst'.prod p).prod x.snd'.snd')
  exact assemble_poly.comp (p.prod (x.snd'.fst'.prod pack))

private theorem extend_pair_poly : ComputableInPolyTime (fun x : List Nat × Key =>
    (x.1.filter (fun z => decide (x.2.2 < z))).map (fun z => (x.2.1,x.2.2,z))) (encPair Ns K) (encList encPorts) := by
  let F := encPair Ns K
  let k := (fst F N).snd'
  let z := snd F N
  have mask := filterWithInput (test := fun (x : List Nat × Key) z => decide (x.2.2 < z)) (fst Ns K) (binary_lt' k.snd' z)
  exact mapWithInput (f := fun (x : List Nat × Key) z => (x.2.1,x.2.2,z)) mask (k.fst'.prod (k.snd'.prod z))

attribute [local irreducible] PairBoundary.candidates liveNames in
theorem candidates_poly : ComputableInPolyTime candidates Ws (encList encPorts) := by
  let F := encPair Ns Ks
  have tail : ComputableInPolyTime (fun x : (List Nat × List Key) × Key =>
      (x.1.1.filter (fun z => decide (x.2.2 < z))).map (fun z => (x.2.1,x.2.2,z))) (encPair F K) (encList encPorts) :=
    extend_pair_poly.comp ((fst F K).fst'.prod (snd F K))
  have pairs := flatMapWithInput (f := fun (x : List Nat × List Key) k =>
      (x.1.filter (fun z => decide (k.2 < z))).map (fun z => (k.1,k.2,z))) (snd Ns Ks) tail
  exact pairs.comp (live_poly.prod PairBoundary.candidates_poly)

attribute [local irreducible] Budget.normalize rawRewrite in
private theorem rewrite_at_poly : ComputableInPolyTime (fun x : (Nat × Energy) × Ports => rewriteAt x.1.1 x.1.2 x.2)
    (encPair Q encPorts) X := by
  let new := normalize_poly.comp raw_rewrite_poly
  let a := fst E E
  let b := snd E E
  let small := binary_lt' ((length_list_binary W).comp a.snd') ((length_list_binary W).comp b.snd')
  have choose : ComputableInPolyTime (fun x : Energy × Energy => if x.1.2.length < x.2.2.length then some x.1 else none)
      (encPair E E) X := small.ite_decide ((optionSome E).comp a) (const none)
  exact choose.comp (new.prod (fst Q encPorts).snd')

attribute [local irreducible] rewriteAt candidates in
theorem next_poly : ComputableInPolyTime (fun x : Nat × Energy => next x.1 x.2) Q X :=
  findSome_poly (offer := fun (x : Nat × Energy) p => rewriteAt x.1 x.2 p)
    (candidates_poly.comp (snd U E).snd') rewrite_at_poly

attribute [local irreducible] next PairBoundary.Summary.run in
private theorem follow_poly : ComputableInPolyTime (fun x : Nat × Energy => follow x.1 x.2) Q O := by
  have onResult := PairBoundary.Summary.run_poly.comp ((fst Q E).fst'.prod (snd Q E))
  have build := optionElimWithInput (body := fun (x : Nat × Energy) r => PairBoundary.Summary.run x.1 r)
    next_poly (const none) onResult
  exact build.of_enc_eq (fun x => by cases h : next x.1 x.2 <;> simp [follow,h])

private theorem or_else_poly {F : Type} {enc : F ↪ List Bool} {f g : F → Option Bool}
    (first : ComputableInPolyTime f enc O) (other : ComputableInPolyTime g enc O) :
    ComputableInPolyTime (fun x => (f x).orElse (fun _ => g x)) enc O := by
  have run := optionElimWithInput (body := fun (_ : F) (b : Bool) => some b) first other ((optionSome B).comp (snd enc B))
  exact run.of_enc_eq (fun x => by cases f x <;> rfl)

attribute [local irreducible] PairBoundary.run follow in
private theorem after_pairs_poly : ComputableInPolyTime (fun x : Nat × Energy => afterPairs x.1 x.2) Q O :=
  or_else_poly PairBoundary.run_poly follow_poly

attribute [local irreducible] PairBoundary.run PairBoundary.Summary.close afterPairs in
theorem run_poly : ComputableInPolyTime (fun x : Nat × Energy => run x.1 x.2) Q O :=
  or_else_poly PairBoundary.run_poly (after_pairs_poly.comp ((fst U E).prod PairBoundary.Summary.close_poly))

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let F := encPair encCNF E
  have size : ComputableInPolyTime (fun x : CNF Nat => x.length) encCNF U := length_list _
  have call : ComputableInPolyTime (fun x : CNF Nat × Energy => run x.1.length x.2) F O :=
    run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms next_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.TripleBoundary
