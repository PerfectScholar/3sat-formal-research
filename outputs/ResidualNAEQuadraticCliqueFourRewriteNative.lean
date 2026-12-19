import ResidualNAEQuadraticCliqueFourRewriteEntry
import ResidualNAEQuadraticCliqueFourProfilesNative
import ResidualNAEQuadraticCliqueBoundaryClosureNative
import CslibFrontier.Computability.PolyTime.Int.ExactDiv

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 2100000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ts := encList TripleBoundary.encPorts
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev O := encOption B
private abbrev X := encOption E
private abbrev M := encProfile
private abbrev Ms := encList M
private abbrev C := encPair (encOption M) Ws
private abbrev Cs := encList C
private abbrev A := encPair U encPorts
private abbrev Q := encPair U E
private abbrev F := encFace
private abbrev T := TripleBoundary.encProfile

private theorem half_read_poly : ComputableInPolyTime (fun x : TripleBoundary.Profile × TripleBoundary.State => TripleBoundary.read x.1 x.2)
    (encPair T TripleBoundary.encState) I := by
  let m := fst T TripleBoundary.encState
  let s := snd T TripleBoundary.encState
  have choose := s.fst'.ite (s.snd'.ite m.snd'.snd'.snd' m.snd'.snd'.fst') (s.snd'.ite m.snd'.fst' m.fst')
  exact choose.of_enc_eq (fun x => by rcases x.2 with ⟨_ | _,_ | _⟩ <;> rfl)

attribute [local irreducible] TripleBoundary.read in
theorem read_poly : ComputableInPolyTime (fun x : Profile × State => read x.1 x.2) (encPair M F) I := by
  let m := fst M F
  let s := snd M F
  exact half_read_poly.comp ((s.fst'.ite m.snd' m.fst').prod s.snd')

attribute [local irreducible] signBit read intSpin in
theorem numerator_poly : ComputableInPolyTime (fun x : Profile × State => numerator x.1 x.2) (encPair M F) I := by
  let J := encPair M F
  let x := fst J F
  let s := snd J F
  let bit := signBit_poly.comp (x.snd'.prod s)
  let value := read_poly.comp (x.fst'.prod s)
  have term : ComputableInPolyTime (fun x : (Profile × State) × State => intSpin (signBit x.1.2 x.2) (read x.1.1 x.2))
      (encPair J F) I := intSpin_poly.comp (bit.prod value)
  have table := mapWithInput (f := fun (x : Profile × State) (s : State) => intSpin (signBit x.2 s) (read x.1 s))
    (const (encOut := encList F) masks) term
  exact intBin_sum.comp table

theorem quartic_poly : ComputableInPolyTime quartic M I := numerator_poly.comp (id'.prod (const allThree))

attribute [local irreducible] numerator in
private theorem integral_poly : ComputableInPolyTime integral M B := by
  let n := intBin_mod' numerator_poly (const 8)
  exact allWithInput (test := fun (m : Profile) k => numerator m k % 8 == 0)
    (const (encOut := encList F) masks) (beq n (const 0))

attribute [local irreducible] integral in
private theorem scale_poly : ComputableInPolyTime scale M I := integral_poly.ite (const 1) (const 2)

attribute [local irreducible] numerator integral in
private theorem emit_poly : ComputableInPolyTime (fun x : Ports × Profile => emit x.1 x.2) (encPair encPorts M) E := by
  let J := encPair encPorts M
  let p := (fst J I).fst'
  let m := (fst J I).snd'
  let w (s : State) := intBin_div' (numerator_poly.comp (m.prod (const s))) (snd J I)
  let a := p.fst'
  let b := p.snd'.fst'
  let c := p.snd'.snd'.fst'
  let d := p.snd'.snd'.snd'
  let rows := cons' ((a.prod b).prod (w (true,false,false)))
    (cons' ((a.prod c).prod (w (false,true,false)))
    (cons' ((a.prod d).prod (w (false,false,true)))
    (cons' ((b.prod c).prod (w (true,true,false)))
    (cons' ((b.prod d).prod (w (true,false,true)))
    (cons' ((c.prod d).prod (w (false,true,true))) (const []))))))
  let divisor := (integral_poly.comp (snd encPorts M)).ite (const (encOut := I) 8) (const 4)
  exact ((w (false,false,false)).prod rows).comp ((id' (encIn := J)).prod divisor)

attribute [local irreducible] profile pieces in
theorem records_poly : ComputableInPolyTime (fun x : (Nat × Ports) × List Coupling => records x.1.1 x.1.2 x.2)
    (encPair A Ws) Cs := by
  let G := encPair A Ws
  let ys := pieces_poly.comp ((fst A Ws).snd'.prod (snd A Ws))
  let body := profile_poly.comp ((fst G Ws).fst'.prod (snd G Ws))
  have entry : ComputableInPolyTime (fun z : ((Nat × Ports) × List Coupling) × List Coupling =>
      (profile z.1.1.1 z.1.1.2 z.2,z.2)) (encPair G Ws) C := body.prod (snd G Ws)
  exact mapWithInput (f := fun (z : (Nat × Ports) × List Coupling) ys => (profile z.1.1 z.1.2 ys,ys)) ys entry

private theorem menus_poly : ComputableInPolyTime menus Cs Ms :=
  map (optionGetDWithInput (fst (encOption M) Ws) (const (encOut := M) ((0,0,0,0),(0,0,0,0))))

attribute [local irreducible] TripleBoundary.sumProfiles in
theorem sum_profiles_poly : ComputableInPolyTime sumProfiles Ms M :=
  (TripleBoundary.sum_profiles_poly.comp (map (fst T T))).prod (TripleBoundary.sum_profiles_poly.comp (map (snd T T)))

private theorem retained_poly : ComputableInPolyTime retained Cs Ws := by
  let r := snd Cs C
  have select := optionElimWithInput (body := fun (_ : List Record × Record) (_ : Profile) => [])
    r.fst' r.snd' (const (encOut := Ws) [])
  have body : ComputableInPolyTime (fun x : List Record × Record => if x.2.1.isSome then [] else x.2.2)
      (encPair Cs C) Ws := select.of_enc_eq (fun x => by cases x.2.1 <;> rfl)
  exact flatMapWithInput (f := fun (_ : List Record) r => if r.1.isSome then [] else r.2) (id' (encIn := Cs)) body

attribute [local irreducible] menus sumProfiles retained emit scale TripleBoundary.scaleRows in
theorem assemble_poly : ComputableInPolyTime (fun x : Ports × Int × List Record => assemble x.1 x.2.1 x.2.2)
    (encPair encPorts (encPair I Cs)) E := by
  let L := encPair I Cs
  let x := snd encPorts L
  let m := sum_profiles_poly.comp (menus_poly.comp x.snd')
  let p := fst encPorts L
  let U₀ := encPair I (encPair M Ws)
  let q := fst encPorts U₀
  let input := snd encPorts U₀
  let left := emit_poly.comp (q.prod input.snd'.fst')
  let d := scale_poly.comp input.snd'.fst'
  let right := TripleBoundary.scale_rows_poly.comp (d.prod input.snd'.snd')
  let threshold := intBin_sub' (intBin_mul' d input.fst') left.fst'
  let table := (listAppend W).comp (left.snd'.prod right)
  exact (threshold.prod table).comp (p.prod (x.fst'.prod (m.prod (retained_poly.comp x.snd'))))

private theorem extend_triple_poly : ComputableInPolyTime (fun x : List Nat × TripleBoundary.Ports =>
    (x.1.filter (fun w => decide (x.2.2.2 < w))).map (fun w => (x.2.1,x.2.2.1,x.2.2.2,w)))
    (encPair Ns TripleBoundary.encPorts) (encList encPorts) := by
  let G := encPair Ns TripleBoundary.encPorts
  let t := (fst G N).snd'
  let w := snd G N
  have more := filterWithInput (test := fun (x : List Nat × TripleBoundary.Ports) w => decide (x.2.2.2 < w))
    (fst Ns TripleBoundary.encPorts) (binary_lt' t.snd'.snd' w)
  exact mapWithInput (f := fun (x : List Nat × TripleBoundary.Ports) w => (x.2.1,x.2.2.1,x.2.2.2,w))
    more (t.fst'.prod (t.snd'.fst'.prod (t.snd'.snd'.prod w)))

attribute [local irreducible] TripleBoundary.candidates liveNames in
theorem candidates_poly : ComputableInPolyTime candidates Ws (encList encPorts) := by
  let G := encPair Ns Ts
  let p := TripleBoundary.encPorts
  have tail : ComputableInPolyTime (fun x : (List Nat × List TripleBoundary.Ports) × TripleBoundary.Ports =>
      (x.1.1.filter (fun w => decide (x.2.2.2 < w))).map (fun w => (x.2.1,x.2.2.1,x.2.2.2,w))) (encPair G p) (encList encPorts) :=
    extend_triple_poly.comp ((fst G p).fst'.prod (snd G p))
  have all := flatMapWithInput (f := fun (x : List Nat × List TripleBoundary.Ports) t =>
      (x.1.filter (fun w => decide (t.2.2 < w))).map (fun w => (t.1,t.2.1,t.2.2,w))) (snd Ns Ts) tail
  exact all.comp (live_poly.prod TripleBoundary.candidates_poly)

attribute [local irreducible] Budget.normalize assemble quartic sumProfiles menus records in
private theorem rewrite_at_poly : ComputableInPolyTime (fun x : (Nat × Energy) × Ports => rewriteAt x.1.1 x.1.2 x.2)
    (encPair Q encPorts) X := by
  let x := fst Q encPorts
  let p := snd Q encPorts
  let rs := records_poly.comp ((x.fst'.prod p).prod x.snd'.snd')
  let L := encPair E Cs
  let input := snd encPorts L
  let old := input.fst'
  let data := input.snd'
  let ok := beq (quartic_poly.comp (sum_profiles_poly.comp (menus_poly.comp data))) (const 0)
  let ready := normalize_poly.comp (assemble_poly.comp ((fst encPorts L).prod (old.fst'.prod data)))
  let a := fst E E
  let b := snd E E
  let small := binary_lt' ((length_list_binary W).comp a.snd') ((length_list_binary W).comp b.snd')
  have choose : ComputableInPolyTime (fun x : Energy × Energy => if x.1.2.length < x.2.2.length then some x.1 else none)
      (encPair E E) X := small.ite_decide ((optionSome E).comp a) (const none)
  exact (ok.ite (choose.comp (ready.prod old)) (const none)).comp (p.prod (x.snd'.prod rs))

attribute [local irreducible] rewriteAt candidates in
theorem next_poly : ComputableInPolyTime (fun x : Nat × Energy => next x.1 x.2) Q X :=
  findSome_poly (offer := fun (x : Nat × Energy) p => rewriteAt x.1 x.2 p)
    (candidates_poly.comp (snd U E).snd') rewrite_at_poly

attribute [local irreducible] next BoundaryClosure.run in
private theorem follow_poly : ComputableInPolyTime (fun x : Nat × Energy => follow x.1 x.2) Q O := by
  have onResult := BoundaryClosure.run_poly.comp ((fst Q E).fst'.prod (snd Q E))
  have build := optionElimWithInput (body := fun (x : Nat × Energy) r => BoundaryClosure.run x.1 r)
    next_poly (const none) onResult
  exact build.of_enc_eq (fun x => by cases h : next x.1 x.2 <;> simp [follow,h])

theorem or_else_poly {G : Type} {enc : G ↪ List Bool} {f g : G → Option Bool}
    (first : ComputableInPolyTime f enc O) (other : ComputableInPolyTime g enc O) :
    ComputableInPolyTime (fun x => (f x).orElse (fun _ => g x)) enc O := by
  have h := optionElimWithInput (body := fun (_ : G) (b : Bool) => some b) first other ((optionSome B).comp (snd enc B))
  exact h.of_enc_eq (fun x => by cases f x <;> rfl)

attribute [local irreducible] PairBoundary.run follow in
private theorem after_smaller_poly : ComputableInPolyTime (fun x : Nat × Energy => afterSmaller x.1 x.2) Q O :=
  or_else_poly PairBoundary.run_poly follow_poly

attribute [local irreducible] TripleBoundary.run BoundaryClosure.close afterSmaller in
private theorem run_poly : ComputableInPolyTime (fun x : Nat × Energy => run x.1 x.2) Q O :=
  or_else_poly TripleBoundary.run_poly (after_smaller_poly.comp ((fst U E).prod BoundaryClosure.close_poly))

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let G := encPair encCNF E
  have size : ComputableInPolyTime (fun x : CNF Nat => x.length) encCNF U := length_list _
  have call : ComputableInPolyTime (fun x : CNF Nat × Energy => run x.1.length x.2) G O :=
    run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms next_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary
