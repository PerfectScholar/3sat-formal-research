import ResidualNAEQuadraticCliqueFiveRewrite
import ResidualNAEQuadraticCliqueFourClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Blocks (findSome_poly)

set_option maxHeartbeats 4500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encCoupling
private abbrev Ws := encList W
private abbrev E := encEnergy
private abbrev X := encOption E
private abbrev O := encOption B
private abbrev Q := encPair U E
private abbrev M₄ := FourBoundary.encProfile
private abbrev Ps := encPair FourBoundary.encPorts N
private abbrev S := encPair B encFace
private abbrev M := encPair M₄ M₄
private abbrev R := encPair (encOption M) Ws
private abbrev Rs := encList R
private abbrev P := encPair U Ps

private theorem from_face_poly {A : Type} {Aenc : A ↪ List Bool} {f : A → FourBoundary.State → Int}
    (read : ComputableInPolyTime (fun q : A × FourBoundary.State => f q.1 q.2) (encPair Aenc encFace) I) :
    ComputableInPolyTime (fun a => fromFace (f a)) Aenc M₄ := by
  let fetch (s : FourBoundary.State) := read.comp ((id' (encIn := Aenc)).prod (const s))
  exact ((fetch (false,false,false)).prod ((fetch (false,false,true)).prod ((fetch (false,true,false)).prod
      (fetch (false,true,true))))).prod
    ((fetch (true,false,false)).prod ((fetch (true,false,true)).prod ((fetch (true,true,false)).prod (fetch (true,true,true)))))

attribute [local irreducible] FourBoundary.read in
private theorem shift_poly : ComputableInPolyTime (fun q : FourBoundary.Profile × Int => shift q.1 q.2)
    (encPair M₄ I) M₄ := by
  let A := encPair M₄ I
  let x := fst A encFace
  let study := FourBoundary.read_poly.comp (x.fst'.prod (snd A encFace))
  exact from_face_poly (intBin_add' study x.snd')

private theorem condition_poly : ComputableInPolyTime (fun q : (Names × Bool) × List Coupling =>
    condition q.1.1 q.1.2 q.2) (encPair (encPair Ps B) Ws) E := by
  let x := fst (encPair Ps B) Ws
  let p := x.fst'
  let row := p.snd'.prod (p.fst'.fst'.prod (bool_not.comp x.snd'))
  let rt := cons' row (const [])
  exact Budget.transport_poly.comp (rt.prod ((const 0).prod (snd (encPair Ps B) Ws)))

attribute [local irreducible] condition shift FourBoundary.profile in
private theorem read_slice_poly (b : Bool) : ComputableInPolyTime (fun q : (Nat × Names) × List Coupling =>
    readSlice q.1.1 q.1.2 b q.2) (encPair P Ws) (encOption M₄) := by
  let a := fst P Ws
  let c := condition_poly.comp ((a.snd'.prod (const b)).prod (snd P Ws))
  let Y := encPair P E
  let p := fst P E
  let e := snd P E
  let m := FourBoundary.profile_poly.comp ((p.fst'.prod p.snd'.fst').prod e.snd')
  have adjust : ComputableInPolyTime (fun q : ((Nat × Names) × Energy) × FourBoundary.Profile =>
      shift q.2 (-q.1.2.1)) (encPair Y M₄) M₄ :=
    (shift_poly.comp ((snd Y M₄).prod (intBin_sub' (const 0) (fst Y M₄).snd'.fst'))).of_enc_eq (fun q => by simp)
  have result := optionMapWithInput (f := fun (q : (Nat × Names) × Energy) m => shift m (-q.2.1)) m adjust
  exact result.comp (a.prod c)

attribute [local irreducible] readSlice TripleBoundary.pairOptions in
theorem profile_poly : ComputableInPolyTime (fun q : (Nat × Names) × List Coupling => profile q.1.1 q.1.2 q.2)
    (encPair P Ws) (encOption M) :=
  TripleBoundary.pair_options_poly (read_slice_poly false) (read_slice_poly true)

private theorem port_names_poly : ComputableInPolyTime portNames Ps (encList N) := by
  let p := id' (encIn := Ps)
  exact cons' p.fst'.fst' (cons' p.fst'.snd'.fst' (cons' p.fst'.snd'.snd'.fst'
    (cons' p.fst'.snd'.snd'.snd' (cons' p.snd' (const [])))))

attribute [local irreducible] profile portNames PortPartition.pieces in
theorem records_poly : ComputableInPolyTime (fun q : (Nat × Names) × List Coupling =>
    records q.1.1 q.1.2 q.2) (encPair P Ws) Rs := by
  let Y := encPair P Ws
  let p := fst P Ws
  let part := PortPartition.pieces_poly.comp ((port_names_poly.comp p.snd').prod (snd P Ws))
  let ask := profile_poly.comp ((fst Y Ws).fst'.prod (snd Y Ws))
  exact mapWithInput (f := fun (q : (Nat × Names) × List Coupling) ys => (profile q.1.1 q.1.2 ys,ys))
    part (ask.prod (snd Y Ws))

private theorem profiles_poly : ComputableInPolyTime profiles Rs (encList M) := by
  let x := snd Rs R
  let present := cons' (snd (encPair Rs R) M) (const [])
  have one := optionElimWithInput (body := fun (_ : List Record × Record) m => [m]) x.fst' (const []) present
  have work := flatMapWithInput (f := fun (_ : List Record) r => r.1.elim [] (fun m => [m])) (id' (encIn := Rs)) one
  exact work.of_enc_eq (fun rs => by
    congr 1
    induction rs with
    | nil => rfl
    | cons r rs ih => cases h : r.1 <;> simp [profiles,h] at ih ⊢ <;> rw [ih])

attribute [local irreducible] FourBoundary.sumProfiles profiles in
private theorem pooled_poly : ComputableInPolyTime pooled Rs M :=
  ((FourBoundary.sum_profiles_poly.comp (map (fst M₄ M₄))).prod
    (FourBoundary.sum_profiles_poly.comp (map (snd M₄ M₄)))).comp profiles_poly

private theorem retained_poly : ComputableInPolyTime retained Rs Ws := by
  let r := snd Rs R
  have select := optionElimWithInput (body := fun (_ : List Record × Record) (_ : Profile) => [])
    r.fst' r.snd' (const (encOut := Ws) [])
  have body : ComputableInPolyTime (fun x : List Record × Record => if x.2.1.isSome then [] else x.2.2)
      (encPair Rs R) Ws := select.of_enc_eq (fun x => by cases x.2.1 <;> rfl)
  exact flatMapWithInput (f := fun (_ : List Record) r => if r.1.isSome then [] else r.2) (id' (encIn := Rs)) body

attribute [local irreducible] FourBoundary.numerator in
theorem num_poly : ComputableInPolyTime (fun q : Profile × State => numerator q.1 q.2) (encPair M S) I := by
  let m := fst M S
  let k := snd M S
  let a := FourBoundary.numerator_poly.comp (m.fst'.prod k.snd')
  let b := FourBoundary.numerator_poly.comp (m.snd'.prod k.snd')
  have z := intBin_add' b (intSpin_poly.comp ((bool_not.comp k.fst').prod a))
  exact z.of_enc_eq (fun q => by rw [numerator_faces]; rfl)

attribute [local irreducible] numerator in
private theorem vanishes_poly : ComputableInPolyTime vanishes M B :=
  allWithInput (test := fun m k => numerator m k == 0) (const (encOut := encList S) highMasks)
    (beq num_poly (const 0))

attribute [local irreducible] numerator in
private theorem integral_poly : ComputableInPolyTime integral M B := by
  let good := beq (intBin_mod' num_poly (const 16)) (const 0)
  let first := good.comp ((id' (encIn := M)).prod (const origin))
  let all := allWithInput (test := fun m k => numerator m k % 16 == 0)
    (const (encOut := encList S) (edgePairs.map pairMask)) good
  exact (bool_and' first all).of_enc_eq (fun m => by simp only [integral,List.all_map,Function.comp_def])

attribute [local irreducible] integral in
private theorem scale_poly : ComputableInPolyTime scale M I :=
  integral_poly.ite (const 1) (const 2)

attribute [local irreducible] integral numerator in
private theorem emit_poly : ComputableInPolyTime (fun q : Names × Profile => emit q.1 q.2) (encPair Ps M) E := by
  let J := encPair Ps M
  let x := fst J I
  let p := x.fst'
  let m := x.snd'
  let d := snd J I
  let read (k : State) := intBin_div' (num_poly.comp (m.prod (const k))) d
  let a := p.fst'.fst'
  let b := p.fst'.snd'.fst'
  let c := p.fst'.snd'.snd'.fst'
  let e := p.fst'.snd'.snd'.snd'
  let f := p.snd'
  let rows := cons' ((a.prod b).prod (read (false,true,false,false)))
    (cons' ((a.prod c).prod (read (false,false,true,false)))
    (cons' ((a.prod e).prod (read (false,false,false,true)))
    (cons' ((a.prod f).prod (read (true,false,false,false)))
    (cons' ((b.prod c).prod (read (false,true,true,false)))
    (cons' ((b.prod e).prod (read (false,true,false,true)))
    (cons' ((b.prod f).prod (read (true,true,false,false)))
    (cons' ((c.prod e).prod (read (false,false,true,true)))
    (cons' ((c.prod f).prod (read (true,false,true,false)))
    (cons' ((e.prod f).prod (read (true,false,false,true))) (const []))))))))))
  let divisor := (integral_poly.comp (snd Ps M)).ite (const (encOut := I) 16) (const 8)
  exact ((read origin).prod rows).comp ((id' (encIn := J)).prod divisor)

attribute [local irreducible] pooled scale emit retained TripleBoundary.scaleRows in
theorem assemble_poly : ComputableInPolyTime (fun q : Names × Int × List Record =>
    assemble q.1 q.2.1 q.2.2) (encPair Ps (encPair I Rs)) E := by
  let W₀ := encPair I Rs
  let p := fst Ps W₀
  let x := snd Ps W₀
  let m := pooled_poly.comp x.snd'
  let Z := encPair I (encPair M Ws)
  let q := fst Ps Z
  let y := snd Ps Z
  let left := emit_poly.comp (q.prod y.snd'.fst')
  let d := scale_poly.comp y.snd'.fst'
  let right := TripleBoundary.scale_rows_poly.comp (d.prod y.snd'.snd')
  let target := intBin_sub' (intBin_mul' d y.fst') left.fst'
  let rows := (listAppend W).comp (left.snd'.prod right)
  exact (target.prod rows).comp (p.prod (x.fst'.prod (m.prod (retained_poly.comp x.snd'))))

attribute [local irreducible] FourBoundary.candidates liveNames in
theorem candidates_poly : ComputableInPolyTime candidates Ws (encList Ps) := by
  let P₄ := FourBoundary.encPorts
  let L := encList N
  let X := encPair L (encList P₄)
  let H := encPair X P₄
  let x := fst H N
  let p := x.snd'
  let w := snd H N
  let keep := filterWithInput (test := fun (q : (List Nat × List FourBoundary.Ports) × FourBoundary.Ports) v =>
    decide (q.2.2.2.2 < v)) (fst X P₄).fst' (binary_lt' p.snd'.snd'.snd' w)
  let extend := mapWithInput (f := fun q w => (q.2,w)) keep (p.prod w)
  let all := flatMapWithInput (f := fun (x : List Nat × List FourBoundary.Ports) p =>
    (x.1.filter (fun w => decide (p.2.2.2 < w))).map fun w => (p,w)) (snd L (encList P₄)) extend
  exact all.comp (live_poly.prod FourBoundary.candidates_poly)

attribute [local irreducible] records pooled vanishes Budget.normalize assemble in
theorem rewriteAt_poly : ComputableInPolyTime (fun q : (Nat × Energy) × Names =>
    rewriteAt q.1.1 q.1.2 q.2) (encPair Q Ps) X := by
  let x := fst Q Ps
  let p := snd Q Ps
  let rs := records_poly.comp ((x.fst'.prod p).prod x.snd'.snd')
  let L := encPair E Rs
  let input := snd Ps L
  let old := input.fst'
  let data := input.snd'
  let ok := vanishes_poly.comp (pooled_poly.comp data)
  let ready := normalize_poly.comp (assemble_poly.comp ((fst Ps L).prod (old.fst'.prod data)))
  let a := fst E E
  let b := snd E E
  let small := binary_lt' ((length_list_binary W).comp a.snd') ((length_list_binary W).comp b.snd')
  let accept := small.ite_decide ((optionSome E).comp a) (const none)
  exact (ok.ite (accept.comp (ready.prod old)) (const none)).comp (p.prod (x.snd'.prod rs))

attribute [local irreducible] rewriteAt candidates in
theorem next_poly : ComputableInPolyTime (fun q : Nat × Energy => next q.1 q.2) Q X :=
  findSome_poly (offer := fun (q : Nat × Energy) p => rewriteAt q.1 q.2 p)
    (candidates_poly.comp (snd U E).snd') rewriteAt_poly

attribute [local irreducible] next FourBoundary.Closure.run in
private theorem follow_poly : ComputableInPolyTime (fun q : Nat × Energy => follow q.1 q.2) Q O := by
  let applyRun := FourBoundary.Closure.run_poly.comp ((fst Q E).fst'.prod (snd Q E))
  have result := optionElimWithInput (body := fun (q : Nat × Energy) r => FourBoundary.Closure.run q.1 r)
    next_poly (const none) applyRun
  exact result.of_enc_eq (fun q => by cases h : next q.1 q.2 <;> simp [follow,h])

attribute [local irreducible] PairBoundary.run follow in
private theorem after_closed_poly : ComputableInPolyTime (fun q : Nat × Energy => afterClosed q.1 q.2) Q O :=
  FourBoundary.or_else_poly PairBoundary.run_poly follow_poly

attribute [local irreducible] TripleBoundary.run FourBoundary.Closure.close afterClosed in
private theorem run_poly : ComputableInPolyTime (fun q : Nat × Energy => run q.1 q.2) Q O :=
  FourBoundary.or_else_poly TripleBoundary.run_poly
    (after_closed_poly.comp ((fst U E).prod FourBoundary.Closure.close_poly))

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  have size : ComputableInPolyTime (fun f : CNF Nat => f.length) encCNF U := length_list _
  let call := run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have result := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact result.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms profile_poly
#print axioms rewriteAt_poly
#print axioms next_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FiveBoundary
