
import ResidualChainPrivateMixedOrientation
import ResidualTransversalOrientationNative
import ResidualHornPairNative

namespace CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (Instance Edges encInstance)
open ConflictTransversal.Orientation (close root label)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Menus := encList Ns
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := encInstance N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev T := encPair N L
private abbrev Tags := encList T
private abbrev P := encPair Tags Ns
private abbrev V := encPair G N
private abbrev Info := encPair G Tags
private abbrev At := encPair Info T
private abbrev Both := encPair At T

set_option maxHeartbeats 1750000
attribute [local irreducible] ComputableInPolyTime

private theorem flatten_poly : ComputableInPolyTime (List.flatten (α := Nat)) Menus Ns := by
  simpa only [List.flatMap_id'] using (flatMapWithInput
    (f := fun (_ : List (List Nat)) v => v) (id' (encIn := Menus)) (snd Menus Ns))

theorem vertices_poly : ComputableInPolyTime vertices G Ns := by
  let near := ConflictTransversal.ComponentHall.computableInPolyTime_incident.comp (snd Menus Es)
  exact (AutarkyProfile.dedup_poly N).comp (listAppend' (flatten_poly.comp (fst Menus Es)) near)

private theorem close_poly : ComputableInPolyTime
    (fun x : Edges × Nat => close x.1 x.2) (encPair Es N) Ns := by
  let grow := ConflictTransversal.ComponentHall.computableInPolyTime_grow
  let es := fst Es N
  let seed := cons' (snd Es N) (const [])
  exact (grow.comp (es.prod (grow.comp (es.prod seed)))).of_enc_eq (fun _ => rfl)

private theorem root_poly : ComputableInPolyTime (fun x : Instance Nat × Nat => root x.1 x.2) V N := by
  let source := fst G N
  let v := snd G N
  let known := close_poly.comp (source.snd'.prod v)
  let f := fst V Ns
  let all := (flatten_poly.comp source.fst')
  let scan := filterWithInput
    (test := fun (p : (Instance Nat × Nat) × List Nat) w => p.2.contains w)
    (all.comp f) (contains (fst (encPair V Ns) N).snd' (snd (encPair V Ns) N))
  let choose := listHeadDWithInput scan (v.comp f)
  exact (choose.comp (id'.prod known)).of_enc_eq (fun _ => rfl)

private theorem adjacent_poly : ComputableInPolyTime
    (fun x : Edges × Nat × Nat => ConflictTransversal.Orientation.adjacent x.1 x.2.1 x.2.2)
    (encPair Es E) B := by
  let es := fst Es E
  let e := snd Es E
  exact bool_or' (contains es e) (contains es (e.snd'.prod e.fst'))

private theorem label_poly : ComputableInPolyTime (fun x : Instance Nat × Nat => label x.1 x.2) V L := by
  let named := id'.prod root_poly
  let x := fst V N
  let found := snd V N
  let query := x.fst'.snd'.prod (x.snd'.prod found)
  exact ((found.prod (bool_not.comp (adjacent_poly.comp query))).comp named).of_enc_eq (fun _ => rfl)

theorem tags_poly : ComputableInPolyTime tags G Tags := by
  let tag := (snd G N).prod label_poly
  exact (mapWithInput (f := fun g x => (x,label g x)) vertices_poly tag).of_enc_eq (fun _ => rfl)

private theorem conflict_poly : ComputableInPolyTime
    (fun p : ((Instance Nat × List Tag) × Tag) × Tag => conflict p.1.1.1 p.1.2 p.2) Both B := by
  let f := fst At T
  let g := f.fst'.fst'
  let x := f.snd'
  let y := snd At T
  let rivals := adjacent_poly.comp (g.snd'.prod (x.fst'.prod y.fst'))
  let sameRoot := beq x.snd'.fst' y.snd'.fst'
  let differentSide := bne x.snd'.snd' y.snd'.snd'
  exact bne rivals (bool_and' sameRoot differentSide)

private theorem blocked_poly : ComputableInPolyTime
    (fun p : Instance Nat × List Tag => blocked p.1 p.2) Info Ns := by
  let forTag := anyWithInput (test := fun (p : (Instance Nat × List Tag) × Tag) v => conflict p.1.1 p.2 v)
    (fst Info T).snd' conflict_poly
  let faulty := filterWithInput
    (test := fun (p : Instance Nat × List Tag) u => p.2.any (conflict p.1 u)) (snd G Tags) forTag
  let keys := (map ((snd N L).fst')).comp faulty
  exact ((AutarkyProfile.dedup_poly N).comp keys).of_enc_eq (fun _ => rfl)

theorem prepare_poly : ComputableInPolyTime prepare G P :=
  (((snd G Tags).prod blocked_poly).comp (id'.prod tags_poly)).of_enc_eq (fun _ => rfl)

private theorem read_poly :
    ComputableInPolyTime (fun p : List Tag × Nat => read p.1 p.2) (encPair Tags N) L := by
  let W := encPair Tags N
  let atTag := snd W T
  let hit := beq atTag.fst' (fst W T).snd'
  let found := findWithInput (test := fun (p : List Tag × Nat) a => a.1 == p.2) (fst Tags N) hit
  let value := optionMapWithInput (f := fun (_ : List Tag × Nat) a => a.2) found atTag.snd'
  exact (optionGetDWithInput value ((snd Tags N).prod (const (encOut := B) true))).of_enc_eq (fun _ => rfl)

private theorem rewriteLit_poly :
    ComputableInPolyTime (fun q : Plan × Nat => rewriteLit q.1 q.2) (encPair P N) L := by
  let q := fst P N
  let old := snd P N
  let got := read_poly.comp (q.fst'.prod old)
  let test := contains q.snd' got.fst'
  let privateName := (binary_add' (binary_mul' (const 2) old) (const 1)).prod (const (encOut := B) true)
  let shared := (binary_mul' (const 2) got.fst').prod got.snd'
  exact (test.ite privateName shared).of_enc_eq (fun _ => rfl)

private theorem demandRows_poly : ComputableInPolyTime
    (fun p : Instance Nat × Plan => p.1.1.map (fun xs => (xs.map (rewriteLit p.2)).dedup))
    (encPair G P) C := by
  let Input := encPair G P
  let Local := encPair Input Ns
  let ctx := fst Local N
  let v := snd Local N
  let row := mapWithInput (f := fun (q : (Instance Nat × Plan) × List Nat) v => rewriteLit q.1.2 v)
    (snd Input Ns) (rewriteLit_poly.comp (ctx.fst'.snd'.prod v))
  exact mapWithInput (f := fun (q : Instance Nat × Plan) xs => (xs.map (rewriteLit q.2)).dedup)
    (fst G P).fst' ((AutarkyProfile.dedup_poly L).comp row)

private theorem denialRows_poly : ComputableInPolyTime
    (fun p : Instance Nat × Plan =>
      p.1.2.map fun e => [(rewriteLit p.2 e.1).negate,(rewriteLit p.2 e.2).negate])
    (encPair G P) C := by
  let Input := encPair G P
  let plan := (fst Input E).snd'
  let e := snd Input E
  let x := rewriteLit_poly.comp (plan.prod e.fst')
  let y := rewriteLit_poly.comp (plan.prod e.snd')
  have neg : ComputableInPolyTime (Std.Sat.Literal.negate (α := Nat)) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  have code := cons' (neg.comp x) (cons' (neg.comp y) (const []))
  exact mapWithInput (f := fun (p : Instance Nat × Plan) (e : Nat × Nat) =>
      [(rewriteLit p.2 e.1).negate,(rewriteLit p.2 e.2).negate]) (fst G P).snd'
    (code.of_enc_eq (fun _ => rfl))

theorem quotient_poly :
    ComputableInPolyTime (fun p : Instance Nat × Plan => quotient p.1 p.2) (encPair G P) C :=
  (filter (bool_not.comp HornPair.tautology_poly)).comp (listAppend' demandRows_poly denialRows_poly)

theorem prepared_poly : ComputableInPolyTime (fun g => quotient g (prepare g)) G C :=
  quotient_poly.comp (id'.prod prepare_poly)

#print axioms prepare_poly
#print axioms prepared_poly

end CanonicalResidual.ChainMatching.Resource.PrivateTickets.MixedOrientation
