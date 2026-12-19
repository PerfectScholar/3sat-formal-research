import ResidualFanoOverlapProjection
import ResidualFanoExteriorProjectionNative

namespace CanonicalResidual.NAE.FanoIndex.Overlap

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1450000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev NN := encList N
private abbrev K := encPair N N
private abbrev E := encPair K N
private abbrev I := encList E
private abbrev T := encPair N K
private abbrev S := encPair T (encPair N T)
private abbrev SS := encList S
private abbrev A := encPair I SS
private abbrev J := encPair I S
private abbrev D := encPair I T
private abbrev G := encPair I NN
private abbrev Q := encPair C SS
private abbrev H := encPair SS NN

theorem completions_poly : ComputableInPolyTime completions (encPair I K) NN := by
  let input := encPair I K
  let keyPart := (fst input E).snd'
  let tagPart := (snd input E).fst'
  have selection : ComputableInPolyTime
      (fun p : Index × Pair => p.1.filter fun e => e.1 == p.2) input I :=
    filterWithInput (test := fun (p : Index × Pair) (e : Entry) => e.1 == p.2)
      (fst I K) (beq tagPart keyPart)
  exact (AutarkyProfile.dedup_poly N).comp ((map (snd K N)).comp selection)

private theorem key_poly (slot : Slot) : ComputableInPolyTime (key slot) S K := by
  let abc := fst T (encPair N T)
  let u := (snd T (encPair N T)).snd'.fst'
  let a := abc.fst'
  let b := abc.snd'.fst'
  let c := abc.snd'.snd'
  cases slot
  · exact a.prod b
  · exact u.prod c
  · exact a.prod c
  · exact b.prod c

private theorem place_poly (slot : Slot) :
    ComputableInPolyTime (fun p : Site × Nat => place slot p.1 p.2) (encPair S N) S := by
  let old := fst S N
  let new := snd S N
  let d := old.snd'.fst'
  let ports := old.snd'.snd'
  let u := ports.fst'
  let v := ports.snd'.fst'
  let w := ports.snd'.snd'
  cases slot
  · exact old.fst'.prod (d.prod (new.prod ports.snd'))
  · exact old.fst'.prod (new.prod ports)
  · exact old.fst'.prod (d.prod (u.prod (new.prod w)))
  · exact old.fst'.prod (d.prod (u.prod (v.prod new)))

theorem extend_poly (slot : Slot) : ComputableInPolyTime (extend slot) J SS := by
  let choose := completions_poly.comp ((fst I S).prod ((key_poly slot).comp (snd I S)))
  have expand : ComputableInPolyTime (fun p : (Index × Site) × Nat => place slot p.1.2 p.2)
      (encPair J N) S := (place_poly slot).comp ((fst J N).snd'.prod (snd J N))
  exact mapWithInput (f := fun (p : Index × Site) x => place slot p.2 x) choose expand

theorem advance_poly (slot : Slot) : ComputableInPolyTime (advance slot) A A := by
  have fill : ComputableInPolyTime (fun p : Analysis × Site => extend slot (p.1.1,p.2))
      (encPair A S) SS := (extend_poly slot).comp ((fst A S).fst'.prod (snd A S))
  exact (fst I SS).prod
    (flatMapWithInput (encB := S) (f := fun (p : Analysis) s => extend slot (p.1,s)) (snd I SS) fill)

private theorem initial_poly : ComputableInPolyTime initial D A := by
  let base := (snd I T).prod ((const (encOut := N) 0).prod (const (encOut := T) ((0,0,0) : Triple)))
  exact (fst I T).prod (cons' base (const []))

attribute [local irreducible] advance initial in
theorem group_poly : ComputableInPolyTime group D SS := by
  have built : ComputableInPolyTime assembled D A :=
    (advance_poly .w).comp ((advance_poly .v).comp ((advance_poly .d).comp ((advance_poly .u).comp initial_poly)))
  exact filterWithInput (test := fun (p : SeedQuery) s => valid (p.1,s))
    ((snd I SS).comp built) (valid_poly.comp ((fst D S).fst'.prod (snd D S)))

theorem scan_poly : ComputableInPolyTime scan G (encOption SS) := by
  have keyed : ComputableInPolyTime (fun p : (Index × List Nat) × Triple => group (p.1.1,p.2))
      (encPair G T) SS := group_poly.comp ((fst G T).fst'.prod (snd G T))
  have catalog : ComputableInPolyTime (fun p : Index × List Nat => (seeds p.2).map fun q => group (p.1,q))
      G (encList SS) :=
    mapWithInput (f := fun (p : Index × List Nat) q => group (p.1,q)) (seeds_poly.comp (snd I NN)) keyed
  exact findWithInput (test := fun (_ : Index × List Nat) ss => decide (2 ≤ ss.length)) catalog
    ((unary_le' (const 2) (length_list S)).comp (snd G SS))

theorem discover_poly : ComputableInPolyTime discover C (encOption SS) :=
  scan_poly.comp ((index_poly.prod GlobalCut.vertexNames_poly).comp GlobalCut.recover_poly)

private theorem headSite_poly : ComputableInPolyTime headSite SS S :=
  headD (encA := S) ((0,0,0),0,0,0,0)

private theorem anchor_poly : ComputableInPolyTime anchor S N := (snd T (encPair N T)).snd'.fst'

theorem link_poly : ComputableInPolyTime (fun p : Nat × Nat => link p.1 p.2) K C := by
  have row (b : Bool) : ComputableInPolyTime (fun p : Nat × Nat => [(p.1,!b),(p.2,b)]) K R :=
    cons' ((fst N N).prod (const !b)) (cons' ((snd N N).prod (const b)) (const []))
  have code := (decide_eq' (fst N N) (snd N N)).ite (const []) (cons' (row true) (cons' (row false) (const (encOut := C) [])))
  apply code.of_enc_eq
  intro p
  simp [link,ProjectionWidth.CommonQuotient.rows]
  rfl

theorem exterior_poly : ComputableInPolyTime exterior Q C := by
  let packetBankNative : ComputableInPolyTime packetBank SS C := NAE.listFlatMap_poly Projection.packet_poly
  let env := fst Q R
  let table := packetBankNative.comp env.snd'
  exact filterWithInput (test := fun (q : CNF Nat × List Site) r => !Projection.hasRow (packetBank q.2,r)) (fst C SS)
    (bool_not.comp (Projection.hasRow_poly.comp (table.prod (snd Q R))))

theorem hiddenBy_poly : ComputableInPolyTime hiddenBy Q NN := by
  let env := fst Q N
  let x := snd Q N
  let exteriorNames := (CNF.computableInPolyTime_vars N).comp env.fst'
  let interface := (NAE.listFlatMap_poly Projection.ports_poly).comp env.snd'
  let labels := (AutarkyProfile.dedup_poly N).comp ((NAE.listFlatMap_poly Projection.inside_poly).comp (snd C SS))
  have outsideNames : ComputableInPolyTime
      (fun p : (CNF Nat × List Site) × Nat => !(portBank p.1.2).contains p.2 && !p.1.1.vars.contains p.2)
      (encPair Q N) B :=
    bool_and' (bool_not.comp (contains interface x)) (bool_not.comp (contains exteriorNames x))
  exact filterWithInput (test := fun (p : CNF Nat × List Site) x =>
    !(portBank p.2).contains x && !p.1.vars.contains x) labels outsideNames

theorem projected_poly : ComputableInPolyTime projected H C := by
  let env := fst H S
  let s := snd H S
  let headName := anchor_poly.comp (headSite_poly.comp env.fst')
  let join := link_poly.comp (headName.prod (anchor_poly.comp s))
  let part := Projection.boundary_poly.comp (s.prod env.snd')
  exact flatMapWithInput (encB := R) (f := fun (p : List Site × List Nat) s =>
    link (anchor (headSite p.1)) (anchor s) ++ Projection.boundary (s,p.2))
    (fst SS NN) (listAppend' join part)

attribute [local irreducible] projected hiddenBy exterior in
theorem replace_poly : ComputableInPolyTime replace Q C := by
  have pack : ComputableInPolyTime (fun p : CNF Nat × List Site => projected (p.2,hiddenBy p)) Q C :=
    projected_poly.comp ((snd C SS).prod hiddenBy_poly)
  exact (listAppend' (fst C SS) pack).comp (exterior_poly.prod (snd C SS))

attribute [local irreducible] discover replace in
theorem prepare_poly : ComputableInPolyTime prepare C C :=
  optionElimWithInput (body := fun f ss => replace (f,ss)) discover_poly (id' (encIn := C)) replace_poly

def solve (f : CNF Nat) : Option Bool := Projection.solve (prepare f)

theorem solve_exact {f : CNF Nat} {b : Bool} (hit : solve f = some b) : b = true ↔ f.Satisfiable :=
  (Projection.solve_exact hit).trans (prepare_sat f)

attribute [local irreducible] Projection.solve prepare in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  Projection.solve_poly.comp prepare_poly

end CanonicalResidual.NAE.FanoIndex.Overlap
