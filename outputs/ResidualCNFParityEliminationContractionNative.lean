import ResidualCNFParityEliminationContractionInput

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open Fundamental.Blocks.Wiring (linked_check_poly)

set_option maxHeartbeats 3900000
set_option maxRecDepth 9500
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev C := encCNF
private abbrev S := encParityCNF
private abbrev L := encParityLiteral
private abbrev R := encParityRow
private abbrev O := encOption B
private abbrev Nl := encList N
private abbrev E := encPair N N
private abbrev Es := encList E
private abbrev G := XORSAT.encoding
private abbrev Lb := BatchBinary.encLit
private abbrev Pin := encPair E B
private abbrev Ps := encList Pin
private abbrev Item := encPair N B
private abbrev Slot := encPair N Item
private abbrev T := encList Slot
private abbrev NsPs := encPair Nl Ps
private abbrev D := encPair NsPs N
private abbrev V := encPair T L

private theorem equation_poly : ComputableInPolyTime equation Pin encEqn := by
  let e := fst E B
  let names := cons' e.fst' (cons' e.snd' (const []))
  exact encAffineEquation_mk_polyTime N names (snd E B)

theorem equations_poly : ComputableInPolyTime equations Ps G := map equation_poly

private theorem graph_poly : ComputableInPolyTime graph Ps Es := map (fst E B)

private theorem candidates_poly :
    ComputableInPolyTime (fun p : (List Nat × List Edge) × Nat => candidates p.1.1 p.1.2 p.2)
      (encPair (encPair Nl Es) N) Nl := by
  let args := encPair (encPair Nl Es) N
  let ctx := fst args N
  let check := linked_check_poly.comp (ctx.fst'.snd'.prod (ctx.snd'.prod (snd args N)))
  exact filterWithInput (test := fun (p : (List Nat × List Edge) × Nat) w =>
    Fundamental.Blocks.Wiring.linkedCheck p.1.2 (p.2,w)) (fst (encPair Nl Es) N).fst' check

theorem rep_poly :
    ComputableInPolyTime (fun p : (List Nat × List Edge) × Nat => rep p.1.1 p.1.2 p.2)
      (encPair (encPair Nl Es) N) N := by
  have missing := decide_eq' ((length_list N).comp candidates_poly) (const 0)
  have first := (headD (encA := N) (encL := Nl) 0).comp candidates_poly
  exact (missing.ite (snd (encPair Nl Es) N) first).of_enc_eq (fun p => by
    cases found : candidates p.1.1 p.1.2 p.2 <;> simp [rep,Function.comp_apply,found])

private theorem bias_poly :
    ComputableInPolyTime (fun p : Pins × Edge => bias p.1 p.2.1 p.2.2) (encPair Ps E) B := by
  let e := snd Ps E
  let line := equation_poly.comp (e.prod (const true))
  exact XORSAT.computableInPolyTime_solve.comp (cons' line (equations_poly.comp (fst Ps E)))

private theorem data_poly : ComputableInPolyTime (fun p : (List Nat × Pins) × Nat => data p.1.1 p.1.2 p.2)
    D Item := by
  let input := fst NsPs N
  let v := snd NsPs N
  let root := rep_poly.comp ((input.fst'.prod (graph_poly.comp input.snd')).prod v)
  exact root.prod (bias_poly.comp (input.snd'.prod (v.prod root)))

theorem table_poly : ComputableInPolyTime (fun p : List Nat × Pins => table p.1 p.2)
    NsPs T :=
  mapWithInput (f := fun (p : List Nat × Pins) v => (v,data p.1 p.2 v)) (fst Nl Ps)
    ((snd NsPs N).prod data_poly)

theorem lookup_poly : ComputableInPolyTime (fun p : Table × Nat => lookup p.1 p.2)
    (encPair T N) Item := by
  let input := encPair T N
  let row := snd input Slot
  let ctx := fst input Slot
  have found := findWithInput (test := fun (p : Table × Nat) row => row.1 == p.2)
    (fst T N) (beq row.fst' ctx.snd')
  have projected := optionMapWithInput (f := fun (_ : Table × Nat) r => r.2) found row.snd'
  have default := (snd T N).prod (const (encOut := B) false)
  exact optionGetDWithInput projected default

private theorem moveAtom_poly :
    ComputableInPolyTime
      (fun p : (Table × ParityLiteral) × Edge =>
        let x := lookup p.1.1 p.2.1
        let y := lookup p.1.1 p.2.2
        (if x.1 == y.1 then [] else [x.1,y.1],p.1.2.2 ^^ x.2 ^^ y.2))
      (encPair V E) L := by
  let input := fst V E
  let edge := snd V E
  let x := lookup_poly.comp (input.fst'.prod edge.fst')
  let y := lookup_poly.comp (input.fst'.prod edge.snd')
  let normal := cons' x.fst' (cons' y.fst' (const []))
  let names := (beq x.fst' y.fst').ite (const []) normal
  let first := bool_xor.comp (input.snd'.snd'.prod x.snd')
  exact names.prod (bool_xor.comp (first.prod y.snd'))

private theorem rewrite_poly : ComputableInPolyTime (fun p : Table × ParityLiteral => equalityOnEdges p.1 p.2)
    V L := by
  let l := snd T L
  have compute := optionElimWithInput (body := fun (p : Table × ParityLiteral) (e : Edge) =>
    (let x := lookup p.1 e.1; let y := lookup p.1 e.2;
      (if x.1 == y.1 then [] else [x.1,y.1],p.2.2 ^^ x.2 ^^ y.2)))
    (edgeOf_poly.comp l.fst') l moveAtom_poly
  exact compute.of_enc_eq (fun p => by
    cases found : edgeOf p.2.1 with
    | none => simp [equalityOnEdges,Function.comp_apply,found]
    | some e =>
      rcases e with ⟨u,v⟩
      simp [equalityOnEdges,Function.comp_apply,found])

theorem quotient_poly : ComputableInPolyTime (fun p : Table × ParityCNF => quotient p.1 p.2)
    (encPair T S) S := by
  let head := encPair T S
  let input := encPair head R
  let tableFor := (fst head R).fst'
  let atoms := snd head R
  have applyRow := mapWithInput (f := fun (p : (Table × ParityCNF) × List ParityLiteral) l =>
    equalityOnEdges p.1.1 l) atoms (rewrite_poly.comp ((tableFor.comp (fst input L)).prod (snd input L)))
  exact mapWithInput (f := fun (p : Table × ParityCNF) row => row.map (equalityOnEdges p.1))
    (activeRows_poly.comp (snd T S)) applyRow

private theorem trial_poly (b : Bool) :
    ComputableInPolyTime (fun p : CNF Nat × Edge => trial p.1 p.2 b) (encPair C E) B := by
  let atom := (edgeId_poly.comp (snd C E)).prod (const (encOut := B) b)
  let row := cons' atom (const ([] : Clause Nat))
  exact TwoSAT.computableInPolyTime_solve.comp (cons' row (fst C E))

private theorem forced_poly :
    ComputableInPolyTime (fun p : CNF Nat × Edge => forced p.1 p.2) (encPair C E) O :=
  (trial_poly false).ite ((trial_poly true).ite (const none) (const (some false))) (const (some true))

private theorem pinAt_poly :
    ComputableInPolyTime (fun p : ParityCNF × Edge => pinAt p.1 p.2) (encPair S E) (encOption Pin) := by
  let input := encPair S E
  let guess := forced_poly.comp ((toTwoCNF_poly.comp (fst S E)).prod (snd S E))
  let body := (fst input B).snd'.prod (snd input B)
  exact optionMapWithInput (f := fun p b => (p.2,b)) guess body

theorem discover_poly : ComputableInPolyTime discover S Ps := by
  let input := encPair S E
  let got := pinAt_poly
  let emission := cons' (snd input Pin) (const ([] : Pins))
  have compute := optionElimWithInput (body := fun (_ : ParityCNF × Edge) p => [p])
    got (const []) emission
  have flat := flatMapWithInput (f := fun f e => (pinAt f e).toList) supportEdges_poly
    (compute.of_enc_eq (fun p => by cases pinAt p.1 p.2 <;> rfl))
  exact flat.of_enc_eq (fun _ => by rw [discover,List.filterMap_eq_flatMap_toList])

theorem endpoints_poly : ComputableInPolyTime endpoints S Nl := by
  let names := cons' (fst N N) (cons' (snd N N) (const []))
  exact (AutarkyProfile.dedup_poly N).comp ((CanonicalResidual.NAE.listFlatMap_poly names).comp supportEdges_poly)

theorem make_poly : ComputableInPolyTime make S T := by
  have compute := table_poly.comp (endpoints_poly.prod discover_poly)
  exact compute.of_enc_eq (fun f => by unfold make; rfl)

theorem compile_poly : ComputableInPolyTime compile S (encOption S) := by
  let b := TwoSAT.computableInPolyTime_solve.comp toTwoCNF_poly
  let g := XORSAT.computableInPolyTime_solve.comp (equations_poly.comp discover_poly)
  let packed := quotient_poly.comp (make_poly.prod id')
  have ready := bool_and' b g
  have compute := shapeCheck_poly.ite
    (ready.ite ((optionSome S).comp packed) (const (some [[]]))) (const none)
  exact compute.of_enc_eq (fun f => by unfold compile; rfl)

def specialize (k : Nat) (f : ParityCNF) : Option Bool := (compile f).bind (Fundamental.run k)

theorem specialize_exact {k : Nat} {f : ParityCNF} {b : Bool} (found : specialize k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  obtain ⟨g,hit,result⟩ := Option.bind_eq_some_iff.mp found
  exact (Fundamental.run_exact result).trans (compile_exact hit).2

theorem specialize_poly (k : Nat) : ComputableInPolyTime (specialize k) S O := by
  have machine := optionElimWithInput (body := fun (_ : ParityCNF) g => Fundamental.run k g)
    compile_poly (const none) ((Fundamental.run_poly k).comp (snd S S))
  exact machine.of_enc_eq (fun f => by unfold specialize; cases compile f <;> rfl)

def run (k : Nat) (f : ParityCNF) : Option Bool :=
  (specialize k f).orElse (fun _ => Fundamental.run k f)

theorem run_exact {k : Nat} {f : ParityCNF} {b : Bool} (found : run k f = some b) :
    b = true ↔ ∃ a, parityEval f a = true := by
  cases chosen : specialize k f with
  | none => exact Fundamental.run_exact (by simpa [run,chosen] using found)
  | some x =>
    have equal : x = b := by simpa [run,chosen] using found
    subst b
    exact specialize_exact chosen

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) S O :=
  CanonicalResidual.BinaryTorsoPath.Mixed.orElse_poly (specialize_poly k) (Fundamental.run_poly k)


theorem detected_edge_contracts {f : ParityCNF} {e : Edge} {v : Bool} (found : (e,v) ∈ discover f) :
    (lookup (make f) e.1).1 = (lookup (make f) e.2).1 := by
  have used := (discover_mem.mp found).1
  obtain ⟨near,far⟩ := endpoints_used used
  have connected : Linked (graph (discover f)) e.1 e.2 :=
    Relation.EqvGen.rel _ _ (List.mem_map_of_mem (f := Prod.fst) found)
  simp only [make,table_read near,table_read far]
  exact rep_eq_of_linked near connected

def runRaw (k : Nat) (f : CNF Nat) : Option Bool := (compileVisible f).bind (run k)

theorem runRaw_exact {k : Nat} {f : CNF Nat} {b : Bool} (hit : runRaw k f = some b) :
    b = true ↔ f.Satisfiable := by
  obtain ⟨g,parsed,decided⟩ := Option.bind_eq_some_iff.mp hit
  rw [run_exact decided]
  constructor
  · rintro ⟨a,fit⟩
    obtain ⟨model,sat,_⟩ := (compileVisible_exact f parsed a).mp fit
    exact ⟨model,sat⟩
  · rintro ⟨a,sat⟩
    exact ⟨a,(compileVisible_exact f parsed a).mpr ⟨a,sat,fun _ _ => rfl⟩⟩

theorem runRaw_poly (k : Nat) : ComputableInPolyTime (runRaw k) C O := by
  have machine := optionElimWithInput (body := fun (_ : CNF Nat) g => run k g)
    compileVisible_poly (const none) ((run_poly k).comp (snd C S))
  exact machine.of_enc_eq (fun f => by unfold runRaw; cases compileVisible f <;> rfl)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
