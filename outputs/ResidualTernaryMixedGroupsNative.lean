import ResidualTernaryMixedGroups
import ResidualTernaryMixedRelationNative

namespace CanonicalResidual.TernaryMixedRelation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AffineAbsorption (State)
open AffineScopedShortening (Scope labels)

private abbrev N := encNat
private abbrev B := encBool
private abbrev S := encPair N (encPair N N)
private abbrev F := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev P := encPoint
private abbrev T := encTable
private abbrev I := encCoordinate
private abbrev Q := encPair F S
private abbrev U := encPair XORSAT.encoding F
private abbrev E := PhaseJoin.AffineRows.encEqn
private abbrev O := encOption B

theorem distinct_poly : ComputableInPolyTime distinct S B := by
  let x := fst N (encPair N N)
  let rest := snd N (encPair N N)
  let y := rest.fst'
  let z := rest.snd'
  exact (bool_and' (bool_not.comp (decide_eq' x y))
    (bool_and' (bool_not.comp (decide_eq' x z)) (bool_not.comp (decide_eq' y z)))).of_enc_eq
    (fun p => by simp [distinct])

theorem scopes_poly : ComputableInPolyTime scopes F (encList S) := by
  have single := (AffineScopedShortening.options_poly S).comp AffineScopedShortening.support_poly
  have keys := flatMapWithInput (f := fun (_ : CNF Nat) r => (scopeOf r).toList) (id' (encIn := F))
    (single.comp (snd F R))
  have raw := ((filter distinct_poly).comp (AutarkyProfile.dedup_poly S)).comp keys
  exact raw.of_enc_eq (fun f => by simp only [scopes,Function.comp_apply,AffineScopedShortening.flatMap_options])

private theorem admitted_poly : ComputableInPolyTime admitted R B := by
  have result := optionElimWithInput (body := fun (_ : Clause Nat) s => distinct s)
    AffineScopedShortening.support_poly (const (encOut := B) false) (distinct_poly.comp (snd R S))
  exact result.of_enc_eq (fun r => by
    change B ((scopeOf r).any distinct) = B ((scopeOf r).elim false distinct)
    cases scopeOf r <;> rfl)

private theorem residualRows_poly : ComputableInPolyTime residualRows F F :=
  filter (bool_not.comp admitted_poly)

theorem groupRows_poly : ComputableInPolyTime (fun p : CNF Nat × Scope => groupRows p.1 p.2) Q F := by
  let q := fst Q R
  let row := snd Q R
  have matchKey := beq (AffineScopedShortening.support_poly.comp row) ((optionSome S).comp q.snd')
  exact filterWithInput (test := fun (p : CNF Nat × Scope) r => scopeOf r == some p.2) (fst F S) matchKey

private theorem liftPoint_poly : ComputableInPolyTime (fun q : (Scope × Point) × Nat => liftPoint q.1.1 q.1.2 q.2)
    (encPair (encPair S P) N) B := by
  let input := fst (encPair S P) N
  let n := snd (encPair S P) N
  let names := input.fst'
  let values := input.snd'
  have machine := (decide_eq' n names.fst').ite values.fst'
    ((decide_eq' n names.snd'.fst').ite values.snd'.fst' values.snd'.snd')
  exact machine.of_enc_eq (fun p => by
    by_cases x : p.2 = p.1.1.1 <;> by_cases y : p.2 = p.1.1.2.1 <;> simp [liftPoint,x,y])

private theorem localEval_poly : ComputableInPolyTime
    (fun p : (Scope × Point) × CNF Nat => p.2.eval (liftPoint p.1.1 p.1.2))
    (encPair (encPair S P) F) B := by
  let names := encPair S P
  let ctx := encPair names F
  let rowInput := encPair ctx R
  let head := fst rowInput L
  let lit := snd rowInput L
  have bit := liftPoint_poly.comp (head.fst'.fst'.prod lit.fst')
  have good : ComputableInPolyTime (fun q : (((Scope × Point) × CNF Nat) × Clause Nat) × Literal Nat =>
      q.2.eval (liftPoint q.1.1.1.1 q.1.1.1.2)) (encPair rowInput L) B := beq bit lit.snd'
  have row := anyWithInput (test := fun (q : ((Scope × Point) × CNF Nat) × Clause Nat) (l : Literal Nat) =>
    l.eval (liftPoint q.1.1.1 q.1.1.2)) (snd ctx R) good
  exact allWithInput (test := fun (q : (Scope × Point) × CNF Nat) r => r.eval (liftPoint q.1.1 q.1.2))
    (snd names F) row

private def tableOf (p : Scope × CNF Nat) : Table := points.filter fun q => p.2.eval (liftPoint p.1 q)

private theorem tableOf_poly : ComputableInPolyTime tableOf (encPair S F) T := by
  let args := fst (encPair S F) P
  let point := snd (encPair S F) P
  have bit := localEval_poly.comp ((args.fst'.prod point).prod args.snd')
  exact filterWithInput (test := fun (p : Scope × CNF Nat) q => p.2.eval (liftPoint p.1 q))
    (const (encOut := T) points) bit

theorem modelTable_poly : ComputableInPolyTime (fun p : CNF Nat × Scope => modelTable p.1 p.2) Q T :=
  tableOf_poly.comp ((snd F S).prod groupRows_poly)

private theorem nameAt_poly : ComputableInPolyTime (fun p : Scope × Coordinate => nameAt p.1 p.2)
    (encPair S I) N := by
  let s := fst S I
  let i := snd S I
  have machine := (decide_eq' i (const (encOut := I) 0)).ite s.fst'
    ((decide_eq' i (const (encOut := I) 1)).ite s.snd'.fst' s.snd'.snd')
  exact machine.of_enc_eq (fun p => by by_cases z : p.2 = 0 <;> by_cases o : p.2 = 1 <;> simp [nameAt,z,o])

theorem relabelRows_poly : ComputableInPolyTime (fun p : Scope × CNF Coordinate => relabelRows p.1 p.2)
    (encPair S encLocalCNF) F := by
  let rowArg := encPair S encLocalRow
  let p := fst rowArg encLocalLit
  let l := snd rowArg encLocalLit
  have lit : ComputableInPolyTime (fun p : (Scope × Clause Coordinate) × Literal Coordinate =>
      (nameAt p.1.1 p.2.1,p.2.2)) (encPair rowArg encLocalLit) L :=
    (nameAt_poly.comp (p.fst'.prod l.fst')).prod l.snd'
  have one := mapWithInput (f := fun (p : Scope × Clause Coordinate) (l : Literal Coordinate) => (nameAt p.1 l.1,l.2))
    (snd S encLocalRow) lit
  let q := fst (encPair S encLocalCNF) encLocalRow
  let r := snd (encPair S encLocalCNF) encLocalRow
  exact mapWithInput (f := fun (p : Scope × CNF Coordinate) r => r.map (fun l => (nameAt p.1 l.1,l.2)))
    (snd S encLocalCNF) (one.comp (q.fst'.prod r))

private theorem row_poly : ComputableInPolyTime (fun p : Scope × Bool => (⟨labels p.1,p.2⟩ : AffineEquation Nat))
    (encPair S B) E := by
  let s := fst S B
  have ns := cons' s.fst' (cons' s.snd'.fst' (cons' s.snd'.snd' (const (encOut := encList N) [])))
  exact encAffineEquation_mk_polyTime N ns (snd S B)

private abbrev Process := (CNF Nat × Scope) × Table
private abbrev D := encPair Q T

private def compiled (p : Process × Option Bool) : State :=
  (p.2.toList.map (fun b => ⟨labels p.1.1.2,b⟩),relabelRows p.1.1.2 (output p.1.2 p.2))

private theorem compiled_poly : ComputableInPolyTime compiled (encPair D O) U := by
  let p := fst D O
  let choice := snd D O
  let s := p.fst'.snd'
  let build := output_poly.comp (p.snd'.prod choice)
  have ordinary := relabelRows_poly.comp (s.prod build)
  let input := encPair D O
  let carry := fst input B
  have choices := (AffineScopedShortening.options_poly B).comp choice
  have equations := mapWithInput (f := fun (p : Process × Option Bool) (b : Bool) =>
    (⟨labels p.1.1.2,b⟩ : AffineEquation Nat)) choices
    (row_poly.comp (carry.fst'.fst'.snd'.prod (snd input B)))
  exact equations.prod ordinary

theorem localState_poly : ComputableInPolyTime (fun p : CNF Nat × Scope => localState p.1 p.2) Q U := by
  have received := mode_poly.comp (snd Q T)
  have pass := (const (encOut := XORSAT.encoding) []).prod (groupRows_poly.comp (fst Q T))
  have done := optionElimWithInput (body := fun (p : Process) c => compiled (p,c)) received pass compiled_poly
  exact (done.comp (id'.prod modelTable_poly)).of_enc_eq (fun q => by
    change U (localState q.1 q.2) = U ((mode (modelTable q.1 q.2)).elim ([],groupRows q.1 q.2)
      (fun c => compiled ((q,modelTable q.1 q.2),c)))
    cases h : mode (modelTable q.1 q.2) <;> simp [localState,h,compiled])

private def grouped (f : CNF Nat) : List State := (scopes f).map (localState f)

private theorem grouped_poly : ComputableInPolyTime grouped F (encList U) :=
  mapWithInput (f := localState) scopes_poly localState_poly

theorem prepare_poly : ComputableInPolyTime prepare F U := by
  let G := XORSAT.encoding
  let gs := snd F (encList U)
  have equations := ((flatten E).comp (map (fst G F))).comp gs
  have ordinary := ((flatten R).comp (map (snd G F))).comp gs
  have render := equations.prod (listAppend' (residualRows_poly.comp (fst F (encList U))) ordinary)
  exact (render.comp (id'.prod grouped_poly)).of_enc_eq (fun f => by
    simp only [prepare,grouped,Function.comp_apply,List.flatten_eq_flatMap,List.flatMap_map,id_eq]
    rfl)

theorem attempt_poly : ComputableInPolyTime attempt F O := by
  have limit : ComputableInPolyTime (fun f : CNF Nat => f.length) F encUnary := length_list R
  exact ComputableInPolyTime.comp (encIn := F) (encMid := encPair encUnary U) (encOut := O)
    BinaryFrameMonomials.SharedProjection.solve_poly (limit.prod prepare_poly)

theorem decideCNF_poly (fallbackCap : Nat) : ComputableInPolyTime (decideCNF fallbackCap) F O :=
  optionElimWithInput (body := fun (_ : CNF Nat) b => some b) attempt_poly
    (BinaryFrameMonomials.SharedProjection.Orientation.decideCNF_poly fallbackCap)
    ((optionSome B).comp (snd F B))

end CanonicalResidual.TernaryMixedRelation
