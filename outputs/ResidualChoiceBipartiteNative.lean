import ResidualChoiceBipartite
import ResidualNAESharedSelectorsNative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length

/-! Native costs for recovering the row graph, testing its orientations, and printing witnesses. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open NAE.SharedSelectors (compile compile_poly keys keys_poly extend placeholder)

private abbrev Lit := Literal Nat
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev V := encList encNat
private abbrev H := encList V
private abbrev E := encPair encNat encNat
private abbrev ES := encList E
private abbrev A := ParityReach.encEdges
private abbrev M := ParityReach.encMark
private abbrev MS := ParityReach.encMarks
private abbrev K := encPair L L
private abbrev KS := encList K
private abbrev EncContext := encPair H (encPair ES A)
private abbrev EncChoice := encPair ES (encPair H H)
private abbrev EncSchedule := encPair encBool encNat
private abbrev EncIndex := encPair V encUnary

private theorem default_poly {T : Type} (enc : T ↪ List Bool) (value : T) :
    ComputableInPolyTime (fun o : Option T => o.getD value) (encOption enc) enc :=
  (optionElimWithInput (body := fun _ x => x) id' (const value) (snd (encOption enc) enc)).of_enc_eq
    (fun o => by cases o <;> rfl)

private theorem singletonOption_poly :
    ComputableInPolyTime (Option.toList : Option Nat → List Nat) (encOption encNat) V :=
  (optionElimWithInput (body := fun _ x => [x]) id' (const [])
    (cons' (snd (encOption encNat) encNat) (const []))).of_enc_eq (fun o => by cases o <;> rfl)

private theorem adjacent_poly :
    ComputableInPolyTime (fun p : Edges × Edge => adjacent p.1 p.2.1 p.2.2)
      (encPair ES E) encBool := by
  let es := fst ES E
  let pair := snd ES E
  let direct := contains es pair
  let swapped := contains es (pair.snd'.prod pair.fst')
  exact (direct.ite (const true) swapped).of_enc_eq (fun ⟨es,⟨x,y⟩⟩ => by
    change encBool (es.contains (x,y) || es.contains (y,x)) =
      encBool (if es.contains (x,y) then true else es.contains (y,x))
    cases es.contains (x,y) <;> rfl)

private theorem allowed_poly :
    ComputableInPolyTime (fun p : (Edges × Row) × Nat => allowed p.1.1 p.1.2 p.2)
      (encPair (encPair ES V) encNat) encBool := by
  let base := encPair (encPair ES V) encNat
  let prior := fst base encNat
  let x := snd base encNat
  let y := prior.snd'
  exact allWithInput (fst (encPair ES V) encNat).snd'
    (bool_not.comp (adjacent_poly.comp (prior.fst'.fst'.prod (x.prod y))))

private theorem pick_poly :
    ComputableInPolyTime (fun p : (Edges × Row) × Row => pick p.1.1 p.1.2 p.2)
      (encPair (encPair ES V) V) (encOption encNat) := by
  let base := encPair (encPair ES V) V
  exact findWithInput (snd (encPair ES V) V)
    (allowed_poly.comp ((fst base encNat).fst'.prod (snd base encNat)))

private theorem greedy_poly :
    ComputableInPolyTime (fun p : (Edges × Row) × Rows => greedy p.1.1 p.1.2 p.2)
      (encPair (encPair ES V) H) V := by
  let base := encPair (encPair ES V) H
  let per := singletonOption_poly.comp (pick_poly.comp ((fst base V).fst'.prod (snd base V)))
  exact flatMapWithInput (snd (encPair ES V) H) per

private theorem lock_poly :
    ComputableInPolyTime (fun p : Rows × Nat => lock p.1 p.2) (encPair H encNat) V := by
  let base := encPair H encNat
  have per : ComputableInPolyTime (fun p : (Rows × Nat) × Row => p.2.getD p.1.2 0)
      (encPair base V) encNat :=
    (listGetD_binary (encA := encNat) 0 (snd base V) (fst base V).snd').of_enc_eq
      (fun _ => by simp [List.getD_eq_getElem?_getD])
  exact mapWithInput (f := fun (p : Rows × Nat) r => r.getD p.2 0) (fst H encNat) per

private theorem coversPosition_poly :
    ComputableInPolyTime (fun p : Rows × Nat => coversPosition p.1 p.2) (encPair H encNat) encBool := by
  let base := encPair H encNat
  exact allWithInput (fst H encNat) (binary_lt' (fst base V).snd'
    ((length_list_binary encNat).comp (snd base V)))

set_option maxHeartbeats 700000 in
private theorem trial_poly :
    ComputableInPolyTime (fun p : Choices × Nat => trial p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair EncChoice encNat) (encOption V) := by
  let state := fst EncChoice encNat
  let j := snd EncChoice encNat
  let left := state.snd'.fst'
  let right := state.snd'.snd'
  let bind := left.prod j
  let chosen := lock_poly.comp bind
  let extra := greedy_poly.comp ((state.fst'.prod chosen).prod right)
  let count := length_list V
  let full := decide_eq' ((length_list encNat).comp extra) (count.comp right)
  have added := (optionSome V).comp (listAppend' chosen extra)
  exact ((coversPosition_poly.comp bind).ite (full.ite added (const none)) (const none)).of_enc_eq
    (fun _ => by simp only [trial,Function.comp_apply,decide_eq_true_eq])

private theorem posRow_poly : ComputableInPolyTime (fun r : Clause Nat => !r.isEmpty && r.all Prod.snd)
    R encBool := by
  let signs := allWithInput (test := fun (_ : Clause Nat) (l : Lit) => l.2) id' (snd R L).snd'
  let nonempty := bool_not.comp (decide_eq' (length_list L) (const 0))
  exact (bool_and' nonempty signs).of_enc_eq (fun r => by cases r <;> simp)

private theorem choiceRows_poly : ComputableInPolyTime choiceRows C H :=
  (map (map (fst encNat encBool))).comp (filter posRow_poly)

private theorem isDenial_poly :
    ComputableInPolyTime (fun r : Clause Nat => decide (r.length = 2) && r.all (fun l => !l.2))
      R encBool := by
  let small := decide_eq' (length_list L) (const 2)
  let neg := allWithInput (test := fun (_ : Clause Nat) (l : Lit) => !l.2) id'
    (bool_not.comp (snd R L).snd')
  exact bool_and' small neg

private theorem denials_poly : ComputableInPolyTime denials C ES := by
  have loc (j : Nat) : ComputableInPolyTime (fun r : Clause Nat => (r.getD j (0,false)).1) R encNat :=
    (fst encNat encBool).comp ((listGetDWithInput id' (const j) (0,false)).of_enc_eq
      (fun _ => by simp [List.getD_eq_getElem?_getD]))
  exact (map ((loc 0).prod (loc 1))).comp (filter isDenial_poly)

private theorem owner_poly :
    ComputableInPolyTime (fun p : Rows × Nat => owner p.1 p.2) (encPair H encNat) encNat := by
  let base := encPair H encNat
  exact unary_to_binary.comp (findIdxWithInput (pred := fun (p : Rows × Nat) r => r.contains p.2)
    (fst H encNat) (contains (snd base V) (fst base V).snd'))

set_option maxHeartbeats 650000 in
private theorem rowGraph_poly :
    ComputableInPolyTime (fun p : Rows × Edges => rowGraph p.1 p.2) (encPair H ES) A := by
  let base := encPair H ES
  let src := fst base E
  let point := snd base E
  have add : ComputableInPolyTime (fun p : (Rows × Edges) × Edge => rowArc p.1.1 p.2)
      (encPair base E) ParityReach.encEdge :=
    (owner_poly.comp (src.fst'.prod point.fst')).prod
      ((owner_poly.comp (src.fst'.prod point.snd')).prod (const true))
  have arcs := mapWithInput (f := fun (p : Rows × Edges) e => rowArc p.1 e) (snd H ES) add
  let vertex := snd base ParityReach.encEdge
  let count := (length_list_binary V).comp (fst base ParityReach.encEdge).fst'
  have keep : ComputableInPolyTime (fun p : (Rows × Edges) × ParityReach.Edge => onRows p.1.1 p.2)
      (encPair base ParityReach.encEdge) encBool :=
    bool_and' (binary_lt' vertex.fst' count) (binary_lt' vertex.snd'.fst' count)
  exact (AutarkyProfile.dedup_poly ParityReach.encEdge).comp (filterWithInput arcs keep)

private theorem context_poly : ComputableInPolyTime context C EncContext := by
  let prepared := choiceRows_poly.prod denials_poly
  let pairs := (fst H ES).prod ((snd H ES).prod rowGraph_poly)
  exact pairs.comp prepared

private theorem side_poly :
    ComputableInPolyTime (fun p : (List ParityReach.Mark × Rows) × Bool => side p.1.1 p.1.2 p.2)
      (encPair (encPair MS H) encBool) H := by
  let base := encPair (encPair MS H) encBool
  let state := fst base EncIndex
  let row := snd base EncIndex
  let flag := state.snd'
  let i := unary_to_binary.comp row.snd'
  let marked := state.fst'.fst'
  have yes := contains marked (i.prod flag)
  have listed := (zipIdx V).comp ((fst (encPair MS H) encBool).snd')
  exact (map (fst V encUnary)).comp (filterWithInput listed yes)

private theorem play_poly :
    ComputableInPolyTime (fun p : Choices × Schedule => play p.1 p.2)
      (encPair EncChoice EncSchedule) (encOption V) := by
  let state := fst EncChoice EncSchedule
  let s := snd EncChoice EncSchedule
  let original := trial_poly.comp (state.prod s.snd')
  let swapped := trial_poly.comp
    ((state.fst'.prod (state.snd'.snd'.prod state.snd'.fst')).prod s.snd')
  exact (s.fst'.ite swapped original).of_enc_eq (fun _ => rfl)

private theorem choose_poly : ComputableInPolyTime choose EncChoice V := by
  let encTry := encOption V
  let encTries := encList encTry
  have offered := mapWithInput (const schedules) play_poly
  have first := findWithInput (test := fun (_ : List (Option Row)) o => o.isSome) id'
    ((snd encTries encTry).optionIsSome)
  exact default_poly V [] |>.comp ((default_poly encTry none).comp (first.comp offered))

set_option maxHeartbeats 700000 in
private theorem visit_poly :
    ComputableInPolyTime (fun p : Context × Nat => visit p.1 p.2)
      (encPair EncContext encNat) V := by
  let base := encPair EncContext encNat
  let p := fst EncContext encNat
  let i := snd EncContext encNat
  have seeds := cons' (i.prod (const (encOut := encBool) false)) (const (encOut := MS) [])
  let see := ParityReach.anchored_poly.comp (p.snd'.snd'.prod seeds)
  let original := fst base M
  let found := snd base M
  have ok : ComputableInPolyTime
      (fun q : (Context × Nat) × ParityReach.Mark => decide (q.1.2 ≤ q.2.1))
      (encPair base M) encBool :=
    (bool_not.comp (binary_lt' found.fst' original.snd')).of_enc_eq (fun _ => by
      apply congrArg encBool
      apply Bool.eq_iff_iff.mpr
      simp)
  let root := allWithInput (test := fun (p : Context × Nat) m => decide (p.2 ≤ m.1)) see ok
  let sides := see.prod p.fst'
  have split (b : Bool) : ComputableInPolyTime
      (fun q : Context × Nat => side (ParityReach.anchored (q.1.2.2,[(q.2,false)])) q.1.1 b)
      base H :=
    side_poly.comp (sides.prod (const b))
  have trial := choose_poly.comp (p.snd'.fst'.prod ((split false).prod (split true)))
  exact (root.ite trial (const [])).of_enc_eq (fun _ => rfl)

private theorem candidate_poly : ComputableInPolyTime candidate C V := by
  let rs := (zipIdx V).comp (fst H (encPair ES A))
  let i := unary_to_binary.comp (snd EncContext EncIndex).snd'
  have per := visit_poly.comp ((fst EncContext EncIndex).prod i)
  exact (flatMapWithInput (f := fun (p : Context) (q : Row × Nat) => visit p q.2) rs per).comp
    context_poly

theorem verifies_poly :
    ComputableInPolyTime (fun p : CNF Nat × Row => verifies p.1 p.2) (encPair C V) encBool := by
  let input := encPair C V
  have width : ComputableInPolyTime NAE.SharedSelectors.widthCheck C encBool :=
    allWithInput id' (unary_le' ((length_list L).comp (snd C R)) (const 3))
  have eval := CNF.computableInPolyTime_eval (encV := encNat)
    (σ := fun (p : CNF Nat × Row) => p.2.contains) (fst C V)
    (contains (fst input encNat).snd' (snd input encNat))
  exact bool_and' (width.comp (fst C V)) eval

theorem solve_poly : ComputableInPolyTime solve C (encOption V) := by
  let input := id'.prod candidate_poly
  let checked := verifies_poly.comp input
  exact (checked.ite ((optionSome V).comp candidate_poly) (const none)).of_enc_eq (fun _ => rfl)

private theorem liftTest_poly :
    ComputableInPolyTime
      (fun p : (List NAE.SharedSelectors.Key × Row) × Nat => extend (p.1.2.contains ·) p.1.1 p.2)
      (encPair (encPair KS V) encNat) encBool := by
  let input := encPair (encPair KS V) encNat
  let q := fst (encPair KS V) encNat
  let v := snd (encPair KS V) encNat
  let even := decide_eq' (binary_mod' v (const 2)) (const 0)
  let one := decide_eq' v (const 1)
  let original := contains q.snd' (binary_div' v (const 2))
  let i := binary_div' (binary_sub' v (const 3)) (const 2)
  let p := listGetD_binary (encA := K) (placeholder,placeholder) q.fst' i
  have eval : ComputableInPolyTime
      (fun p : Row × Lit => p.2.eval (p.1.contains ·)) (encPair V L) encBool := by
    let lit := snd V L
    exact beq (contains (fst V L) lit.fst') lit.snd'
  let a := eval.comp (q.snd'.prod p.fst')
  let b := eval.comp (q.snd'.prod p.snd')
  let gate := bool_not.comp (a.ite (const true) b)
  have eqBool (x y : Bool) : (x == y) = decide (x = y) := by
    cases x <;> cases y <;> rfl
  exact (even.ite original (one.ite (const false) gate)).of_enc_eq (fun p => by
    by_cases e : p.2 % 2 = 0 <;> by_cases o : p.2 = 1 <;>
      simp [extend,e,o,List.getD_eq_getElem?_getD,Literal.eval]
    simp only [eqBool])

private theorem liftWitness_poly :
    ComputableInPolyTime (fun p : CNF Nat × Row => liftWitness p.1 p.2)
      (encPair C V) V := by
  let view := encPair C V
  let src := fst C V
  let assigned := snd C V
  let state := fst view encNat
  let v := snd view encNat
  let names := (CNF.computableInPolyTime_distinctVars encNat).comp (compile_poly.comp src)
  have test := liftTest_poly.comp (((keys_poly.comp state.fst').prod state.snd').prod v)
  exact filterWithInput names test

theorem solveCut_poly : ComputableInPolyTime solveCut C (encOption V) :=
  (optionElimWithInput (body := fun f xs => some (liftWitness f xs)) solve_poly
    (const none) ((optionSome V).comp liftWitness_poly)).of_enc_eq (fun f => by
      cases h : solve f <;> simp [solveCut,h])

end CanonicalResidual.ProjectionWidth.ChoiceBipartite
