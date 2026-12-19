import ResidualChoiceDeficitReserve
import ResidualChoiceCapacityNative
import ResidualTransversalClassRelaxationNative

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit

open ConflictTransversal ConflictTransversal.ClassRelaxation
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev Q := ClassRelaxation.encInput
private abbrev V := encVertex
private abbrev R := encList V
private abbrev L := encOptionLabel
private abbrev LS := encList L
private abbrev C := encSum encNat V
private abbrev EC := encPair encUnary BatchBinary.encLit
private abbrev ECR := encList EC
private abbrev MB := encPair encUnary L
private abbrev MBS := encList MB
private abbrev E := encPair MB MB
private abbrev ES := encList E
private abbrev ESS := encList ES
private abbrev D := encPair R encUnary
private abbrev Ed := encPair V V

theorem ticket_poly : ComputableInPolyTime ticket encUnary EC :=
  (const 0).prod (unary_to_binary.prod (const false))

theorem code_poly : ComputableInPolyTime code C EC := by
  have left : ComputableInPolyTime (fun v : Nat => (1,v,false)) encNat EC :=
    (const 1).prod (id'.prod (const false))
  have right : ComputableInPolyTime (fun p : Vertex => (p.1+1,p.2,true)) V EC :=
    (unary_add' (fst encUnary encUnary) (const 1)).prod
      ((unary_to_binary.comp (snd encUnary encUnary)).prod (const true))
  exact (sumElim left right).of_enc_eq (fun c => by cases c <;> rfl)

theorem blocked_poly : ComputableInPolyTime
    (fun p : Input × (Vertex × Vertex) => blocked p.1 p.2.1 p.2.2) (encPair Q Ed) encBool := by
  let edges := (fst Q Ed).fst'.snd'
  let pair := snd Q Ed
  exact bool_or' (contains edges pair) (contains edges (pair.snd'.prod pair.fst'))

theorem menu_poly : ComputableInPolyTime (fun p : Input × List Vertex => menu p.1 p.2)
    (encPair Q R) LS := by
  let data := fst (encPair Q R) L
  let item := (snd (encPair Q R) L).fst'
  have tested := bool_not.comp (blocked_poly.comp (data.fst'.prod (item.prod item)))
  exact filterWithInput (test := fun (p : Input × List Vertex) (x : OptionLabel) =>
    p.2.contains x.1 && !blocked p.1 x.1 x.1)
    (fst Q R).snd' (bool_and' (contains data.snd' item) tested)

private theorem real_poly : ComputableInPolyTime (fun p : Input × List Vertex =>
    (menu p.1 p.2).map (code ∘ Prod.snd)) (encPair Q R) ECR :=
  (ComputableInPolyTime.map (code_poly.comp (snd V C))).comp menu_poly

private theorem credits_poly : ComputableInPolyTime credits encUnary ECR :=
  (ComputableInPolyTime.map ticket_poly).comp (ComputableInPolyTime.range)

theorem padded_poly : ComputableInPolyTime (fun p : Input × Nat => padded p.1 p.2)
    (encPair Q encUnary) (encList ECR) := by
  let data := fst (encPair Q encUnary) R
  let row := snd (encPair Q encUnary) R
  have build := (credits_poly.comp data.snd').listAppend' (real_poly.comp (data.fst'.prod row))
  exact mapWithInput (f := fun (p : Input × Nat) (row : List Vertex) =>
    credits p.2 ++ (menu p.1 row).map (code ∘ Prod.snd))
    (fst Q encUnary).fst'.fst' build

theorem within_poly : ComputableInPolyTime (fun p : Input × Nat => within p.1 p.2)
    (encPair Q encUnary) encBool := SemanticSupport.ChoiceMatching.decideMatch_poly.comp padded_poly

theorem measure_query_poly : ComputableInPolyTime (fun p : Input × Nat => measure p.1 p.2)
    (encPair Q encUnary) (encOption encUnary) := by
  let data := encPair Q encUnary
  have values := unary_range' (unary_add' (snd Q encUnary) (const 1))
  have test := within_poly.comp ((fst data encUnary).fst'.prod (snd data encUnary))
  exact findWithInput (test := fun (p : Input × Nat) k => within p.1 k) values test

theorem measure_poly (cap : Nat) : ComputableInPolyTime (fun q => measure q cap) Q (encOption encUnary) :=
  findWithInput (test := within) (const (List.range (cap+1))) within_poly

theorem marked_poly : ComputableInPolyTime marked Q MBS := by
  let data := fst Q D
  let row := snd Q D
  have choices := menu_poly.comp (data.prod row.fst')
  have attach := ((fst (encPair Q D) L).snd'.snd').prod (snd (encPair Q D) L)
  have here := mapWithInput (f := fun (p : Input × (List Vertex × Nat)) item => (p.2.2,item)) choices attach
  have rows := (fst (encList R) (encList Ed)).comp (fst (encInstance V) LS)
  exact flatMapWithInput (f := fun (q : Input) (r : List Vertex × Nat) => (menu q r.1).map (r.2,·))
    ((zipIdx R).comp rows) here

private theorem candidate_poly : ComputableInPolyTime
    (fun p : (Input × Mark) × Mark => candidate p.1.1 p.1.2 p.2) (encPair (encPair Q MB) MB) encBool := by
  let data := fst (encPair Q MB) MB
  let x := data.snd'
  let y := snd (encPair Q MB) MB
  have sep := unary_lt' x.fst' y.fst'
  have same := beq x.snd'.snd' y.snd'.snd'
  have openEdge := bool_not.comp (blocked_poly.comp (data.fst'.prod (x.snd'.fst'.prod y.snd'.fst')))
  exact bool_and' (bool_and' sep same) openEdge

theorem pool_poly : ComputableInPolyTime pool Q ES := by
  let board := encPair Q MBS
  let ctx := encPair board MB
  let a := fst ctx MB
  let b := snd ctx MB
  have query := (a.fst'.fst'.prod a.snd').prod b
  have sub := filterWithInput (test := fun (p : (Input × List Mark) × Mark) y => candidate p.1.1 p.2 y)
    (fst board MB).snd' (candidate_poly.comp query)
  have pairs := mapWithInput (f := fun (p : (Input × List Mark) × Mark) y => (p.2,y)) sub (a.snd'.prod b)
  have raw := flatMapWithInput (f := fun (p : Input × List Mark) x => (p.2.filter (candidate p.1 x)).map (x,·))
    (snd Q MBS) pairs
  exact (AutarkyProfile.dedup_poly E).comp (raw.comp (id'.prod marked_poly))

private theorem consumed_poly : ComputableInPolyTime consumed ES (encList C) :=
  ComputableInPolyTime.map (fst MB MB).snd'.snd'

private theorem occupied_poly : ComputableInPolyTime occupied ES (encList encUnary) := by
  let e := snd ES E
  have pair := cons' e.fst'.fst' (cons' e.snd'.fst' (const []))
  have iso := flatMapWithInput (f := fun (_ : Plan) e => [e.1.1,e.2.1]) id' pair
  exact iso.of_enc_eq (fun es => by simp [occupied,pins,List.map_flatMap])

theorem distinct_poly {A : Type} [DecidableEq A] (e : A ↪ List Bool) :
    ComputableInPolyTime (distinctList (A := A)) (encList e) encBool :=
  beq ((length_list e).comp (AutarkyProfile.dedup_poly e)) (length_list e)

theorem clean_poly : ComputableInPolyTime clean ES encBool :=
  bool_and' ((distinct_poly encUnary).comp occupied_poly) ((distinct_poly C).comp consumed_poly)

private theorem reserveRow_poly : ComputableInPolyTime
    (fun p : (Input × Plan) × (List Vertex × Nat) => reserveRow p.1.1 p.1.2 p.2)
    (encPair (encPair Q ES) D) ECR := by
  let outer := encPair (encPair Q ES) D
  let data := fst (encPair Q ES) D
  let row := snd (encPair Q ES) D
  have occupiedNow := contains (occupied_poly.comp data.snd') row.snd'
  have pin := cons' (ticket_poly.comp row.snd') (const [])
  let ctx := fst outer L
  let x := snd outer L
  have keep := bool_not.comp (contains (consumed_poly.comp ctx.fst'.snd') x.snd')
  have leftovers := filterWithInput (test := fun (p : (Input × Plan) × (List Vertex × Nat)) (x : OptionLabel) =>
    !(consumed p.1.2).contains x.2) (menu_poly.comp (data.fst'.prod row.fst')) keep
  have real := (ComputableInPolyTime.map (code_poly.comp (snd V C))).comp leftovers
  exact occupiedNow.ite pin real

theorem reserved_poly : ComputableInPolyTime (fun p : Input × Plan => reserved p.1 p.2)
    (encPair Q ES) (encList ECR) := by
  have indexed := (zipIdx R).comp (fst Q ES).fst'.fst'
  exact mapWithInput (f := fun p row => reserveRow p.1 p.2 row) indexed reserveRow_poly

private theorem testPlan_poly : ComputableInPolyTime (fun p : Input × Plan => testPlan p.1 p.2)
    (encPair Q ES) encBool := by
  have matched := SemanticSupport.ChoiceMatching.decideMatch_poly.comp reserved_poly
  have test := (clean_poly.comp (snd Q ES)).ite matched (const false)
  exact test.of_enc_eq (fun p => by cases h : clean p.2 <;> simp [testPlan,h])

private theorem guesses_poly (d : Nat) : ComputableInPolyTime (fun es => guesses es d) ES ESS := by
  induction d with
  | zero => exact const [[]]
  | succ d ih =>
    let input := fst ES E
    let ctx := fst (encPair ES E) ES
    have tails := ih.comp input
    have attach := cons' ctx.snd' (snd (encPair ES E) ES)
    have branch := mapWithInput (f := fun (p : Plan × Pair) tail => p.2 :: tail) tails attach
    exact flatMapWithInput (f := fun es e => (guesses es d).map (e :: ·)) id' branch

theorem searchWith_poly (d : Nat) : ComputableInPolyTime (fun p : Input × List Pair => searchWith p.1 p.2 d)
    (encPair Q ES) encBool := by
  let board := encPair Q ES
  let candidates := snd Q ES
  have short := unary_lt' ((length_list E).comp candidates) (const d)
  have test := testPlan_poly.comp ((fst board ES).fst'.prod (snd board ES))
  have enumerate := anyWithInput (test := fun (p : Input × Plan) plan => testPlan p.1 plan)
    ((guesses_poly d).comp candidates) test
  exact (short.ite (const false) enumerate).of_enc_eq (fun q => by simp [searchWith,decide_eq_true_eq])

theorem search_poly (d : Nat) : ComputableInPolyTime (fun q => search q d) Q encBool :=
  (searchWith_poly d).comp (id'.prod pool_poly)

private def boundedSearch (run : Input → Nat → Bool) : Nat → Input → Nat → Bool
  | 0, q, d => (d == 0) && run q 0
  | cap+1, q, d => if d == cap+1 then run q (cap+1) else boundedSearch run cap q d

private theorem boundedSearch_exact (run : Input → Nat → Bool) (cap : Nat) (q : Input) (d : Nat) (h : d ≤ cap) :
    boundedSearch run cap q d = run q d := by
  induction cap with
  | zero =>
    have eq : d = 0 := by omega
    simp [boundedSearch,eq]
  | succ cap ih =>
    by_cases eq : d = cap + 1
    · simp [boundedSearch,eq]
    · simpa [boundedSearch,eq] using ih (by omega)

private theorem dispatch_poly {run : Input → Nat → Bool} (cap : Nat)
    (native : ∀ d, ComputableInPolyTime (fun q => run q d) Q encBool) : ComputableInPolyTime
    (fun p : Input × Nat => boundedSearch run cap p.1 p.2) (encPair Q encUnary) encBool := by
  let q := fst Q encUnary
  let d := snd Q encUnary
  induction cap with
  | zero => exact bool_and' (beq d (const 0)) ((native 0).comp q)
  | succ cap ih => exact (beq d (const (cap+1))).ite ((native (cap+1)).comp q) ih

theorem measured_poly {run : Input → Nat → Bool} (cap : Nat)
    (native : ∀ d, ComputableInPolyTime (fun q => run q d) Q encBool) :
    ComputableInPolyTime (fun q => (measure q cap).map (run q)) Q (encOption encBool) := by
  have dispatch := optionMapWithInput (f := boundedSearch run cap) (measure_poly cap) (dispatch_poly cap native)
  refine dispatch.of_enc_eq (fun q => congrArg (encOption encBool) ?_)
  cases found : measure q cap with
  | none => simp
  | some d =>
    have hit : d < cap+1 := List.mem_range.mp (List.mem_of_find?_eq_some found)
    simp [boundedSearch_exact run cap q d (by omega)]

/-- One uniform program per fixed cap. All scans and all matching instances are charged. -/
theorem solve_poly (cap : Nat) : ComputableInPolyTime (solve cap) Q (encOption encBool) :=
  measured_poly cap search_poly

def solveThreeSAT (cap : Nat) (f : CNF Nat) : Option Bool := solve cap (ClassRelaxation.fromThreeSAT f)

theorem solveThreeSAT_exact {cap : Nat} {f : CNF Nat} {b : Bool} (hit : solveThreeSAT cap f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  (solve_sound (ClassRelaxation.fromThreeSAT_shape f) hit).trans (ClassRelaxation.fromThreeSAT_exact f).symm

theorem solveThreeSAT_poly (cap : Nat) : ComputableInPolyTime (solveThreeSAT cap) encCNF (encOption encBool) :=
  (solve_poly cap).comp ClassRelaxation.fromThreeSAT_poly

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit
