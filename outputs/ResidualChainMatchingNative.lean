import ResidualChainMatching
import ResidualQuarticUnitSimulationEntry

namespace CanonicalResidual.ChainMatching

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SemanticSupport.ChoiceMatching (Choice Lists decideMatch_poly)

set_option maxHeartbeats 520000

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev C := encCNF
private abbrev E := encPair N (encPair N N)
private abbrev Es := encList E
private abbrev W := encPair Es Ns
private abbrev S := encPair N Ns
private abbrev K := encPair W N
private abbrev Ds := encList Ns
private abbrev V := encPair U L
private abbrev Ms := encList (encList V)

private theorem optionList_poly {A : Type} (e : A ↪ List Bool) :
    ComputableInPolyTime (fun o : Option A => o.toList) (encOption e) (encList e) := by
  let one := cons' (snd (encOption e) e) (const (encOut := encList e) [])
  exact (optionElimWithInput (body := fun (_ : Option A) x => [x])
    (id' (encIn := encOption e)) (const (encOut := encList e) []) one).of_enc_eq (fun o => by cases o <;> rfl)

theorem readEdge_poly : ComputableInPolyTime readEdge R (encOption E) := by
  let get (i : Nat) := listGetDWithInput (id' (encIn := R)) (const (encOut := U) i) (0,false)
  let u := get 0
  let x := get 1
  let v := get 2
  have lengthThree := decide_eq' (length_list L) (const (encOut := U) 3)
  have signs := bool_and' (bool_not.comp u.snd') (bool_and' x.snd' v.snd')
  have read := (optionSome E).comp (u.fst'.prod (x.fst'.prod v.fst'))
  apply ((bool_and' lengthThree signs).ite read (const none)).of_enc_eq
  intro r
  rcases r with _ | ⟨⟨u,b⟩,_ | ⟨⟨x,c⟩,_ | ⟨⟨v,d⟩,rest⟩⟩⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> cases c <;> rfl
  · cases rest with
    | nil => cases b <;> cases c <;> cases d <;> rfl
    | cons t ts => cases b <;> cases c <;> cases d <;> rfl

theorem readUnit_poly (b : Bool) : ComputableInPolyTime (readUnit b) R (encOption N) := by
  let first := listGetDWithInput (id' (encIn := R)) (const (encOut := U) 0) (0,false)
  let len := decide_eq' (length_list L) (const (encOut := U) 1)
  let test := bool_and' len (beq first.snd' (const b))
  apply (test.ite ((optionSome N).comp first.fst') (const none)).of_enc_eq
  intro r
  rcases r with _ | ⟨⟨u,c⟩,_ | ⟨l,ls⟩⟩
  · rfl
  · cases b <;> cases c <;> rfl
  · rfl

private theorem flatten_options {A : Type} (e : A ↪ List Bool)
    (p : Clause Nat → Option A) (poly : ComputableInPolyTime p R (encOption e)) :
    ComputableInPolyTime (fun f : CNF Nat => f.filterMap p) C (encList e) :=
  ((flatten e).comp (ComputableInPolyTime.map ((optionList_poly e).comp poly))).of_enc_eq
    (fun _ => by rw [List.filterMap_eq_flatMap_toList]; rfl)

theorem network_poly : ComputableInPolyTime network C W :=
  (flatten_options E readEdge readEdge_poly).prod (flatten_options N (readUnit false) (readUnit_poly false))

theorem roots_poly : ComputableInPolyTime roots C Ns :=
  flatten_options N (readUnit true) (readUnit_poly true)

private theorem next_poly : ComputableInPolyTime (fun p : Network × Nat => next p.1 p.2) K (encOption E) := by
  have test : ComputableInPolyTime (fun p : (Network × Nat) × Edge => p.2.1 == p.1.2)
      (encPair K E) B := beq (snd K E).fst' (fst K E).snd'
  exact (findWithInput (test := fun (p : Network × Nat) (e : Edge) => e.1 == p.2)
    (fst W N).fst' test).of_enc_eq (fun _ => rfl)

private theorem sink_poly : ComputableInPolyTime (fun p : Network × Nat => p.1.2.contains p.2) K B :=
  contains (fst W N).snd' (snd W N)

private theorem walkStep_poly : ComputableInPolyTime (fun p : Network × Walk => walkStep p.1 p.2)
    (encPair W S) S := by
  let input := encPair W S
  let state := snd W S
  let query := (fst W S).prod state.fst'
  let found := next_poly.comp query
  let e := snd input E
  let acc := (fst input E).snd'.snd'
  let updated := e.snd'.snd'.prod (cons' e.snd'.fst' acc)
  have action := optionElimWithInput (body := fun (p : Network × Walk) e => (e.2.2,e.2.1 :: p.2.2))
    found state updated
  exact ((sink_poly.comp query).ite state action).of_enc_eq (fun p => by
    simp only [walkStep,Function.comp_apply]
    cases next p.1 p.2.1 <;> rfl)

private theorem walk_growth (p : Network × Nat) (s : Walk) :
    (S (walkStep p.1 s)).length ≤ (S s).length + (4 * (K p).length + 1) := by
  unfold walkStep
  split
  · omega
  cases found : next p.1 s.1 with
  | none => simp only [Option.map_none,Option.getD_none]; omega
  | some e =>
    have h := found
    unfold next at h
    have bound := length_le_encList_of_mem E (List.mem_of_find?_eq_some h)
    simp only [Option.map_some,Option.getD_some,S,K,W,E,Es,Ns,length_encPair,encList_cons,
      List.length_append,length_frame] at bound ⊢
    omega

theorem walk_poly : ComputableInPolyTime (fun p : Network × Nat => walk p.1 p.2) K S := by
  let start := (snd W N).prod (const (encOut := Ns) [])
  let count := (length_list E).comp (fst W N).fst'
  exact iterateWith_of_bounded_growth (fst W N) count start walkStep_poly
    (((PolyBounded.const 4).mul PolyBounded.self).add (.const 1)) walk_growth

theorem demandOf_poly : ComputableInPolyTime (fun p : Network × Nat => demandOf p.1 p.2) K (encOption Ns) := by
  let Q := encPair W S
  let state := snd W S
  let final := (fst W S).prod state.fst'
  let found := (sink_poly.comp final).ite ((optionSome Ns).comp state.snd') (const none)
  exact (found.comp ((fst W N).prod walk_poly)).of_enc_eq (fun _ => rfl)

attribute [local irreducible] demandOf network roots in
theorem demands_poly : ComputableInPolyTime demands C Ds := by
  let D := encPair W Ns
  let chosen := demandOf_poly.comp ((fst D N).fst'.prod (snd D N))
  let toList := (optionList_poly Ns).comp chosen
  have out := flatMapWithInput (f := fun (p : Network × List Nat) r => (demandOf p.1 r).toList) (snd W Ns) toList
  exact (out.comp (network_poly.prod roots_poly)).of_enc_eq (fun _ => by
    rw [demands,List.filterMap_eq_flatMap_toList]; rfl)

private theorem clash_poly : ComputableInPolyTime (fun p : CNF Nat × (Nat × Nat) => clash p.1 p.2.1 p.2.2)
    (encPair C (encPair N N)) B := by
  let q := snd C (encPair N N)
  let x := q.fst'.prod (const (encOut := B) false)
  let y := q.snd'.prod (const (encOut := B) false)
  let xy := cons' x (cons' y (const (encOut := R) []))
  let yx := cons' y (cons' x (const (encOut := R) []))
  exact bool_or' (contains (fst C (encPair N N)) xy) (contains (fst C (encPair N N)) yx)

attribute [local irreducible] clash in
theorem aligned_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => aligned p.1 p.2)
    (encPair C Ds) B := by
  let I := encPair Ns U
  let P := encPair C Ds
  let Q := encPair P I
  let T := encPair Q I
  let Uv := encPair N N
  let zs := (ComputableInPolyTime.zip N N).comp (((fst Q I).snd'.fst').prod (snd Q I).fst')
  have test : ComputableInPolyTime (fun p : (((CNF Nat × Demands) × (List Nat × Nat)) ×
      (List Nat × Nat)) × (Nat × Nat) => clash p.1.1.1.1 p.2.1 p.2.2) (encPair T Uv) B :=
    (clash_poly.comp (((fst T Uv).fst'.fst'.fst').prod (snd T Uv))).of_enc_eq (fun _ => rfl)
  let good := allWithInput (test := fun (p : ((CNF Nat × Demands) × (List Nat × Nat)) ×
      (List Nat × Nat)) e => clash p.1.1.1 e.1 e.2) zs test
  let compare := bool_or' (beq (fst Q I).snd'.snd' (snd Q I).snd') good
  let indexed := (ComputableInPolyTime.zipIdx Ns).comp (snd C Ds)
  have against : ComputableInPolyTime (fun p : (CNF Nat × Demands) × (List Nat × Nat) =>
      p.1.2.zipIdx.all fun b => p.2.2 == b.2 || (p.2.1.zip b.1).all fun e => clash p.1.1 e.1 e.2)
      (encPair P I) B :=
    (allWithInput (test := fun (p : (CNF Nat × Demands) × (List Nat × Nat)) (b : List Nat × Nat) =>
      p.2.2 == b.2 || (p.2.1.zip b.1).all fun e => clash p.1.1 e.1 e.2)
      (indexed.comp (fst P I)) compare).of_enc_eq (fun _ => rfl)
  have out := allWithInput (test := fun (p : CNF Nat × Demands) (a : List Nat × Nat) => p.2.zipIdx.all fun b =>
      a.2 == b.2 || (a.1.zip b.1).all fun e => clash p.1 e.1 e.2) indexed against
  exact out.of_enc_eq (fun _ => rfl)

theorem allocation_poly : ComputableInPolyTime allocation Ds Ms := by
  have color : ComputableInPolyTime slot U V := id'.prod (const (encOut := L) (0,false))
  exact ComputableInPolyTime.map ((ComputableInPolyTime.map color).comp (unary_range' (length_list N)))

attribute [local irreducible] aligned demands allocation SemanticSupport.ChoiceMatching.decideMatch in
theorem reject_poly : ComputableInPolyTime reject C B := by
  let hasMatching := decideMatch_poly.comp (allocation_poly.comp (snd C Ds))
  exact ((bool_and' aligned_poly (bool_not.comp hasMatching)).comp (id'.prod demands_poly)).of_enc_eq (fun _ => rfl)

open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation (unitSolve unitSolve_exact unitSolve_poly)

def solve (f : CNF Nat) : Option Bool := if reject f then some false else unitSolve f

attribute [local irreducible] reject unitSolve in
theorem solve_exact {f : CNF Nat} {b : Bool} (answer : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : reject f
  · exact unitSolve_exact (by simpa [solve,h] using answer)
  · have isFalse : b = false := by simpa [solve,h] using answer.symm
    simp [isFalse,reject_sound h]

attribute [local irreducible] reject unitSolve in
theorem solve_poly : ComputableInPolyTime solve C (encOption B) := by
  unfold solve
  exact reject_poly.ite (const (some false)) unitSolve_poly

end CanonicalResidual.ChainMatching
