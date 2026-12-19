import ResidualNAEQuadraticCliqueBoundaryClosure
import ResidualNAEQuadraticCliqueTripleRewriteNative
import ResidualNAEQuadraticBudgetStorage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.BoundaryClosure

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encEnergy
private abbrev O := encOption B
private abbrev S := encPair E B
private abbrev Q := encPair U E

private theorem or_else_poly {A T : Type} {enc : A ↪ List Bool} {out : T ↪ List Bool} {f g : A → Option T}
    (first : ComputableInPolyTime f enc (encOption out)) (other : ComputableInPolyTime g enc (encOption out)) :
    ComputableInPolyTime (fun x => (f x).orElse (fun _ => g x)) enc (encOption out) := by
  have ready := optionElimWithInput (body := fun (_ : A) (v : T) => some v) first other
    ((optionSome out).comp (snd enc out))
  exact ready.of_enc_eq (fun x => by cases f x <;> rfl)

attribute [local irreducible] PairBoundary.Summary.next TripleBoundary.next in
theorem next_poly : ComputableInPolyTime (fun x : Nat × Energy => next x.1 x.2) Q (encOption E) :=
  or_else_poly PairBoundary.Summary.next_poly TripleBoundary.next_poly

attribute [local irreducible] next in
private theorem advance_poly : ComputableInPolyTime (fun x : Nat × ScanState => advance x.1 x.2) (encPair U S) S := by
  let F := encPair U S
  let s := snd U S
  let e := s.fst'
  have search : ComputableInPolyTime (fun x : Nat × ScanState => next x.1 x.2.1) F (encOption E) :=
    next_poly.comp ((fst U S).prod e)
  have use := (snd F E).prod (const (encOut := B) true)
  have stop := e.prod (const (encOut := B) false)
  have progress := optionElimWithInput (body := fun (_ : Nat × ScanState) (r : Energy) => (r,true)) search stop use
  exact s.snd'.ite progress s

private theorem start_poly : ComputableInPolyTime start E S := normalize_poly.prod (const true)

theorem intermediate_storage (clauses : Nat) (e : Energy) (i : Nat) :
    (S (intermediate clauses e i)).length ≤ 2*Budget.capWithSlack 1 (E e).length+2 := by
  let r := (intermediate clauses e i).1
  obtain ⟨_,count,_,names⟩ := intermediate_properties clauses e i
  have mag : Budget.mass r ≤ 2^1 * Budget.mass e := (intermediate_sharp_mass clauses e i).2.2
  have size := Budget.storage_bound_with_slack mag count names
  have bound : (E r).length ≤ Budget.capWithSlack 1 (E e).length := by
    simp only [encOption_some,List.length_cons] at size
    exact (Nat.le_succ _).trans size
  have flag (b : Bool) : (B b).length = 1 := by cases b <;> rfl
  rw [length_encPair,flag]
  change 2*(E r).length+1+1 ≤ _
  omega

attribute [local irreducible] start advance in
theorem close_poly : ComputableInPolyTime (fun x : Nat × Energy => close x.1 x.2) Q E := by
  let e := snd U E
  let count := (length_list encCoupling).comp e.snd'
  have cap : PolyBounded (fun x : Nat × Energy => (Q x).length)
      (fun x => 2*Budget.capWithSlack 1 (E x.2).length+2) :=
    ((PolyBounded.const 2).mul ((Budget.cap_with_slack_poly 1).comp e.polyBounded_length)).add (.const 2)
  have loop := iterateWith (par := Prod.fst) (step := advance) (fst U E) count (start_poly.comp e) advance_poly cap
    (fun x i _ => intermediate_storage x.1 x.2 i)
  exact (fst E B).comp loop

attribute [local irreducible] TripleBoundary.run PairBoundary.run close in
theorem run_poly : ComputableInPolyTime (fun x : Nat × Energy => run x.1 x.2) Q O :=
  or_else_poly TripleBoundary.run_poly (PairBoundary.run_poly.comp ((fst U E).prod close_poly))

attribute [local irreducible] run compile in
theorem solve_poly : ComputableInPolyTime solve encCNF O := by
  let F := encPair encCNF E
  have size : ComputableInPolyTime (fun x : CNF Nat => x.length) encCNF U := length_list _
  have call : ComputableInPolyTime (fun x : CNF Nat × Energy => run x.1.length x.2) F O :=
    run_poly.comp ((size.comp (fst encCNF E)).prod (snd encCNF E))
  have ready := optionElimWithInput (body := fun (f : CNF Nat) e => run f.length e) compile_poly (const none) call
  exact ready.of_enc_eq (fun f => by cases h : compile f <;> simp [solve,h])

#print axioms intermediate_storage
#print axioms close_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.BoundaryClosure
