import ResidualNAEQuadraticCliqueFourClosure
import ResidualNAEQuadraticCliqueFourSelectSolveNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Closure

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 2600000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev B := encBool
private abbrev E := encEnergy
private abbrev X := encOption E
private abbrev O := encOption B
private abbrev S := encPair E B
private abbrev Q := encPair U E

attribute [local irreducible] BoundaryClosure.next Select.next in
theorem next_poly : ComputableInPolyTime (fun x : Nat × Energy => next x.1 x.2) Q X := by
  let first := BoundaryClosure.next_poly
  let later := Select.next_poly
  have ready := optionElimWithInput (body := fun (_ : Nat × Energy) (v : Energy) => some v) first later
    ((optionSome E).comp (snd Q E))
  exact ready.of_enc_eq (fun x => by cases h : BoundaryClosure.next x.1 x.2 <;> simp [next,h])

private theorem advance_with_poly {search : Nat → Energy → Option Energy}
    (time : ComputableInPolyTime (fun x : Nat × Energy => search x.1 x.2) Q X) :
    ComputableInPolyTime (fun x : Nat × ScanState => advanceWith (search x.1) x.2) (encPair U S) S := by
  let F := encPair U S
  let s := snd U S
  let e := s.fst'
  let report := time.comp ((fst U S).prod e)
  let use := (snd F E).prod (const (encOut := B) true)
  let stop := e.prod (const (encOut := B) false)
  have progress := optionElimWithInput (body := fun (_ : Nat × ScanState) (r : Energy) => (r,true)) report stop use
  exact s.snd'.ite progress s

private theorem start_poly : ComputableInPolyTime start E S := normalize_poly.prod (const true)

private theorem state_storage {e : Energy} (s : ScanState) (h : Preserved e s.1) :
    (S s).length ≤ 2*Budget.capWithSlack 1 (E e).length+2 := by
  have mag : Budget.mass s.1 ≤ 2^1 * Budget.mass e := h.mass_le
  have size := Budget.storage_bound_with_slack mag h.count h.names
  have bound : (E s.1).length ≤ Budget.capWithSlack 1 (E e).length := by
    simp only [encOption_some,List.length_cons] at size
    exact (Nat.le_succ _).trans size
  have flag (b : Bool) : (B b).length = 1 := by cases b <;> rfl
  rw [length_encPair,flag]
  change 2*(E s.1).length+1+1 ≤ _
  omega

theorem intermediate_storage (clauses : Nat) (e : Energy) (i : Nat) :
    (S (intermediate clauses e i)).length ≤ 2*Budget.capWithSlack 1 (E e).length+2 :=
  state_storage _ (intermediate_properties clauses e i)

attribute [local irreducible] start advanceWith in
theorem measured_poly {search : Nat → Energy → Option Energy} {measure : Energy → Nat}
    (budget : ComputableInPolyTime measure E U)
    (time : ComputableInPolyTime (fun x : Nat × Energy => search x.1 x.2) Q X)
    (sound : ∀ n {e r}, search n e = some r → Preserved e r) :
    ComputableInPolyTime (fun x : Nat × Energy => (intermediateWith (search x.1) x.2 (measure x.2)).1) Q E := by
  let e := snd U E
  let count := budget.comp e
  have cap : PolyBounded (fun x : Nat × Energy => (Q x).length)
      (fun x => 2*Budget.capWithSlack 1 (E x.2).length+2) :=
    ((PolyBounded.const 2).mul ((Budget.cap_with_slack_poly 1).comp e.polyBounded_length)).add (.const 2)
  have loop := iterateWith (par := Prod.fst) (step := fun n => advanceWith (search n))
    (fst U E) count (start_poly.comp e) (advance_with_poly time) cap
    (fun x i _ => state_storage _ (intermediate_with_properties (sound x.1) x.2 i))
  exact (fst E B).comp loop

theorem close_with_poly {search : Nat → Energy → Option Energy}
    (time : ComputableInPolyTime (fun x : Nat × Energy => search x.1 x.2) Q X)
    (sound : ∀ n {e r}, search n e = some r → Preserved e r) :
    ComputableInPolyTime (fun x : Nat × Energy => closeWith (search x.1) x.2) Q E :=
  measured_poly ((length_list encCoupling).comp (snd encIntBin (encList encCoupling))) time sound

theorem close_poly : ComputableInPolyTime (fun x : Nat × Energy => close x.1 x.2) Q E :=
  close_with_poly next_poly (fun _ {_ _} hit => (next_properties hit).2)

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
#print axioms measured_poly
#print axioms close_with_poly
#print axioms close_poly
#print axioms solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.FourBoundary.Closure
