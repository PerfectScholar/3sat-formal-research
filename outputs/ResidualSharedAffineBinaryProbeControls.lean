import ResidualSharedAffineBinaryProbe
import ResidualSharedBinaryProbeClosureBarrier

namespace CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineCertificate (Gate equation rows offered_of_rows)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 1800000
set_option maxRecDepth 23000

private def block (s : Nat) : List Gate :=
  [(s+1,s+2,s+3,false),(s+4,s+5,s+6,false),(s+2,s+4,s+7,false),
   (s+3,s+5,s+7,false),(s,s+1,s+6,false)]

private def ports : List Nat := [0,8,16]
private def gates : List Gate := ports.flatMap block
private def guard : Clause Nat := ports.map fun v => (v,true)
def fixture : CNF Nat := guard :: gates.flatMap rows

private theorem fixture_shape : fixture.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem parity_of_block : ∀ p a b c d e f g : Bool,
    a+b+c = false → d+e+f = false → b+d+g = false → c+e+g = false → p+a+f = false → p = false := by
  decide +kernel

private theorem port_off {s : Nat} (used : s ∈ ports) {a : Nat → Bool}
    (model : (AffineCertificate.extract fixture).Holds a) : a s = false := by
  have reads (g : Gate) (present : g ∈ block s) : (equation g).Holds a :=
    model _ (offered_of_rows fun r hr => List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨g,List.mem_flatMap.mpr ⟨s,used,present⟩,hr⟩))
  have first := reads (s+1,s+2,s+3,false) (by simp [block])
  have second := reads (s+4,s+5,s+6,false) (by simp [block])
  have third := reads (s+2,s+4,s+7,false) (by simp [block])
  have fourth := reads (s+3,s+5,s+7,false) (by simp [block])
  have fifth := reads (s,s+1,s+6,false) (by simp [block])
  simp only [equation,AffineEquation.Holds,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at first second third fourth fifth
  have assoc : ∀ x y z : Bool, x+(y+z)=x+y+z := by decide
  rw [assoc] at first second third fourth fifth
  exact parity_of_block _ _ _ _ _ _ _ _ first second third fourth fifth

theorem fixture_affine_consistent : XORSAT.solve (AffineCertificate.extract fixture) = true := by
  have all : ((AffineCertificate.extract fixture).all fun e => !e.rhs) = true := by
    decide +kernel
  apply (XORSAT.solve_eq_true_iff _).mpr
  refine ⟨fun _ => false,fun e present => ?_⟩
  have off : e.rhs = false := by simpa using List.all_eq_true.mp all e present
  simp [AffineEquation.Holds,off,← Bool.zero_eq_false]

private theorem guard_impossible {l : Literal Nat} (used : l ∈ guard) (a : Nat → Bool)
    (on : (AffineCertificate.extract fixture).Holds a) : a l.1 ≠ l.2 := by
  obtain ⟨s,inside,rfl⟩ := List.mem_map.mp used
  simp [port_off inside on]

theorem fixture_mixed_refutes : AffineFeedback.run fixture = some false := by
  apply run_refutes_empty
  have listed : [] ∈ pool fixture := (BinaryCoreSummary.catalog_spec _ _).mpr (by simp)
  exact at_fixed listed (test_refutes_row (List.mem_cons_self ..) (fun _ => guard_impossible))

private def names (g : Gate) : List Nat := [g.1,g.2.1,g.2.2.1]
private def pinned (q : Clause Nat) (v : Nat) : Bool := q.any fun l => l.1 == v
private def active (q : Clause Nat) : List Gate := gates.filter fun g => (names g).any (pinned q)

private def sparePort (q : Clause Nat) : Option Nat :=
  ports.find? fun s => !(q.any fun l => l.1 / 8 == s / 8)

private def start (q : Clause Nat) (v : Nat) : Bool := q.contains (v,false) || sparePort q == some v

private def leaf (q : Clause Nat) (gs : List Gate) : Option (Gate × Nat) :=
  gs.findSome? fun g => ((names g).find? fun v =>
    !(pinned q v) && !((gs.erase g).any fun h => (names h).contains v)).map (g,·)

-- An unpinned name in just one active equation can be assigned after the other equations.
private def restore (q : Clause Nat) : Nat → List Gate → Nat → Bool
  | 0,_ => start q
  | n+1,gs =>
    match leaf q gs with
    | none => start q
    | some (g,v) =>
      let a := restore q n (gs.erase g)
      Function.update a v ((names g).foldl (fun value w => if w = v then value else value + a w) false)

private def witness (q : Clause Nat) : Nat → Bool :=
  let gs := active q
  restore q gs.length gs

private def holdsGate (a : Nat → Bool) (g : Gate) : Bool :=
  (names g |>.map a |>.sum) == g.2.2.2

private theorem holdsGate_exact (a : Nat → Bool) (g : Gate) :
    holdsGate a g = true ↔ (equation g).Holds a := by
  rcases g with ⟨x,y,z,b⟩
  simp [holdsGate,equation,names,AffineEquation.Holds]

private theorem row_names {g : Gate} {r : Clause Nat} (used : r ∈ rows g)
    {l : Literal Nat} (present : l ∈ r) : l.1 ∈ names g := by
  rcases g with ⟨x,y,z,b⟩
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> exact List.mem_map_of_mem present

private def checks (q : Clause Nat) : Bool :=
  let a := witness q
  tautology q || (!(q.eval a) && (guard.eval a && (active q).all (holdsGate a)))

set_option maxHeartbeats 7000000 in
private theorem witness_table : (pool fixture).all checks = true := by
  decide +kernel

theorem fixture_local_extension : Barrier.LocalExtension fixture := by
  intro q tested possible
  obtain ⟨b,off⟩ := possible
  have plain : tautology q = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have impossible := (SilentPivot.tautology_iff_eval q).mp yes b
    rw [off] at impossible
    contradiction
  have check := List.all_eq_true.mp witness_table q tested
  simp only [checks,plain,Bool.false_or,Bool.and_eq_true_iff,Bool.not_eq_true'] at check
  refine ⟨witness q,check.1,?_⟩
  intro r hr touch
  rcases List.mem_cons.mp hr with rfl | hr
  · exact check.2.1
  obtain ⟨g,used,encoded⟩ := List.mem_flatMap.mp hr
  obtain ⟨l,hl,k,hk,same⟩ := touch
  have hit : g ∈ active q := List.mem_filter.mpr ⟨used,List.any_eq_true.mpr
    ⟨l.1,row_names encoded hl,List.any_eq_true.mpr ⟨k,hk,beq_iff_eq.mpr same.symm⟩⟩⟩
  have eq := (holdsGate_exact _ _).mp (List.all_eq_true.mp check.2.2 g hit)
  exact (CNF.eval_eq_true_iff ..).mp ((AffineCertificate.rows_equation ..).mpr eq) r encoded

theorem fixture_binary_undecided : SharedBinaryProbeClosure.run fixture = none := by
  have unsat : ¬ fixture.Satisfiable := by
    rintro ⟨a,sat⟩
    obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp
      ((CNF.eval_eq_true_iff ..).mp sat guard (List.mem_cons_self ..))
    exact guard_impossible used a (AffineCertificate.extract_holds sat) yes
  exact Barrier.run_undecided fixture_shape fixture_local_extension unsat

private def unitControl : CNF Nat := rows (0,1,2,false) ++ [[(0,false)],[(1,false)],[(2,true)]]

theorem binary_units_feed_affine_test :
    SharedBinaryProbeClosure.rejects unitControl [] [] = false ∧
    live (AffineCertificate.extract unitControl) (2,true) = true ∧
    test unitControl (AffineCertificate.extract unitControl) [] [] = true := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure.AffineFeedback.Controls
