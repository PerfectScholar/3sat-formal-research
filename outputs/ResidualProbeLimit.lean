import ResidualProbeTrace

/-! An odd parity system on an eight-vertex cubic graph. -/
namespace CanonicalResidual.Probe

open Cslib.Logic.PL

private def bit (b : Bool) : Nat := if b then 1 else 0

private def triples : List (Bool × Bool × Bool) :=
  [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
    (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

private def parityRows (u v w : Nat) (odd : Bool) : CNF Nat :=
  (triples.filter (fun p => (bit p.1 + bit p.2.1 + bit p.2.2) % 2 != bit odd)).map
    fun p => [(u,!p.1),(v,!p.2.1),(w,!p.2.2)]

private theorem parity_holds {u v w : Nat} {odd : Bool} (a : Nat → Bool)
    (model : (parityRows u v w odd).eval a = true) :
    (bit (a u) + bit (a v) + bit (a w)) % 2 = bit odd := by
  by_contra inconsistent
  have triple : (a u,a v,a w) ∈ triples := by
    cases hu : a u <;> cases hv : a v <;> cases hw : a w <;> decide
  have row : [(u,!(a u)),(v,!(a v)),(w,!(a w))] ∈ parityRows u v w odd :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨triple,by simpa using inconsistent⟩,rfl⟩
  have impossible := (CNF.eval_eq_true_iff ..).mp model _ row
  cases hu : a u <;> cases hv : a v <;> cases hw : a w <;>
    simp [Clause.eval_cons,Literal.eval,hu,hv,hw] at impossible

private def vertices : List (Nat × Nat × Nat × Bool) :=
  [(7,0,8,true),(0,1,9,false),(1,2,10,false),(2,3,11,false),
    (3,4,8,false),(4,5,9,false),(5,6,10,false),(6,7,11,false)]

def oddLadder : CNF Nat :=
  vertices.flatMap fun (u,v,w,b) => parityRows u v w b

theorem oddLadder_unsat : ¬ oddLadder.Satisfiable := by
  rintro ⟨a,model⟩
  have data (u v w : Nat) (b : Bool) (used : (u,v,w,b) ∈ vertices) :=
    parity_holds a ((CNF.eval_eq_true_iff ..).mpr fun _ hr =>
      (CNF.eval_eq_true_iff ..).mp model _ (List.mem_flatMap.mpr ⟨_,used,hr⟩))
  have p0 := data 7 0 8 true (by decide)
  have p1 := data 0 1 9 false (by decide)
  have p2 := data 1 2 10 false (by decide)
  have p3 := data 2 3 11 false (by decide)
  have p4 := data 3 4 8 false (by decide)
  have p5 := data 4 5 9 false (by decide)
  have p6 := data 5 6 10 false (by decide)
  have p7 := data 6 7 11 false (by decide)
  simp only [bit,ite_true,ite_false,Bool.false_eq_true] at p0 p1 p2 p3 p4 p5 p6 p7
  omega

theorem oddLadder_width : ∀ r ∈ oddLadder, r.length = 3 := by
  intro r hr
  obtain ⟨⟨u,v,w,b⟩,_,used⟩ := List.mem_flatMap.mp hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  rfl

set_option maxRecDepth 16000 in
theorem oddLadder_no_units : oddLadder.findUnit? = none := by decide

end CanonicalResidual.Probe

#print axioms CanonicalResidual.Probe.oddLadder_unsat
#print axioms CanonicalResidual.Probe.oddLadder_width
#print axioms CanonicalResidual.Probe.oddLadder_no_units
#eval (CanonicalResidual.Probe.oddLadder.length,
  CanonicalResidual.Probe.scan 4 CanonicalResidual.Probe.oddLadder)
