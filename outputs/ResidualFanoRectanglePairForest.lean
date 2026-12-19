import ResidualFanoRectangleBinaryHeaderNative
import ResidualCNFParityEliminationSupportForestBasis

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination
open CanonicalResidual.ParityElimination.WidthTwo
open SupportForest

set_option maxHeartbeats 2650000
set_option maxRecDepth 7500

abbrev Lit := Literal Nat
abbrev Row := List ParityLiteral

def edge (x y : Nat) : Edge := (min x y + 1,max x y + 1)

def observe (x y : Lit) : ParityLiteral := ([x.1,y.1],x.2 == y.2)

def choices (c : Clause Nat) : List Row :=
  let x := c.getD 0 (0,false)
  let y := c.getD 1 (0,false)
  let z := c.getD 2 (0,false)
  [[observe x y,observe x z],[observe y x,observe y z],[observe z x,observe z y]]

def available (tree : List Edge) (r : Row) : Bool :=
  (supportEdges [r]).all tree.contains

def choose (tree : List Edge) (c : Clause Nat) : Option Row :=
  (choices c).find? (available tree)

def covers (tree : List Edge) (f : CNF Nat) : Bool :=
  f.all (fun c => (choose tree c).isSome)

def compile (tree : List Edge) (f : CNF Nat) : ParityCNF :=
  f.map (fun c => (choose tree c).getD [])

theorem edge_symm (x y : Nat) : edge x y = edge y x := by
  simp only [edge,min_comm x y,max_comm x y]

theorem observe_edge (x y : Lit) : edgeOf ((observe x y).1) = some (edge x.1 y.1) := rfl

private theorem literal_complement (a : Nat → Bool) (x : Lit) :
    x.eval (fun v => !(a v)) = !(x.eval a) := by
  rcases x with ⟨u,s⟩
  cases a u <;> cases s <;> rfl

private theorem test_observe (a : Nat → Bool) (x y : Lit) :
    (evalSupport (observe x y).1 a == (observe x y).2) =
      (x.eval a != y.eval a) := by
  rcases x with ⟨u,s⟩
  rcases y with ⟨v,t⟩
  cases hu : a u <;> cases hv : a v <;> cases s <;> cases t <;>
    simp [observe,evalSupport,Literal.eval,hu,hv,Bool.add_eq_xor]

private theorem all_pivots (a : Nat → Bool) (x y z : Lit) :
    let accept (r : Row) := r.any (fun l => evalSupport l.1 a == l.2)
    let nae := Clause.eval a [x,y,z] && Clause.eval (fun v => !(a v)) [x,y,z]
    accept [observe x y,observe x z] = nae ∧
    accept [observe y x,observe y z] = nae ∧
    accept [observe z x,observe z y] = nae := by
  simp only [List.any_cons,List.any_nil,Bool.or_false,test_observe,Clause.eval_cons,
    Clause.eval_nil,literal_complement]
  have table : ∀ p q r : Bool,
      (p != q || p != r) = ((p || (q || r)) && (!p || (!q || !r))) ∧
      (q != p || q != r) = ((p || (q || r)) && (!p || (!q || !r))) ∧
      (r != p || r != q) = ((p || (q || r)) && (!p || (!q || !r))) := by
    decide +kernel
  exact table (x.eval a) (y.eval a) (z.eval a)

theorem selected_row_exact {tree : List Edge} {c : Clause Nat} {r : Row}
    (proper : c.IsExactThreeDistinct) (selected : choose tree c = some r) (a : Nat → Bool) :
    r.any (fun l => evalSupport l.1 a == l.2) =
      (c.eval a && c.eval (fun v => !(a v))) := by
  have inOptions := List.mem_of_find?_eq_some selected
  obtain ⟨x,y,z,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp proper
  have all := all_pivots a x y z
  simp only [choices,List.getD_cons_zero,List.getD_cons_succ,List.mem_cons,List.not_mem_nil,or_false] at inOptions
  rcases inOptions with rfl | rfl | rfl
  · exact all.1
  · exact all.2.1
  · exact all.2.2

private theorem choose_available {tree : List Edge} {c : Clause Nat} {r : Row}
    (selected : choose tree c = some r) : available tree r = true :=
  List.find?_some selected

private theorem choose_exists {tree : List Edge} {f : CNF Nat}
    (covered : covers tree f = true) {c : Clause Nat} (used : c ∈ f) :
    ∃ r, choose tree c = some r := by
  have found := List.all_eq_true.mp covered c used
  cases h : choose tree c <;> simp_all

theorem compile_eval {tree : List Edge} {f : CNF Nat} (proper : f.IsExactThreeDistinct)
    (covered : covers tree f = true) (a : Nat → Bool) :
    parityEval (compile tree f) a = f.evalNAE a := by
  apply Bool.eq_iff_iff.mpr
  simp only [parityEval,compile,List.all_map,Function.comp_apply,List.all_eq_true,
    CNF.evalNAE,Bool.and_eq_true,CNF.eval_eq_true_iff]
  constructor
  · intro compiled
    have each (c : Clause Nat) (used : c ∈ f) :
        c.eval a = true ∧ c.eval (fun v => !(a v)) = true := by
      obtain ⟨r,got⟩ := choose_exists covered used
      have localEval := compiled c used
      rw [got,Option.getD_some,selected_row_exact (proper c used) got a,Bool.and_eq_true] at localEval
      exact localEval
    exact ⟨fun c used => (each c used).1,fun c used => (each c used).2⟩
  · rintro ⟨positive,negative⟩ c used
    obtain ⟨r,got⟩ := choose_exists covered used
    rw [got,Option.getD_some,selected_row_exact (proper c used) got a,Bool.and_eq_true]
    exact ⟨positive c used,negative c used⟩

theorem compile_shape {tree : List Edge} {f : CNF Nat} (proper : f.IsExactThreeDistinct)
    (covered : covers tree f = true) : Shape (compile tree f) := by
  intro r hr
  obtain ⟨c,used,rfl⟩ := List.mem_map.mp hr
  obtain ⟨r,got⟩ := choose_exists covered used
  have member := List.mem_of_find?_eq_some got
  rw [got,Option.getD_some]
  obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp (proper c used)
  simp only [choices,List.getD_cons_zero,List.getD_cons_succ,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl <;> simp [observe,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]

theorem compile_support {tree : List Edge} {f : CNF Nat} (covered : covers tree f = true) :
    supportEdges (compile tree f) ⊆ tree := by
  intro e used
  obtain ⟨l,hl,route⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  obtain ⟨r,active,member⟩ := List.mem_flatten.mp hl
  have inSingle : r ∈ activeRows [r] := List.mem_filter.mpr
    ⟨List.mem_cons_self,(List.mem_filter.mp active).2⟩
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_filter.mp active).1
  obtain ⟨r,got⟩ := choose_exists covered hc
  rw [got,Option.getD_some] at member inSingle
  cases flag : edgeOf l.1 with
  | none => simp [flag] at route
  | some d =>
    have same : e = d := by simpa [flag] using route
    subst d
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (choose_available got) e
      (mem_edges inSingle member flag))

theorem compile_forest {tree : List Edge} {f : CNF Nat} (forest : Forest tree)
    (covered : covers tree f = true) : Forest (supportEdges (compile tree f)) := by
  apply freeLabels_forest (supportEdges_nodup _)
  intro bits
  obtain ⟨a,realizes⟩ := forest_realizes forest bits
  exact ⟨a,fun e used => realizes e (compile_support covered used)⟩

def solveWith (f : CNF Nat) (tree : List Edge) : Option Bool :=
  if EUThreeSAT.syntaxCheck f && covers tree f then solveForest (compile tree f) else none

theorem solveWith_covered {f : CNF Nat} {tree : List Edge} (proper : f.IsExactThreeDistinct)
    (forest : Forest tree) (covered : covers tree f = true) : (solveWith f tree).isSome = true := by
  have syntaxOK := (EUThreeSAT.syntaxCheck_iff f).mpr proper
  have shape := (shapeCheck_exact (compile tree f)).mpr (compile_shape proper covered)
  have tested := (forestCheck_exact (supportEdges_nodup _)).mpr (compile_forest forest covered)
  simp [solveWith,solveForest,syntaxOK,covered,shape,tested]

theorem solveWith_exact {f : CNF Nat} {tree : List Edge} {b : Bool}
    (got : solveWith f tree = some b) : b = true ↔ f ∈ NAEEUThreeSAT := by
  unfold solveWith at got
  split at got
  · rename_i checks
    obtain ⟨syntaxOK,covered⟩ := Bool.and_eq_true_iff.mp checks
    have proper := (EUThreeSAT.syntaxCheck_iff f).mp syntaxOK
    rw [solveForest_exact got]
    change (∃ a, parityEval (compile tree f) a = true) ↔ f.IsExactThreeDistinct ∧ ∃ a, f.evalNAE a = true
    simp only [compile_eval proper covered,proper,true_and]
  · cases got

theorem solveWith_shifted_exact {f : CNF Nat} {tree : List Edge} {b : Bool}
    (got : solveWith f tree = some b) : b = true ↔ (BinaryHeader.shifted f).Satisfiable := by
  have proper : f.IsExactThreeDistinct := by
    unfold solveWith at got
    split at got
    · rename_i check
      exact (EUThreeSAT.syntaxCheck_iff f).mp (Bool.and_eq_true_iff.mp check).1
    · cases got
  rw [solveWith_exact got,BinaryHeader.shifted_sat,BinaryWiring.encode_exact proper]
  exact ⟨And.right,fun h => ⟨proper,h⟩⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest
