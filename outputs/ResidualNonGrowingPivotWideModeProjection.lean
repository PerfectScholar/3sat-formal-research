import ResidualNonGrowingPivotThreeTableGlue
import ResidualCNFParityEliminationFundamentalBlocksRecognizer

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Wide

open Cslib.Logic.PL Cslib.Complexity
open ParityElimination (ParityLiteral ParityCNF parityEval)
private abbrev Path := ParityElimination.WidthTwo.SupportForest.Linked
open ParityElimination.WidthTwo.SupportForest.Cycles.Fundamental.Blocks.Wiring (linkedCheck linkedCheck_exact)

set_option maxHeartbeats 1400000

abbrev Arcs := List (Nat × Nat)

def PairRows (xs : XORSAT.System) : Prop :=
  ∀ r ∈ xs, ∃ x y : Nat, r.vars = [x,y]

theorem fiber_pair_rows (b : Bool) (g : Bank) : PairRows (fiber b g) := by
  intro r used
  obtain ⟨e,he,inside⟩ := List.mem_flatMap.mp (List.mem_dedup.mp used)
  cases b <;> simp only [branchRows,Bool.false_eq_true,ite_false,ite_true,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at inside
  · rcases inside with rfl | rfl | rfl <;> exact ⟨_,_,rfl⟩
  · rcases inside with rfl | rfl <;> exact ⟨_,_,rfl⟩

def edge (r : AffineEquation Nat) : Nat × Nat := (r.vars.headD 0,r.vars.tail.headD 0)

def graph (xs : XORSAT.System) : Arcs := xs.map edge

private theorem row_edge {r : AffineEquation Nat} {x y : Nat} (h : r.vars = [x,y]) : edge r = (x,y) := by
  simp [edge,h]

private theorem row_exact {r : AffineEquation Nat} {x y : Nat} (h : r.vars = [x,y])
    (a : Nat → Bool) : r.Holds a ↔ a x + a y = r.rhs := by
  simp [AffineEquation.Holds,h]

private theorem exchange (a b c d : Bool) : a+b = c+d ↔ a+c = b+d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem delta_same {xs : XORSAT.System} (shape : PairRows xs) {a b : Nat → Bool}
    (ha : xs.Holds a) (hb : xs.Holds b) {x y : Nat} (path : Path (graph xs) x y) :
    a x + b x = a y + b y := by
  induction path with
  | rel x y used =>
    obtain ⟨r,hr,same⟩ := List.mem_map.mp used
    obtain ⟨u,v,ends⟩ := shape r hr
    rw [row_edge ends] at same
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact (exchange ..).mp (((row_exact ends a).mp (ha r hr)).trans ((row_exact ends b).mp (hb r hr)).symm)
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first last => exact first.trans last

theorem path_parity {xs : XORSAT.System} (shape : PairRows xs) {a b : Nat → Bool}
    (ha : xs.Holds a) (hb : xs.Holds b) {x y : Nat} (path : Path (graph xs) x y) :
    a x + a y = b x + b y :=
  (exchange ..).mpr (delta_same shape ha hb path)

def root (arcs : Arcs) (ports : List Nat) (x : Nat) : Option Nat :=
  ports.find? fun r => linkedCheck arcs (x,r)

theorem root_spec {arcs : Arcs} {ports : List Nat} {x r : Nat}
    (h : root arcs ports x = some r) : r ∈ ports ∧ Path arcs x r :=
  ⟨List.mem_of_find?_eq_some h,(linkedCheck_exact ..).mp (List.find?_some (p := fun t => linkedCheck arcs (x,t)) h)⟩

private theorem root_some {arcs : Arcs} {ports : List Nat} {v : Nat} (used : v ∈ ports) :
    ∃ r, root arcs ports v = some r := by
  cases rootResult : root arcs ports v with
  | some r => exact ⟨r,rfl⟩
  | none =>
    have no := (List.find?_eq_none.mp rootResult) v used
    exact (no ((linkedCheck_exact ..).mpr (Relation.EqvGen.refl v))).elim

theorem root_eq_of_path {arcs : Arcs} {x y : Nat} (path : Path arcs x y) (ports : List Nat) :
    root arcs ports x = root arcs ports y := by
  have same : (fun v => linkedCheck arcs (x,v)) = (fun v => linkedCheck arcs (y,v)) := by
    funext v
    apply Bool.eq_iff_iff.mpr
    rw [linkedCheck_exact,linkedCheck_exact]
    exact ⟨fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ path) h,
      fun h => Relation.EqvGen.trans _ _ _ path h⟩
  exact congrArg (fun f => ports.find? f) same

def flipAt (arcs : Arcs) (ports : List Nat) (base desired : Nat → Bool) (v : Nat) : Bool :=
  (root arcs ports v).elim false fun x => base x + desired x

def extend (arcs : Arcs) (ports : List Nat) (base desired : Nat → Bool) (v : Nat) : Bool :=
  base v + flipAt arcs ports base desired v

private theorem extend_holds {xs : XORSAT.System} (shape : PairRows xs) {base : Nat → Bool}
    (baseModel : xs.Holds base) (ports : List Nat) (desired : Nat → Bool) :
    xs.Holds (extend (graph xs) ports base desired) := by
  intro r hr
  obtain ⟨x,y,ends⟩ := shape r hr
  have found : (x,y) ∈ graph xs := List.mem_map.mpr ⟨r,hr,row_edge ends⟩
  have route : Path (graph xs) x y := Relation.EqvGen.rel _ _ found
  have same : flipAt (graph xs) ports base desired x = flipAt (graph xs) ports base desired y := by
    simp only [flipAt,root_eq_of_path route ports]
  apply (row_exact ends _).mpr
  rw [extend,extend,same]
  calc
    base x + flipAt (graph xs) ports base desired y + (base y + flipAt (graph xs) ports base desired y) =
        base x + base y + (flipAt (graph xs) ports base desired y + flipAt (graph xs) ports base desired y) := by
      ac_rfl
    _ = r.rhs := by rw [BooleanRing.add_self,add_zero]; exact (row_exact ends _).mp (baseModel r hr)

def label (xs : XORSAT.System) (p : Nat × Nat) : Bool :=
  XORSAT.solve (difference p.1 p.2 true :: xs)

theorem label_exact {xs : XORSAT.System} (shape : PairRows xs) {a : Nat → Bool}
    (mod : xs.Holds a) {p : Nat × Nat} (path : Path (graph xs) p.1 p.2) :
    label xs p = a p.1 + a p.2 := by
  have result : label xs p = true ↔ ∃ b : Nat → Bool, xs.Holds b ∧ b p.1 + b p.2 = true := by
    simp only [label,XORSAT.solve_eq_true_iff,XORSAT.Satisfiable,AffineSystem.Holds,List.forall_mem_cons]
    apply exists_congr
    intro b
    have bool : (difference p.1 p.2 true).Holds b ↔ b p.1 + b p.2 = true := by
      simp [difference,AffineEquation.Holds]
    rw [bool,and_comm]
  apply Bool.eq_iff_iff.mpr
  rw [result]
  constructor
  · rintro ⟨b,hb,yes⟩
    exact (path_parity shape mod hb path).trans yes
  · intro yes
    exact ⟨a,mod,yes⟩

def row (xs : XORSAT.System) (arcs : Arcs) (ports : List Nat) (x : Nat) : ParityCNF :=
  (root arcs ports x).elim [] fun r =>
    if x == r then [] else [[([x,r],label xs (x,r))]]

def output (xs : XORSAT.System) (ports : List Nat) : ParityCNF :=
  if XORSAT.solve xs then ports.flatMap (row xs (graph xs) ports) else [[]]

private theorem restore_bit {a b c d : Bool} (h : c+d = a+b) : a+(b+d) = c := by
  revert h
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem flat_eval (ports : List Nat) (rows : Nat → ParityCNF) (a : Nat → Bool) :
    parityEval (ports.flatMap rows) a = true ↔ ∀ x ∈ ports, parityEval (rows x) a = true := by
  simp only [parityEval,List.all_eq_true,List.forall_mem_flatMap]

theorem output_exact {xs : XORSAT.System} (shape : PairRows xs) (ports : List Nat) (a : Nat → Bool) :
    parityEval (output xs ports) a = true ↔
      ∃ b : Nat → Bool,xs.Holds b ∧ ∀ v ∈ ports,b v = a v := by
  by_cases yes : XORSAT.solve xs = true
  · obtain ⟨base,baseMod⟩ := (XORSAT.solve_eq_true_iff _).mp yes
    rw [output,ite_eq_left yes,flat_eval]
    constructor
    · intro table
      let c := extend (graph xs) ports base a
      refine ⟨c,extend_holds shape baseMod ports a,?_⟩
      intro v listed
      obtain ⟨r,checked⟩ := root_some (arcs := graph xs) listed
      change base v + flipAt (graph xs) ports base a v = a v
      rw [flipAt,checked,Option.elim_some]
      by_cases own : v = r
      · subst r
        simp [← add_assoc,BooleanRing.add_self]
      · have ok := table v listed
        have actual : a v + a r = label xs (v,r) := by
          simpa [row,checked,own,parityEval,ParityElimination.evalSupport] using ok
        rw [label_exact shape baseMod (root_spec checked).2] at actual
        change a v + a r = base v + base r at actual
        exact restore_bit actual
    · rintro ⟨b,sat,agree⟩ v seen
      cases checked : root (graph xs) ports v with
      | none => simp [row,checked,parityEval]
      | some r =>
        by_cases own : v = r
        · subst r
          simp [row,checked,parityEval]
        · have ⟨port,path⟩ := root_spec checked
          have eq : b v + b r = label xs (v,r) := (label_exact (p := (v,r)) shape sat path).symm
          rw [agree v seen,agree r port] at eq
          simp [row,checked,own,parityEval,ParityElimination.evalSupport,eq]
  · have none : ¬ ∃ b : Nat → Bool, xs.Holds b ∧ ∀ v ∈ ports,b v = a v :=
      fun ⟨b,h,_⟩ => yes ((XORSAT.solve_eq_true_iff _).mpr ⟨b,h⟩)
    simp [output,yes,none,parityEval]

private theorem row_length (xs : XORSAT.System) (arcs : Arcs) (ports : List Nat) (x : Nat) :
    (row xs arcs ports x).length ≤ 1 := by
  cases h : root arcs ports x with
  | none => simp [row,h]
  | some r =>
    by_cases eq : x = r
    · subst r
      simp [row,h]
    · simp [row,h,eq]

private theorem rows_length (xs : XORSAT.System) (arcs : Arcs) (ports scan : List Nat) :
    (scan.flatMap (row xs arcs ports)).length ≤ scan.length := by
  induction scan with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    have bound := row_length xs arcs ports x
    omega

theorem output_length {xs : XORSAT.System} (ports : List Nat) :
    (output xs ports).length ≤ max 1 ports.length := by
  by_cases yes : XORSAT.solve xs = true
  · have safe := rows_length xs (graph xs) ports ports
    simpa [output,yes] using safe.trans (Nat.le_max_right 1 ports.length)
  · simp [output,yes]

theorem output_satisfiable_length {xs : XORSAT.System} {ports : List Nat}
    (yes : XORSAT.solve xs = true) (ne : ports ≠ []) :
    (output xs ports).length + 1 ≤ ports.length := by
  cases ports with
  | nil => contradiction
  | cons x xs' =>
    have self : root (graph xs) (x::xs') x = some x := by
      have reachable := (linkedCheck_exact (graph xs) (x,x)).mpr (Relation.EqvGen.refl x)
      simp [root,reachable]
    have bound := rows_length xs (graph xs) (x::xs') xs'
    simpa [output,yes,row,self] using Nat.add_le_add_right bound 1

theorem output_width {xs : XORSAT.System} {ports : List Nat} {r : List ParityLiteral}
    (used : r ∈ output xs ports) : r.length ≤ 1 := by
  by_cases yes : XORSAT.solve xs = true
  · have found : r ∈ ports.flatMap (row xs (graph xs) ports) := by simpa [output,yes] using used
    obtain ⟨x,_,hr⟩ := List.mem_flatMap.mp found
    cases rChoice : root (graph xs) ports x with
    | none => simp [row,rChoice] at hr
    | some v =>
      by_cases same : x = v
      · subst v
        simp [row,rChoice] at hr
      · have eq : r = [([x,v],label xs (x,v))] := by simpa [row,rChoice,same] using hr
        simp [eq]
  · have eq : r = [] := by simpa [output,yes] using used
    simp [eq]

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Wide
