import ResidualBinaryTorsoPathRelationsNative
import ResidualBinaryTorsoPathBarrier

namespace CanonicalResidual.BinaryTorsoPath

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

private abbrev R := BatchBinary.encRow

def atIndex (i : Nat) (r : Clause Nat) : Bool :=
  r.all fun l => (l.1 == 2*i) || (l.1 == 2*i+1) || (l.1 == 2*i+2)

def cell (f : CNF Nat) (i : Nat) : Cell := ((2*i,2*i+1,2*i+2),f.filter (atIndex i))

def layout (f : CNF Nat) (start count : Nat) : List Cell :=
  (List.range' start count).map (cell f)

def canonicalPlan (f : CNF Nat) : Plan := (0,2*f.length,layout f 0 f.length)

def attempt (f : CNF Nat) : Option Bool := solve (f,canonicalPlan f)

def InIndexedChain (f : CNF Nat) : Prop :=
  ∀ r ∈ f, ∃ i < f.length, atIndex i r = true

theorem indexed_names (f : CNF Nat) (i n : Nat) :
    names (2*i) (layout f i n) = List.range' (2*i) (2*n+1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have recUse := ih (i+1)
    rw [show 2*(i+1) = 2*i+2 by omega] at recUse
    change 2*i :: (2*i+1) :: names (2*i+2) (layout f (i+1) n) =
      List.range' (2*i) (2*(n+1)+1)
    rw [recUse, show 2*(n+1)+1 = (2*n+1)+1+1 by omega, List.range'_succ,List.range'_succ]
    rfl

theorem indexed_alignment (f : CNF Nat) (i n : Nat) :
    aligned (2*i) (2*(i+n)) (layout f i n) := by
  induction n generalizing i with
  | zero => simp [aligned,layout]
  | succ n ih =>
    have recUse := ih (i+1)
    rw [show 2*(i+1+n) = 2*(i+(n+1)) by omega, show 2*(i+1) = 2*i+2 by omega] at recUse
    change 2*i :: ((layout f (i+1) n).map left ++ [2*(i+(n+1))]) =
      2*i :: (2*i+2) :: (layout f (i+1) n).map right
    exact congrArg (List.cons _) recUse

theorem layout_valid (f : CNF Nat) (i n : Nat) :
    Valid (2*i) (2*(i+n)) (layout f i n) := by
  refine ⟨?_,indexed_alignment f i n,?_⟩
  · rw [indexed_names]
    exact List.nodup_range'
  · intro g hg
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg
    apply List.all_eq_true.mpr
    intro r hr
    exact (List.mem_filter.mp hr).2

theorem canonical_rows (f : CNF Nat) (r : Clause Nat) :
    r ∈ formula (canonicalPlan f).2.2 ↔ r ∈ f ∧ ∃ i < f.length, atIndex i r = true := by
  simp only [canonicalPlan,formula,layout, List.flatMap_map,rows,cell,
    List.mem_flatMap,List.mem_filter]
  constructor
  · rintro ⟨i,hi,hr,h⟩
    exact ⟨hr,i,by simpa [← List.range_eq_range'] using hi,h⟩
  · rintro ⟨hr,i,hi,h⟩
    exact ⟨i,by simpa [← List.range_eq_range'] using hi,hr,h⟩

private theorem canonical_valid (f : CNF Nat) :
    Valid (canonicalPlan f).1 (canonicalPlan f).2.1 (canonicalPlan f).2.2 := by
  simpa [canonicalPlan] using layout_valid f 0 f.length

theorem attempt_complete {f : CNF Nat} (cover : InIndexedChain f) :
    ∃ b, attempt f = some b ∧ (b = true ↔ f.Satisfiable) :=
  solve_certified (canonical_valid f)
    (fun r => ⟨fun h => (canonical_rows f r).mpr ⟨h,cover r h⟩,fun h => ((canonical_rows f r).mp h).1⟩)

theorem attempt_some_iff (f : CNF Nat) :
    (∃ b, attempt f = some b) ↔ InIndexedChain f := by
  constructor
  · rintro ⟨b,h⟩ r hr
    have pass : inside f (formula (canonicalPlan f).2.2) = true := by
      change (if check (canonicalPlan f) && inside f (formula (canonicalPlan f).2.2) &&
          inside (formula (canonicalPlan f).2.2) f
        then some (nonempty (summary (canonicalPlan f).2.2)) else none) = some b at h
      split at h
      next good =>
        simp only [Bool.and_eq_true] at good
        exact good.1.2
      next => contradiction
    exact ((canonical_rows f r).mp ((inside_exact ..).mp pass hr)).2
  · intro h
    obtain ⟨b,out,_⟩ := attempt_complete h
    exact ⟨b,out⟩

theorem attempt_exact {f : CNF Nat} {b : Bool} (answer : attempt f = some b) :
    b = true ↔ f.Satisfiable :=
  solve_exact answer

open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases
open PairSearch (path)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.PairSearch.PathBarrier
  (row path_row path_sat enlarged_solver_open)

theorem path_length (n : Nat) : (path n).length = 2*n := by
  have aux (ns : List Nat) : (ns.flatMap fun i => [row i true,row i false]).length = 2*ns.length := by
    induction ns with
    | nil => rfl
    | cons i ns ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  change ((List.range n).flatMap fun i => [row i true,row i false]).length = 2*n
  rw [aux,List.length_range]

theorem path_accepted (n : Nat) : attempt (path n) = some true := by
  have cover : InIndexedChain (path n) := by
    intro r used
    obtain ⟨i,hi,k,rfl⟩ := path_row used
    refine ⟨i,by rw [path_length]; omega,?_⟩
    simp [atIndex,row]
  obtain ⟨b,h,correct⟩ := attempt_complete cover
  rw [correct.mpr (path_sat n)] at h
  exact h

theorem path_new_coverage {n : Nat} (large : 5 ≤ n) :
    PairSearch.ComponentSearch.solve (path n) = none ∧ attempt (path n) = some true :=
  ⟨enlarged_solver_open large,path_accepted n⟩

private theorem atIndex_poly :
    ComputableInPolyTime (fun p : Nat × Clause Nat => atIndex p.1 p.2)
      (encPair encUnary R) encBool := by
  let input := encPair encUnary R
  let nb := binary_mul' (const 2) (unary_to_binary.comp (fst input BatchBinary.encLit).fst')
  let name := (snd input BatchBinary.encLit).fst'
  have l := beq name nb
  have m := beq name (binary_add' nb (const 1))
  have r := beq name (binary_add' nb (const 2))
  exact allWithInput (snd encUnary R) (bool_or' (bool_or' l m) r)

private theorem cell_poly :
    ComputableInPolyTime (fun p : CNF Nat × Nat => cell p.1 p.2)
      (encPair encCNF encUnary) encCell := by
  let input := encPair encCNF encUnary
  let index := snd encCNF encUnary
  let name := binary_mul' (const 2) (unary_to_binary.comp index)
  let litTest := index.comp (fst input R)
  have kept := filterWithInput (test := fun (p : CNF Nat × Nat) r => atIndex p.2 r)
    (fst encCNF encUnary) (atIndex_poly.comp (litTest.prod (snd input R)))
  exact (name.prod ((binary_add' name (const 1)).prod (binary_add' name (const 2)))).prod kept

theorem canonicalPlan_poly : ComputableInPolyTime canonicalPlan encCNF encPlan := by
  let count := length_list R
  let last := binary_mul' (const 2) (unary_to_binary.comp count)
  have gs := mapWithInput (f := cell) (range.comp count) cell_poly
  apply ((const 0 (encOut := encNat)).prod (last.prod gs)).of_enc_eq
  intro f
  change encPlan (canonicalPlan f) = encPlan (0,2*f.length,(List.range f.length).map (cell f))
  rw [List.range_eq_range']
  rfl

theorem attempt_poly : ComputableInPolyTime attempt encCNF (encOption encBool) :=
  solve_poly.comp (id'.prod canonicalPlan_poly)

-- Both controls have the same rows' supports. The four rows in each bag
-- enforce a shared bit by including all sign patterns of the other names.
private def forceLeft (b : Bool) : CNF Nat :=
  TwoTerminal.bits.map fun p => [(0,p.1),(1,p.2),(2,b)]

private def forceRight (b : Bool) : CNF Nat :=
  TwoTerminal.bits.map fun p => [(2,b),(3,p.1),(4,p.2)]

private def signed (b : Bool) : CNF Nat := forceLeft true ++ forceRight b

theorem same_support_controls :
    (signed true).map (List.map Prod.fst) = (signed false).map (List.map Prod.fst) ∧
    attempt (signed true) = some true ∧ attempt (signed false) = some false := by
  exact ⟨rfl,rfl,rfl⟩

end CanonicalResidual.BinaryTorsoPath
