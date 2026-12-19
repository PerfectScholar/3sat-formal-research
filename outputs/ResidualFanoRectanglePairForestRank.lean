import ResidualFanoRectanglePairForest

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest

set_option maxHeartbeats 2800000
set_option maxRecDepth 7500

def triangle (c : Clause Nat) : List Edge :=
  let x := (c.getD 0 (0,false)).1
  let y := (c.getD 1 (0,false)).1
  let z := (c.getD 2 (0,false)).1
  [edge x y,edge x z,edge y z]

def deck (f : CNF Nat) : List Edge := f.flatMap triangle

def bucket (all : List Edge) (n : Nat) : List Edge :=
  all.dedup.filter (fun e => all.count e == n)

def ranked (all : List Edge) : List Edge :=
  (List.range (all.length + 1)).flatMap (bucket all)

def build (f : CNF Nat) : List Edge := greedyTree (ranked (deck f))

def solve (f : CNF Nat) : Option Bool := solveWith f (build f)

theorem solve_exact {f : CNF Nat} {b : Bool} (got : solve f = some b) :
    b = true ↔ f ∈ NAEEUThreeSAT := solveWith_exact got

theorem solve_shifted_exact {f : CNF Nat} {b : Bool} (got : solve f = some b) :
    b = true ↔ (BinaryHeader.shifted f).Satisfiable := solveWith_shifted_exact got

theorem bucket_mem (all : List Edge) (n : Nat) (e : Edge) :
    e ∈ bucket all n ↔ e ∈ all ∧ all.count e = n := by
  simp [bucket]

theorem ranked_mem {all : List Edge} {e : Edge} : e ∈ ranked all ↔ e ∈ all := by
  constructor
  · intro used
    obtain ⟨n,_,seen⟩ := List.mem_flatMap.mp used
    exact ((bucket_mem all n e).mp seen).1
  · intro used
    exact List.mem_flatMap.mpr ⟨all.count e,List.mem_range.mpr (by
      have h := List.count_le_length (a := e) (l := all)
      omega),(bucket_mem all _ _).mpr ⟨used,rfl⟩⟩

private theorem nodup_bucket (all : List Edge) (n : Nat) : (bucket all n).Nodup :=
  (List.nodup_dedup _).filter _

theorem ranked_nodup (all : List Edge) : (ranked all).Nodup := by
  unfold ranked List.Nodup
  apply List.pairwise_flatMap.mpr
  refine ⟨fun n _ => nodup_bucket all n,?_⟩
  apply (List.nodup_range : (List.range (all.length + 1)).Nodup).imp
  intro m n distinct e inM d inN same
  subst d
  exact distinct (((bucket_mem all m e).mp inM).2.symm.trans ((bucket_mem all n e).mp inN).2)

theorem ranked_order (all : List Edge) :
    (ranked all).Pairwise (fun e d => all.count e ≤ all.count d) := by
  unfold ranked
  apply List.pairwise_flatMap.mpr
  constructor
  · intro n _
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj _
    have em := (bucket_mem all n _).mp (List.getElem_mem hi)
    have dm := (bucket_mem all n _).mp (List.getElem_mem hj)
    rw [em.2,dm.2]
  · apply (List.pairwise_lt_range (n := all.length + 1)).imp
    intro m n increasing e he d hd
    rw [((bucket_mem all m e).mp he).2,((bucket_mem all n d).mp hd).2]
    exact Nat.le_of_lt increasing

theorem build_forest (f : CNF Nat) : Forest (build f) :=
  (greedyTree_spans (ranked_nodup (deck f))).forest

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.BinaryWiring.PairForest
