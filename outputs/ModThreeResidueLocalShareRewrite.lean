import ModThreeResidueLocalShare

/-! Install certified equalities directly on the names of the emitted
formula, preserving all boundary projections. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 4900000
set_option maxRecDepth 20500

def plan (n : Nat) (cs : List Cell) (ps : List Proposal) : List (Nat × Nat) :=
  (ps.filter (certified cs)).map fun p => (place n p.1,place n p.2)

def representative (rs : List (Nat × Nat)) (i : Nat) : Nat :=
  ((rs.find? fun r => r.1 == i).map Prod.snd).getD i

def tentative (n : Nat) (cs : List Cell) (ps : List Proposal) : CNF Nat :=
  (assemble n cs).relabel (representative (plan n cs ps))

def reduce (n : Nat) (cs : List Cell) (ps : List Proposal) : CNF Nat :=
  let changed := tentative n cs ps
  if PositiveOneInExactThreeSAT.syntaxCheck changed then changed else assemble n cs

def privateIndices (p : F) : List Nat := (List.range 128).filter (privateName p)

def localPairs (p q : F) : List (Nat × Nat) :=
  (privateIndices p).flatMap fun i => (privateIndices q).map fun j => (i,j)

def candidates (cs : List Cell) (k l : Nat) : List Proposal :=
  (localPairs (readCell cs k).pole (readCell cs l).pole).map fun p => ((k,p.1),(l,p.2))

def pick (cs : List Cell) (k l : Nat) : Option Proposal :=
  (candidates cs k l).find? (certified cs)

def shareBetween (n : Nat) (cs : List Cell) (k l : Nat) : CNF Nat :=
  reduce n cs (pick cs k l).toList

theorem plan_sound {n : Nat} {cs : List Cell} {ps : List Proposal} {p : Nat × Nat}
    (used : p ∈ plan n cs ps) :
    n ≤ p.1 ∧ ∀ a : Nat → Bool,(assemble n cs).evalOne a = true → a p.1 = a p.2 := by
  obtain ⟨s,h,rfl⟩ := List.mem_map.mp used
  exact ⟨by unfold place; omega,fun a model => certified_equal (List.mem_filter.mp h).2 model⟩

theorem representative_boundary {n i : Nat} (cs : List Cell) (ps : List Proposal)
    (fit : i < n) : representative (plan n cs ps) i = i := by
  have none : (plan n cs ps).find? (fun r => r.1 == i) = none := by
    apply List.find?_eq_none.mpr
    intro r used
    have large := (plan_sound used).1
    have ne : r.1 ≠ i := by omega
    simp [ne]
  simp [representative,none]

theorem representative_semantics {n : Nat} {cs : List Cell} (ps : List Proposal)
    {a : Nat → Bool} (model : (assemble n cs).evalOne a = true) (i : Nat) :
    a (representative (plan n cs ps) i) = a i := by
  cases h : (plan n cs ps).find? (fun r => r.1 == i) with
  | none => simp [representative,h]
  | some r =>
    have used := List.mem_of_find?_eq_some h
    have eq : r.1 = i := beq_iff_eq.mp (List.find?_some (p := fun s : Nat × Nat => s.1 == i) h)
    simpa [representative,h,eq] using ((plan_sound used).2 a model).symm

theorem reduce_shape {n : Nat} {cs : List Cell} (valid : Valid n cs) (ps : List Proposal) :
    (reduce n cs ps).IsExactThreeDistinct ∧ OneSAT.positiveCheck (reduce n cs ps) = true := by
  unfold reduce
  dsimp only
  split
  · rename_i passed
    exact (PositiveOneInExactThreeSAT.syntaxCheck_iff _).mp passed
  · exact assemble_shape valid

theorem reduce_projects {n : Nat} {cs : List Cell} (ps : List Proposal) (b : Nat → Bool) :
    (∃ a : Nat → Bool,(∀ i < n,a i = b i) ∧ (reduce n cs ps).evalOne a = true) ↔
      ∃ a : Nat → Bool,(∀ i < n,a i = b i) ∧ (assemble n cs).evalOne a = true := by
  unfold reduce
  dsimp only
  split
  · constructor
    · rintro ⟨a,atBoundary,present⟩
      refine ⟨a ∘ representative (plan n cs ps),fun i hi => ?_,?_⟩
      · simpa [Function.comp_apply,representative_boundary cs ps hi] using atBoundary i hi
      · rwa [tentative,CNF.evalOne_relabel] at present
    · rintro ⟨a,atBoundary,present⟩
      refine ⟨a,atBoundary,?_⟩
      rw [tentative,CNF.evalOne_relabel]
      have same : a ∘ representative (plan n cs ps) = a :=
        funext (representative_semantics ps present)
      rwa [same]
  · rfl

theorem reduce_exact {n : Nat} {cs : List Cell} (ps : List Proposal) :
    (reduce n cs ps).OneSatisfiable ↔ (assemble n cs).OneSatisfiable := by
  constructor
  · rintro ⟨a,ma⟩
    obtain ⟨b,_,mb⟩ := (reduce_projects ps a).mp ⟨a,fun _ _ => rfl,ma⟩
    exact ⟨b,mb⟩
  · rintro ⟨a,ma⟩
    obtain ⟨b,_,mb⟩ := (reduce_projects ps a).mpr ⟨a,fun _ _ => rfl,ma⟩
    exact ⟨b,mb⟩

theorem share_between_exact (n : Nat) (cs : List Cell) (k l : Nat) :
    (shareBetween n cs k l).OneSatisfiable ↔ (assemble n cs).OneSatisfiable :=
  reduce_exact _

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Share
