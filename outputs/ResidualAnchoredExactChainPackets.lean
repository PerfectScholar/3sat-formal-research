import ResidualSignedPacketNative
import ResidualLinearTwoPinRingLiftQuotient
import ResidualAnchoredExactChainNative

/-! The signs erased by a single simultaneous packet pass become visible after quotienting. -/
namespace CanonicalResidual.LinearTwoPinMinimum.ExactChain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open AnchoredChain (name projected)
open CanonicalResidual.SemanticSupport
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open SevenBinary (firstUnit)

set_option maxHeartbeats 1000000

private theorem available_variant {n g : Nat} {phi : Nat → Nat} {f : CNF Nat}
    (included : (source n).relabel phi ⊆ f) (bound : g < n+2) (b c : Bool) :
    (projected n g ++ (if endpoint n g then [(mark g,b),(mark2 g,c)] else [(mark g,b)])).relabel phi
      ∈ f :=
  included (List.mem_map_of_mem (source_variants bound b c))

private theorem four_covered {f : CNF Nat} {x u v : Nat} {b c d : Bool}
    (variants : ∀ s t : Bool, [(x,b),(u,s),(v,t)] ∈ f) :
    SignedPacket.covers (f,(SignedPacket.onePacket ((x,b),(u,c),(v,d))).2) = true := by
  apply SignedPacket.covers_of_subset
  intro r used
  simp only [SignedPacket.onePacket,SignedPacket.four,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl <;> exact variants _ _

private theorem two_covered {f : CNF Nat} {x y u : Nat} {b c d : Bool}
    (variants : ∀ s : Bool, [(x,b),(y,c),(u,s)] ∈ f) :
    SignedPacket.covers (f,(SignedPacket.twoPacket ((x,b),(y,c),(u,d))).2) = true := by
  apply SignedPacket.covers_of_subset
  intro r used
  simp only [SignedPacket.twoPacket,SignedPacket.two,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> exact variants _

theorem relabel_coverage {n : Nat} {phi : Nat → Nat} {f : CNF Nat}
    (included : (source n).relabel phi ⊆ f) {r : Clause Nat} (listed : r ∈ (source n).relabel phi) :
    ∃ p ∈ SignedPacket.catalog r, SignedPacket.covers (f,p.2) = true := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp listed
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hs
  let g := group n k
  have hg : g < n+2 := group_bound (List.mem_range.mp hk)
  have shape : sourceRow n k = projected n g ++
      (if endpoint n g then [(mark g,low (digit n k)),(mark2 g,high (digit n k))]
       else [(mark g,low (digit n k))]) := source_row_form n k
  by_cases edge : endpoint n g
  · obtain ⟨x,body⟩ : ∃ x : Literal Nat, projected n g = [x] := by
      rcases edge with first | last
      · exact ⟨(name 0,true),by simp [projected,first]⟩
      · exact ⟨(name n,false),by simp [projected,last]⟩
    rcases x with ⟨u,s⟩
    have variants (b c : Bool) : [(phi u,s),(phi (mark g),b),(phi (mark2 g),c)] ∈ f := by
      simpa [body,edge,Clause.relabel] using available_variant included hg b c
    rw [shape,body,ite_eq_left edge]
    change ∃ p ∈ SignedPacket.catalog
      [(phi u,s),(phi (mark g),low (digit n k)),(phi (mark2 g),high (digit n k))],
      SignedPacket.covers (f,p.2) = true
    refine ⟨SignedPacket.onePacket
      ((phi u,s),(phi (mark g),low (digit n k)),(phi (mark2 g),high (digit n k))),?_,four_covered variants⟩
    simp [SignedPacket.catalog,SignedPacket.packets]
  · have head : g ≠ 0 := fun eq => edge (Or.inl eq)
    have tail : g ≠ n+1 := fun eq => edge (Or.inr eq)
    have body : projected n g = [(name (g-1),false),(name g,true)] := by simp [projected,head,tail]
    have variants (b : Bool) : [(phi (name (g-1)),false),(phi (name g),true),(phi (mark g),b)] ∈ f := by
      simpa [body,edge,Clause.relabel] using available_variant included hg b false
    rw [shape,body,ite_eq_right edge]
    change ∃ p ∈ SignedPacket.catalog
      [(phi (name (g-1)),false),(phi (name g),true),(phi (mark g),low (digit n k))],
      SignedPacket.covers (f,p.2) = true
    refine ⟨SignedPacket.twoPacket ((phi (name (g-1)),false),(phi (name g),true),(phi (mark g),low (digit n k))),
      ?_,two_covered variants⟩
    simp [SignedPacket.catalog,SignedPacket.packets]

theorem chain_quotient_width (n : Nat) :
    ∀ r ∈ SignedPacket.sweep (BinaryQuotient.prepare (RingLift.cofactor (source n))), r.length ≤ 2 := by
  rw [RingLift.quotient_exact_of_rows (source_shape n)]
  apply SignedPacket.sweep_width
  intro r hr
  exact Or.inr (relabel_coverage (fun _ h => List.mem_dedup.mpr h) (List.mem_dedup.mp hr))

def solveQuotient (f : CNF Nat) : Option Bool := SignedPacket.solve (BinaryQuotient.prepare f)

theorem solveQuotient_exact {f : CNF Nat} {b : Bool} (hit : solveQuotient f = some b) :
    b = true ↔ f.Satisfiable :=
  (SignedPacket.solve_exact hit).trans (BinaryQuotient.prepare_sat f)

theorem chain_quotient_decides (n : Nat) : solveQuotient (RingLift.cofactor (source n)) = some false := by
  let q := BinaryQuotient.prepare (RingLift.cofactor (source n))
  have width : ClauseMinimum.narrow (SignedPacket.sweep q) = true :=
    (ClauseMinimum.narrow_exact _).mpr (chain_quotient_width n)
  have value : TwoSAT.solve (SignedPacket.sweep q) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have pq : q.Satisfiable := by
      simpa only [CNF.Satisfiable,SignedPacket.sweep_model] using ((TwoSAT.solve_eq_true_iff _).mp yes).2
    exact source_unsat n ((RingLift.cofactor_sat _).mp ((BinaryQuotient.prepare_sat _).mp pq))
  change (if ClauseMinimum.narrow (SignedPacket.sweep q)
    then some (TwoSAT.solve (SignedPacket.sweep q)) else none) = some false
  rw [ite_eq_left width,value]

def solvePinned : CNF Nat × Clause Nat → Option Bool := AnchoredChain.afterUnit solveQuotient

theorem solvePinned_exact {f : CNF Nat} {ps : Clause Nat} {b : Bool} (hit : solvePinned (f,ps) = some b) :
    b = true ↔ (f.restrictList ps).Satisfiable :=
  AnchoredChain.afterUnit_exact (fun h => solveQuotient_exact h) hit

theorem solvePinned_poly :
    ComputableInPolyTime solvePinned (encPair encCNF BatchBinary.encRow) (encOption encBool) :=
  AnchoredChain.afterUnit_poly (SignedPacket.solve_poly.comp BinaryQuotient.prepare_poly)

attribute [local irreducible] solveQuotient RingLift.Singleton.input CNF.restrict in
theorem hard_input_decides (n : Nat) : solvePinned (hardInput n,RingLift.pins) = some false := by
  let f := source n
  have first : firstUnit ((RingLift.Singleton.input f).restrictList RingLift.pins) =
      some [(RingLift.Singleton.fresh f,true)] := by
    rw [RingLift.Singleton.restrict_two]
    rfl
  change ((firstUnit ((RingLift.Singleton.input f).restrictList RingLift.pins)).elim none (fun r =>
    solveQuotient (((RingLift.Singleton.input f).restrictList RingLift.pins).restrictList [r.headD (0,false)]))) = _
  rw [first,Option.elim_some]
  have pinsEq :
      ((RingLift.Singleton.input f).restrictList RingLift.pins).restrictList
        [[(RingLift.Singleton.fresh f,true)].headD (0,false)] =
      (RingLift.Singleton.input f).restrictList (RingLift.Singleton.allPins f) := rfl
  rw [pinsEq,RingLift.Singleton.restrict_all]
  exact chain_quotient_decides n

end CanonicalResidual.LinearTwoPinMinimum.ExactChain
