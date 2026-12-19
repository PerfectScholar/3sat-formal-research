import ResidualNAEQuadraticSignedBalanceWidePortPrivatePairExtractNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Constraint (Balances encBalances encVertices)
open CliqueBalance.Recover.Scaled (reachSums reachable_sums_exact reach_poly)
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def shared (outside : List Nat) (r : Vertices) : Vertices := r.filter fun l=>outside.contains l.1

def privatePart (outside : List Nat) (r : Vertices) : Vertices := r.filter fun l=> !outside.contains l.1

def weights (r : Vertices) : List Nat := Reach.magnitudes (Gram.vector r)

def sums (r : Vertices) : List Nat := reachSums (List.range (r.length+1)) (weights r)

def fits (n w c s : Nat) : Bool :=
  decide (|(2*(c:Int)-(n:Int))+(2*(s:Int)-(w:Int))|≤1)

def permits (n w : Nat) (ss : List Nat) (c : Nat) : Bool := ss.any (fits n w c)

def mask (outside : List Nat) (r : Vertices) : List Nat :=
  let core := shared outside r
  let hidden := privatePart outside r
  let ws := weights hidden
  let ss := reachSums (List.range (hidden.length+1)) ws
  (List.range (core.length+1)).filter (permits core.length ws.sum ss)

def Allows (outside : List Nat) (r : Vertices) (a : Nat→Bool) : Prop :=
  (shared outside r).countP (Literal.eval a)∈mask outside r

theorem partition (outside : List Nat) (r : Vertices) : (shared outside r++privatePart outside r).Perm r :=
  List.filter_append_perm _ _

theorem public_scope (outside : List Nat) (r : Vertices) (l : Vertex) (lm : l∈shared outside r) :
    l.1∈outside := List.contains_iff_mem.mp (List.mem_filter.mp lm).2

theorem private_scope (outside : List Nat) (r : Vertices) (l : Vertex) (lm : l∈privatePart outside r) :
    l.1∉outside := by
  have h := (List.mem_filter.mp lm).2
  simpa using h

theorem sums_semantics (r : Vertices) (s : Nat) :
    s∈sums r↔∃ a : Nat→Bool,tally a r=2*(s:Int)-(weights r).sum := by
  rw [sums,weights,reachable_sums_exact (Reach.magnitude_bound r)]
  constructor
  · rintro ⟨ys,sub,rfl⟩
    obtain ⟨a,ha⟩ := Reach.selected_sublist (Reach.vector_nodup r) sub
    refine ⟨a,?_⟩
    rw [←Gram.vector_exact,Reach.read_picked,ha]
  · rintro ⟨a,eq⟩
    have h := Reach.read_picked a (Gram.vector r)
    rw [Gram.vector_exact] at h
    refine ⟨Reach.picked a (Gram.vector r),List.filter_sublist.map _,?_⟩
    omega

theorem local_exact (outside : List Nat) (r : Vertices) (a : Nat→Bool) :
    (∃ b : Nat→Bool,(∀ x∈outside,b x=a x) ∧ |tally b r|≤1)↔Allows outside r a := by
  let core := shared outside r
  let hidden := privatePart outside r
  have tallySplit (b : Nat→Bool) : tally b r=tally b core+tally b hidden := by
    rw [←tally_permuted b (partition outside r),tally_append]
  constructor
  · rintro ⟨b,same,fit⟩
    let s := (Reach.picked b (Gram.vector hidden)).sum
    have read : tally b hidden=2*(s:Int)-(weights hidden).sum := by
      rw [←Gram.vector_exact,Reach.read_picked]
      rfl
    have live := (sums_semantics hidden s).mpr ⟨b,read⟩
    have agree := Components.tally_agree b a core (fun l lm=>same _ (public_scope outside r l lm))
    rw [tallySplit,agree,read] at fit
    unfold Allows mask
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.lt_succ_of_le (List.countP_le_length ..)),?_⟩
    exact List.any_eq_true.mpr ⟨s,live,by simpa [fits,tally,core] using fit⟩
  · intro yes
    obtain ⟨_,test⟩ := List.mem_filter.mp yes
    obtain ⟨s,live,fit⟩ := List.any_eq_true.mp test
    obtain ⟨b,read⟩ := (sums_semantics hidden s).mp live
    let out (x : Nat) := if x∈outside then a x else b x
    have publicAgree (l : Vertex) (lm : l∈core) : out l.1=a l.1 := by
      simp [out,public_scope outside r l lm]
    have privateAgree (l : Vertex) (lm : l∈hidden) : out l.1=b l.1 := by
      simp [out,private_scope outside r l lm]
    refine ⟨out,fun x xm=>by simp [out,xm],?_⟩
    rw [tallySplit,Components.tally_agree out a core publicAgree,
      Components.tally_agree out b hidden privateAgree,read]
    exact (by simpa [fits,tally,core] using fit)

theorem mask_count (outside : List Nat) (r : Vertices) :
    (mask outside r).length≤(shared outside r).length+1 := by
  unfold mask
  exact (List.length_filter_le _ _).trans_eq List.length_range

#print axioms sums_semantics
#print axioms local_exact
#print axioms mask_count

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum

