import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourStarHornJointLocalPositionsBarrier
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Girth

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions.Sparse

open ColourApexFold (Edge adjacent adjacent_iff adjacent_symm)
open ColourApexFold.SquareParityPadding (Loopless)
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 15000
set_option maxHeartbeats 1550000

noncomputable section

local instance (priority := low) (p : Prop) : Decidable p := Classical.propDecidable p

def asSimple (g : ColourGraph) (loopless : Loopless g) : SimpleGraph Nat where
  Adj u v := adjacent g u v = true
  symm := ⟨by intro u v edge; exact (adjacent_symm g v u).trans edge⟩
  loopless := ⟨by
    intro u edge
    rcases adjacent_iff.mp edge with bad | bad <;> exact loopless _ bad rfl⟩

def edgesOn (G : SimpleGraph Nat) (s : Finset Nat) : Finset (Sym2 Nat) :=
  s.sym2.filter (fun e => e ∈ G.edgeSet)

def nearIn (G : SimpleGraph Nat) (s : Finset Nat) (x : Nat) : Finset Nat :=
  s.filter (fun y => G.Adj x y)

theorem mem_edgesOn {G : SimpleGraph Nat} {s : Finset Nat} {x y : Nat} :
    s(x,y) ∈ edgesOn G s ↔ x ∈ s ∧ y ∈ s ∧ G.Adj x y := by
  simp only [edgesOn,Finset.mem_filter,Finset.mk_mem_sym2_iff,SimpleGraph.mem_edgeSet,and_assoc]

theorem mem_nearIn {G : SimpleGraph Nat} {s : Finset Nat} {x y : Nat} :
    y ∈ nearIn G s x ↔ y ∈ s ∧ G.Adj x y := Finset.mem_filter

theorem edges_subset {G : SimpleGraph Nat} {s t : Finset Nat} (sub : s ⊆ t) :
    edgesOn G s ⊆ edgesOn G t := by
  intro e
  induction e using Sym2.ind with
  | h a b =>
    intro used
    obtain ⟨ha,hb,edge⟩ := mem_edgesOn.mp used
    exact mem_edgesOn.mpr ⟨sub ha,sub hb,edge⟩

def SparseUpTo (G : SimpleGraph Nat) (n : Nat) : Prop :=
  ∀ s : Finset Nat, s.Nonempty → s.card ≤ n → (edgesOn G s).card < s.card

def LongCycles (G : SimpleGraph Nat) (n : Nat) : Prop :=
  ∀ (x : Nat) (w : G.Walk x x), w.IsCycle → n < w.length

theorem edge_count_induced (G : SimpleGraph Nat) (s : Finset Nat) :
    (edgesOn G s).card = (G.induce (↑s : Set Nat)).edgeFinset.card := by
  classical
  let e : (↑s : Set Nat) ↪ Nat := Function.Embedding.subtype (· ∈ (↑s : Set Nat))
  let H := G.induce (↑s : Set Nat)
  have layout : (H.edgeFinset.map e.sym2Map) = edgesOn G s := by
    ext edge
    induction edge using Sym2.ind with
    | h a b =>
      rw [Finset.mem_map,mem_edgesOn]
      constructor
      · rintro ⟨w,hw,eq⟩
        induction w using Sym2.ind with
        | h x y =>
          have xy : G.Adj x.val y.val := (H.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp hw)
          change s(x.val,y.val) = s(a,b) at eq
          rcases Sym2.eq_iff.mp eq with ⟨first,last⟩ | ⟨first,last⟩
          · subst a; subst b
            exact ⟨x.property,y.property,xy⟩
          · subst a; subst b
            exact ⟨y.property,x.property,xy.symm⟩
      · rintro ⟨ha,hb,edge⟩
        exact ⟨s(⟨a,ha⟩,⟨b,hb⟩),SimpleGraph.mem_edgeFinset.mpr ((H.mem_edgeSet).mpr edge),rfl⟩
  rw [← layout,Finset.card_map]

theorem degree_count_induced (G : SimpleGraph Nat) (s : Finset Nat) (x : (↑s : Set Nat)) :
    (nearIn G s x.val).card = (G.induce (↑s : Set Nat)).degree x := by
  classical
  let e : (↑s : Set Nat) ↪ Nat := Function.Embedding.subtype (· ∈ (↑s : Set Nat))
  let H := G.induce (↑s : Set Nat)
  have layout : ((H.neighborFinset x).map e) = nearIn G s x.val := by
    ext y
    rw [Finset.mem_map,mem_nearIn]
    constructor
    · rintro ⟨v,used,rfl⟩
      exact ⟨v.property,(H.mem_neighborFinset x v).mp used⟩
    · rintro ⟨inSet,seen⟩
      exact ⟨⟨y,inSet⟩,(H.mem_neighborFinset x ⟨y,inSet⟩).mpr seen,rfl⟩
  rw [← layout,Finset.card_map,SimpleGraph.card_neighborFinset_eq_degree]

theorem long_cycles_sparse {G : SimpleGraph Nat} {n : Nat} (long : LongCycles G n) :
    SparseUpTo G n := by
  classical
  intro s nonempty size
  rw [edge_count_induced]
  let H := G.induce (↑s : Set Nat)
  have acyclic : H.IsAcyclic := by
    intro x w cycle
    let emb : H ↪g G := SimpleGraph.Embedding.induce (↑s : Set Nat)
    have longer := long (emb x) (w.map emb.toHom) (cycle.map emb.injective)
    rw [SimpleGraph.Walk.length_map] at longer
    have bounded : w.length ≤ s.card := by
      have nd := cycle.nodup_dropLast_support
      have fit := List.Nodup.length_le_of_subset nd (l₂ := Finset.univ.toList)
        (fun v _ => Finset.mem_toList.mpr (Finset.mem_univ v))
      simpa [SimpleGraph.Walk.length_support,List.length_dropLast] using fit
    omega
  have : Nonempty (↑s : Set Nat) := ⟨⟨nonempty.choose,nonempty.choose_spec⟩⟩
  have sparse := acyclic.ncard_edgeSet_add_one_le_card
  rw [Set.ncard_eq_toFinset_card',Nat.card_eq_fintype_card] at sparse
  change H.edgeFinset.card + 1 ≤ Fintype.card (↑s : Set Nat) at sparse
  have vertices : Fintype.card (↑s : Set Nat) = s.card := by simp
  rw [vertices] at sparse
  exact Nat.lt_of_succ_le sparse

def Closed (G : SimpleGraph Nat) (s : Set Nat) : Prop :=
  ∀ x a b, G.Adj x a → G.Adj x b → a ∈ s → b ∈ s → a ≠ b → x ∈ s

def hull (G : SimpleGraph Nat) (s : Finset Nat) : Set Nat :=
  {x | ∀ t : Set Nat, Closed G t → (↑s : Set Nat) ⊆ t → x ∈ t}

theorem in_hull {G : SimpleGraph Nat} {s : Finset Nat} : (↑s : Set Nat) ⊆ hull G s :=
  fun _ hs _ _ contains => contains hs

theorem hull_mono {G : SimpleGraph Nat} {s t : Finset Nat} (sub : s ⊆ t) : hull G s ⊆ hull G t :=
  fun _ hx out closed has => hx out closed (fun _ h => has (sub h))

theorem hull_closed (G : SimpleGraph Nat) (s : Finset Nat) : Closed G (hull G s) := by
  intro x a b xa xb ha hb ab out good contains
  exact good x a b xa xb (ha _ good contains) (hb _ good contains) ab

theorem hull_empty (G : SimpleGraph Nat) : hull G ∅ = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  exact hx ∅ (by intro u a b _ _ aEmpty; cases aEmpty) (by simp)

private theorem adds_two_edges {G : SimpleGraph Nat} {t : Finset Nat} {x a b : Nat}
    (outside : x ∉ t) (ha : a ∈ t) (hb : b ∈ t) (apart : a ≠ b)
    (xa : G.Adj x a) (xb : G.Adj x b) :
    (edgesOn G t).card + 2 ≤ (edgesOn G (insert x t)).card := by
  classical
  have newA : s(x,a) ∉ edgesOn G t := fun used => outside (mem_edgesOn.mp used).1
  have newB : s(x,b) ∉ edgesOn G t := fun used => outside (mem_edgesOn.mp used).1
  have neq : s(x,a) ≠ s(x,b) := by
    intro eq
    rcases Sym2.eq_iff.mp eq with ⟨_,second⟩ | ⟨first,_⟩
    · exact apart second
    · exact outside (first.symm ▸ hb)
  have other : s(x,a) ∉ insert s(x,b) (edgesOn G t) := by simpa [neq] using newA
  have embedded : insert s(x,a) (insert s(x,b) (edgesOn G t)) ⊆ edgesOn G (insert x t) := by
    intro e found
    rcases Finset.mem_insert.mp found with rfl | used
    · exact mem_edgesOn.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem ha,xa⟩
    · rcases Finset.mem_insert.mp used with rfl | original
      · exact mem_edgesOn.mpr ⟨Finset.mem_insert_self _ _,Finset.mem_insert_of_mem hb,xb⟩
      · exact edges_subset (Finset.subset_insert _ _) original
  simpa only [Finset.card_insert_of_notMem other,Finset.card_insert_of_notMem newB,Nat.add_assoc] using
    Finset.card_le_card embedded

theorem hull_finite_and_small {G : SimpleGraph Nat} (sparse : SparseUpTo G 20) {s : Finset Nat}
    (size : s.card ≤ 10) :
    ∃ closed : Finset Nat, (↑closed : Set Nat) = hull G s ∧ closed.card ≤ 19 := by
  classical
  by_cases empty : s = ∅
  · subst s
    exact ⟨∅,by simp [hull_empty],by simp⟩
  have existsSeed : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  have seedPos : 0 < s.card := Finset.card_pos.mpr existsSeed
  have build (fuel : Nat) : ∀ t : Finset Nat,
      fuel+t.card = 2*s.card → s ⊆ t → 2*(t.card-s.card) ≤ (edgesOn G t).card →
      (↑t : Set Nat) ⊆ hull G s →
      ∃ closed : Finset Nat, (↑closed : Set Nat) = hull G s ∧ closed.card ≤ 19 := by
    induction fuel with
    | zero =>
      intro t count includes density _
      have low := Finset.card_le_card includes
      have bound : t.card ≤ 20 := by omega
      have wood := sparse t (existsSeed.mono includes) bound
      omega
    | succ fuel ih =>
      intro t count includes density mandatory
      by_cases closed : Closed G (↑t : Set Nat)
      · exact ⟨t,Set.Subset.antisymm mandatory (fun _ found => found _ closed includes),by omega⟩
      · unfold Closed at closed
        push Not at closed
        obtain ⟨x,a,b,xa,xb,ha,hb,apart,outside⟩ := closed
        let next := insert x t
        have len : next.card = t.card+1 := Finset.card_insert_of_notMem outside
        have old : s.card ≤ t.card := Finset.card_le_card includes
        have denseNext : 2*(next.card-s.card) ≤ (edgesOn G next).card := by
          have grows := adds_two_edges outside ha hb apart xa xb
          change _ ≤ (edgesOn G next).card at grows
          omega
        have newPart : x ∈ hull G s :=
          hull_closed G s x a b xa xb (mandatory ha) (mandatory hb) apart
        exact ih next (by omega) (includes.trans (Finset.subset_insert _ _)) denseNext
          (by
            intro z live
            rcases Finset.mem_insert.mp live with rfl | old
            · exact newPart
            · exact mandatory old)
  exact build s.card s (by omega) (fun _ ha => ha) (by simp) in_hull

end

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.LocalPositions.Sparse
