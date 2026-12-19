import ResidualCNFParityEliminationSupportSeparatorsNative

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Separators.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Eqn)
open CanonicalResidual.AffineAbsorption (State)

set_option maxHeartbeats 3300000
set_option maxRecDepth 9300

def center : Edge := (1,2)

def left (i : Nat) : Edge := (1,i+3)

def right (i : Nat) : Edge := (2,i+3)

def bank (n : Nat) : List Edge := (0,1) :: (List.range n).flatMap (fun i => [(0,i+2),(1,i+2)])

def lifted (e : Edge) : Edge := (e.1+1,e.2+1)

def taut (e : Edge) : List ParityLiteral := [([e.1,e.2],false),([e.1,e.2],true)]

def book (n : Nat) : ParityCNF := (bank n).map taut

def key (e : Edge) : Nat := port (edgeId e)

theorem book_shape (n : Nat) : Shape (book n) := by
  intro r used
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp used
  have small : d.1 < d.2 := by
    rcases List.mem_cons.mp hd with rfl | used
    · decide
    · obtain ⟨i,_,edgeUsed⟩ := List.mem_flatMap.mp used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at edgeUsed
      rcases edgeUsed with rfl | rfl <;> simp
  simp [taut,Nat.ne_of_lt small]

private theorem edge_of_bank {n : Nat} {d : Edge} (used : d ∈ bank n) :
    edgeOf [d.1,d.2] = some (lifted d) := by
  have ascending : d.1 ≤ d.2 := by
    rcases List.mem_cons.mp used with rfl | later
    · decide
    · obtain ⟨i,_,listed⟩ := List.mem_flatMap.mp later
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl <;> simp
  simp [edgeOf,lifted,min_eq_left ascending,max_eq_right ascending]

private theorem active_book (n : Nat) : activeRows (book n) = book n := by
  apply List.filter_eq_self.mpr
  rintro r h
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem support_book (n : Nat) (e : Edge) :
    e ∈ supportEdges (book n) ↔ e = center ∨ ∃ i < n, e = left i ∨ e = right i := by
  have used : e ∈ supportEdges (book n) ↔ ∃ d ∈ bank n, e = lifted d := by
    rw [supportEdges,active_book]
    simp only [List.mem_dedup,List.mem_flatMap,List.mem_flatten]
    constructor
    · rintro ⟨l,⟨r,hr,hl⟩,eq⟩
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
      simp only [taut,List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> exact ⟨d,hd,by simpa [edge_of_bank hd] using eq⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨([d.1,d.2],false),⟨taut d,List.mem_map_of_mem hd,List.mem_cons_self⟩,
        by simp [edge_of_bank hd]⟩
  rw [used]
  constructor
  · rintro ⟨d,hd,rfl⟩
    rcases List.mem_cons.mp hd with rfl | rest
    · exact Or.inl rfl
    · obtain ⟨i,hi,both⟩ := List.mem_flatMap.mp rest
      simp only [List.mem_cons,List.not_mem_nil,or_false] at both
      rcases both with rfl | rfl
      · exact Or.inr ⟨i,List.mem_range.mp hi,Or.inl rfl⟩
      · exact Or.inr ⟨i,List.mem_range.mp hi,Or.inr rfl⟩
  · rintro (rfl | ⟨i,hi,eq⟩)
    · exact ⟨(0,1),List.mem_cons_self,rfl⟩
    · have inRange := List.mem_range.mpr hi
      rcases eq with rfl | rfl
      · exact ⟨(0,i+2),List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,inRange,List.mem_cons_self⟩),rfl⟩
      · exact ⟨(1,i+2),List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,inRange,by simp⟩),rfl⟩

theorem frame_book (n : Nat) :
    labelFrame (book n) = (bank n).map (fun d => [(key (lifted d),false),(key (lifted d),true)]) := by
  rw [labelFrame,toTwoCNF,active_book]
  simp only [CNF.relabel,book,List.map_map]
  apply List.map_congr_left
  intro d hd
  have route := edge_of_bank hd
  simp [taut,emitLiteral,Clause.relabel,key,route]

theorem book_frame_taut (n : Nat) (a : Nat → Bool) : (labelFrame (book n)).eval a = true := by
  rw [frame_book]
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c hc
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp hc
  cases h : a (key (lifted d)) <;> simp [Clause.eval_cons,Literal.eval,h]

private theorem two_mem_sites (n : Nat) : 1 ∈ sites (book n) ∧ 2 ∈ sites (book n) := by
  have root := (support_book n center).mpr (Or.inl rfl)
  exact ⟨List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨center,root,by simp [center]⟩),
    List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨center,root,by simp [center]⟩)⟩

private theorem center_listed (n : Nat) : center ∈ cuts (book n) :=
  List.mem_flatMap.mpr ⟨1,(two_mem_sites n).1,List.mem_map_of_mem (f := (1, ·)) (two_mem_sites n).2⟩

private theorem condition_center (b : Bool) : (condition center b (wire center)).vars = [key center] := by
  simp [condition,wire,fixed,center,key,port_ne_node]

private theorem condition_left (b : Bool) (i : Nat) :
    (condition center b (wire (left i))).vars = [node (i+3),key (left i)] := by
  have first : node (i+3) ≠ node 1 := by unfold node; omega
  have second : node (i+3) ≠ node 2 := by unfold node; omega
  simp [condition,wire,fixed,center,left,key,port_ne_node,first,second]

private theorem condition_right (b : Bool) (i : Nat) :
    (condition center b (wire (right i))).vars = [node (i+3),key (right i)] := by
  have first : node (i+3) ≠ node 1 := by unfold node; omega
  have second : node (i+3) ≠ node 2 := by unfold node; omega
  simp [condition,wire,fixed,center,right,key,port_ne_node,first,second]

private def tag (v : Nat) : Nat := if v % 2 = 0 then v/2 else v.div2.unpair.2

private theorem tag_node (v : Nat) : tag (node v) = v := by
  have even : node v % 2 = 0 := by unfold node; omega
  have half : node v / 2 = v := by unfold node; omega
  simp [tag,even,half]

private theorem tag_key (e : Edge) : tag (key e) = e.2 := by
  have odd : key e % 2 ≠ 0 := by unfold key port; omega
  have half : (key e).div2 = edgeId e := by
    rw [Nat.div2_val]
    unfold key port
    omega
  simp [tag,odd,half,edgeId]

private theorem wire_tag_aux (b : Bool) {e : Edge}
    (choice : e = center ∨ ∃ i, e = left i ∨ e = right i)
    {v : Nat} (used : v ∈ (condition center b (wire e)).vars) : tag v = e.2 := by
  rcases choice with rfl | ⟨i,rfl | rfl⟩
  · simp only [condition_center,List.mem_cons,List.not_mem_nil,or_false] at used
    rw [used,tag_key]
  · simp only [condition_left,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact tag_node _
    · exact tag_key _
  · simp only [condition_right,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact tag_node _
    · exact tag_key _

private theorem wire_tag (n : Nat) (b : Bool) {e : Edge} (he : e ∈ supportEdges (book n))
    {v : Nat} (used : v ∈ (condition center b (wire e)).vars) : tag v = e.2 := by
  apply wire_tag_aux b _ used
  rcases (support_book n e).mp he with eq | ⟨i,_,entry⟩
  · exact Or.inl eq
  · exact Or.inr ⟨i,entry⟩

private theorem stable (n : Nat) (b : Bool) :
    ∀ r ∈ Components.scaffold (grounded (book n) center b), ∀ a ∈ r, ∀ c ∈ r, tag a.1 = tag c.1 := by
  intro r used
  rcases List.mem_append.mp used with frame | constraints
  · change r ∈ labelFrame (book n) at frame
    rw [frame_book] at frame
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp frame
    intro a ha c hc
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hc
    rcases ha with rfl | rfl <;> rcases hc with rfl | rfl <;> rfl
  · obtain ⟨row,hr,rfl⟩ := List.mem_map.mp constraints
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    intro a ha c hc
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
    exact (wire_tag n b he hu).trans (wire_tag n b he hv).symm

theorem local_book_bound (n : Nat) (b : Bool) (ns : List Nat)
    (region : ns ∈ Components.scopes (grounded (book n) center b)) :
    (Components.localState (grounded (book n) center b) ns).1.length ≤ 2 := by
  obtain ⟨t,_,constant⟩ := Components.scope_tag tag (stable n b) region
  let chosen := (supportEdges (book n)).filter fun e =>
    (condition center b (wire e)).vars.any ns.contains
  have count : (Components.localState (grounded (book n) center b) ns).1.length = chosen.length := by
    simp only [Components.localState,grounded,wireBoard,List.filter_map,List.map_map,List.length_map,chosen]
    rfl
  have rightEnd (e : Edge) (he : e ∈ chosen) : e.2 = t := by
    have ⟨seen,hit⟩ := List.mem_filter.mp he
    obtain ⟨v,inRow,mem⟩ := List.any_eq_true.mp hit
    exact (wire_tag n b seen inRow).symm.trans (constant v (List.contains_iff_mem.mp mem))
  let upper := if t = 2 then [center] else [left (t-3),right (t-3)]
  have subset : chosen ⊆ upper := by
    intro e he
    have seen := (List.mem_filter.mp he).1
    have endEq := rightEnd e he
    rcases (support_book n e).mp seen with rfl | ⟨i,_,rfl | rfl⟩
    · have eq : t = 2 := endEq.symm
      simp [upper,eq]
    · have eq : t = i+3 := endEq.symm
      have different : t ≠ 2 := by omega
      have sub : t - 3 = i := by omega
      simp [upper,different,sub]
    · have eq : t = i+3 := endEq.symm
      have different : t ≠ 2 := by omega
      have sub : t - 3 = i := by omega
      simp [upper,different,sub]
  rw [count]
  have distinct : chosen.Nodup := (supportEdges_nodup (book n)).filter _
  have len : chosen.length ≤ upper.length := distinct.length_le_of_subset subset
  exact len.trans (by unfold upper; split <;> simp)

theorem book_first_phase (n : Nat) : (inspect 2 (book n) center).isSome = true :=
  inspect_total_of_local_bound (book_shape n) (local_book_bound n)

theorem book_satisfiable (n : Nat) : parityEval (book n) (fun _ => false) = true := by
  apply List.all_eq_true.mpr
  intro r used
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp used
  rfl

theorem book_solved (n : Nat) : run 2 (book n) = some true := by
  have got := run_covers_cut (book_shape n) (center_listed n) (book_first_phase n)
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp got
  have yes := (run_exact answer).mpr ⟨_,book_satisfiable n⟩
  simpa [yes] using answer

def petal (i : Nat) (different : Bool) : ParityCNF :=
  [[([0,i+2],false),([1,i+2],!different)],[([0,i+2],true),([1,i+2],different)]]

def aligned : ParityCNF := taut (0,1) :: (petal 0 false ++ petal 1 false)

def conflicting : ParityCNF := taut (0,1) :: (petal 0 false ++ petal 1 true)

theorem same_petal_support : supportEdges aligned = supportEdges conflicting := by decide +kernel

theorem opposite_petal_results : inspect 2 aligned center = some true ∧
    inspect 2 conflicting center = some false := by decide +kernel

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Separators.Controls
