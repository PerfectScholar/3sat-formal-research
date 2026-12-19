import ResidualColourNeighbourhoodBoundaryNAEWeightedGeneralSharing

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Pruning

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

def livePacket (anchor : Lit) (p : Packet) : Bool :=
  !tautology (anchor::p.1)

def prune (anchor : Lit) (ps : List Packet) : List Packet :=
  ps.filter (livePacket anchor)

theorem tautology_mono {r s : Row} (sub : r⊆s) (yes : tautology r=true) :
    tautology s=true := by
  unfold tautology at yes ⊢
  obtain ⟨l,lm,opp⟩ := List.any_eq_true.mp yes
  exact List.any_eq_true.mpr ⟨l,sub lm,List.contains_iff_mem.mpr (sub (List.contains_iff_mem.mp opp))⟩

theorem dead_extension (anchor : Lit) (c : Cell) (d : Packet) (p : Pay)
    (dead : livePacket anchor d=false) : livePacket anchor (c.1++d.1,p)=false := by
  have h : tautology (anchor::d.1)=true := by simpa [livePacket] using dead
  have sub : anchor::d.1⊆anchor::(c.1++d.1) := by
    intro l lm
    rcases List.mem_cons.mp lm with rfl | lm
    · exact List.mem_cons_self
    · exact List.mem_cons.mpr (Or.inr (List.mem_append_right _ lm))
  simp [livePacket,tautology_mono sub h]

theorem prune_combine (anchor : Lit) (r : WeightedRow) (next : List Packet) :
    prune anchor (combine r (prune anchor next))=prune anchor (combine r next) := by
  have each (c : Cell) :
      prune anchor ((prune anchor next).map (fun d=>(c.1++d.1,addPay (statePay r.2 c.2) d.2)))=
      prune anchor (next.map (fun d=>(c.1++d.1,addPay (statePay r.2 c.2) d.2))) := by
    unfold prune
    rw [List.filter_map,List.filter_map,List.filter_filter]
    congr 1
    apply List.filter_congr
    intro d _
    cases h : livePacket anchor d
    · simp [Function.comp_apply,dead_extension anchor c d _ h]
    · simp
  unfold combine
  let xs := cells r.1
  change prune anchor (xs.flatMap (fun c=>(prune anchor next).map
      (fun d=>(c.1++d.1,addPay (statePay r.2 c.2) d.2))))=
    prune anchor (xs.flatMap (fun c=>next.map
      (fun d=>(c.1++d.1,addPay (statePay r.2 c.2) d.2))))
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.flatMap_cons,prune,List.filter_append] at ih ⊢
    exact congrArg₂ List.append (each c) ih

def packetsPruned (anchor : Lit) (arms : WeightedFormula) : List Packet :=
  match arms with
  | [] => [([],0,0)]
  | r::rs => prune anchor (combine r (packetsPruned anchor rs))

theorem singleton_live (anchor : Lit) : livePacket anchor ([],0,0)=true := by
  rcases anchor with ⟨x,b⟩
  cases b <;> simp [livePacket,tautology,opposite]

theorem pruned_is_filter (anchor : Lit) (arms : WeightedFormula) :
    packetsPruned anchor arms=prune anchor (packets arms) := by
  induction arms with
  | nil =>
    have h := singleton_live anchor
    simp [packetsPruned,packets,prune,h]
  | cons r rs ih =>
    rw [packetsPruned,ih,prune_combine]
    rfl

theorem dead_penalty (anchor : Lit) (p : Packet) (w : Int) (a : Nat→Bool)
    (dead : livePacket anchor p=false) : penalty w (anchor::p.1) a=0 := by
  have yes : tautology (anchor::p.1)=true := by simpa [livePacket] using dead
  have eq := clean_weighted_cost (anchor::p.1,w) a
  simp [cleanWeighted,clean,yes,cost] at eq
  exact eq.symm

theorem prune_cost (anchor : Lit) (ps : List Packet) (a : Nat→Bool) (price : Pay→Int) :
    ((prune anchor ps).map (fun p=>penalty (price p.2) (anchor::p.1) a)).sum =
      (ps.map (fun p=>penalty (price p.2) (anchor::p.1) a)).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases h : livePacket anchor p
    · have zero := dead_penalty anchor p (price p.2) a h
      simp [prune,h,zero] at ih ⊢
      exact ih
    · simp [prune,h] at ih ⊢
      exact ih

theorem pruned_select (anchor : Lit) (arms : WeightedFormula) (a : Nat→Bool) (price : Pay→Int) :
    ((packetsPruned anchor arms).map (fun p=>penalty (price p.2) (anchor::p.1) a)).sum =
      price (totals anchor arms a) := by
  rw [pruned_is_filter,prune_cost,packets_select]

theorem pruned_length (anchor : Lit) (arms : WeightedFormula) :
    (packetsPruned anchor arms).length≤(packets arms).length := by
  rw [pruned_is_filter]
  exact List.length_filter_le ..

def anchorLiteral : Lit := (1,true)
def unitArm : WeightedRow := ([anchorLiteral],1)

private theorem live_repeated (n : Nat) (p : Pay) :
    livePacket anchorLiteral (List.replicate n anchorLiteral,p)=true := by
  have no : tautology (anchorLiteral::List.replicate n anchorLiteral)=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨l,lm,opp⟩ := List.any_eq_true.mp yes
    have equal (q : Lit) (qm : q∈anchorLiteral::List.replicate n anchorLiteral) : q=anchorLiteral := by
      rcases List.mem_cons.mp qm with e | e
      · exact e
      · exact (List.mem_replicate.mp e).2
    have le := equal l lm
    have op := equal (opposite l) (List.contains_iff_mem.mp opp)
    rw [le] at op
    exact (show opposite anchorLiteral≠anchorLiteral by decide +kernel) op
  simp [livePacket,no]

private theorem dead_repeated (n : Nat) (p : Pay) :
    livePacket anchorLiteral (opposite anchorLiteral::List.replicate n anchorLiteral,p)=false := by
  have yes : tautology (anchorLiteral::opposite anchorLiteral::List.replicate n anchorLiteral)=true :=
    List.any_eq_true.mpr ⟨anchorLiteral,List.mem_cons_self,List.contains_iff_mem.mpr (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  simp [livePacket,yes]

theorem repeated_pruned (n : Nat) :
    packetsPruned anchorLiteral (List.replicate n unitArm)=[(List.replicate n anchorLiteral,(n:Int),0)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,packetsPruned,ih]
    change prune anchorLiteral [(anchorLiteral::List.replicate n anchorLiteral,(1+(n:Int),0+0)),
      (opposite anchorLiteral::List.replicate n anchorLiteral,(0+(n:Int),1+0))]=_
    rw [←List.replicate_succ]
    simp [prune,live_repeated,dead_repeated,Int.add_comm]

theorem repeated_stream_saving (n : Nat) :
    (packetsPruned anchorLiteral (List.replicate n unitArm)).length=1 ∧
      (packets (List.replicate n unitArm)).length=2^n := by
  rw [repeated_pruned]
  refine ⟨rfl,?_⟩
  have h := singleton_packet_count (List.replicate n unitArm)
    (fun r rm=>by obtain ⟨_,rfl⟩ := List.mem_replicate.mp rm; rfl)
  simpa using h

def packetsPrunedWithin (k : Nat) (anchor : Lit) (arms : WeightedFormula) : List Packet :=
  match k,arms with
  | 0,_ => [([],0,0)]
  | _+1,[] => [([],0,0)]
  | j+1,r::rs => prune anchor (combine r (packetsPrunedWithin j anchor rs))

theorem pruned_within_exact (k : Nat) (anchor : Lit) (arms : WeightedFormula) (fit : arms.length≤k) :
    packetsPrunedWithin k anchor arms=packetsPruned anchor arms := by
  induction k generalizing arms with
  | zero =>
    have h : arms=[] := List.length_eq_zero_iff.mp (by omega)
    subst arms
    rfl
  | succ k ih =>
    cases arms with
    | nil => rfl
    | cons r rs =>
      change prune anchor (combine r (packetsPrunedWithin k anchor rs))=_
      rw [ih rs (by simp at fit; omega)]
      rfl

#print axioms prune_combine
#print axioms pruned_is_filter
#print axioms pruned_select
#print axioms repeated_pruned
#print axioms repeated_stream_saving
#print axioms pruned_within_exact

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Pruning

