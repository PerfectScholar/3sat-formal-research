import ResidualProbeSharedSeedPairCoverSignedInteractionMerge
import CslibFrontier.Algorithms.Lean.MaxFlow.EdmondsKarp

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction

open TwoPortPrices (Prices atMask)
open Cslib.Algorithms.Lean.MaxFlow
open scoped BigOperators

abbrev Arc := (Nat × Nat) × Nat

def names (rows : List Term) : List Nat := vertices (rows.map Prod.fst)

def place (ns : List Nat) (x : Nat) : Nat := ns.idxOf x+2

def leftPrice (p : Prices) (a : Bool) : Nat := if a then p.left+p.both else p.empty+p.right

def rightPrice (p : Prices) (b : Bool) : Nat := if b then p.right+p.both else p.empty+p.left

def coupling (p : Prices) : Nat := offDiagonal p-diagonal p

theorem two_sides_value {p : Prices} (good : Submodular p) (a b : Bool) :
    leftPrice p a+rightPrice p b+(if a = b then 0 else coupling p) =
      2*atMask p a b+offDiagonal p := by
  change diagonal p ≤ offDiagonal p at good
  cases a <;> cases b <;>
    simp [leftPrice,rightPrice,coupling,atMask,offDiagonal,diagonal] at good ⊢ <;> omega

def arcsFor (ns : List Nat) (r : Term) : List Arc :=
  let u := place ns r.1.1
  let v := place ns r.1.2
  let p := r.2
  if r.1.1 = r.1.2 then [((0,u),2*p.empty),((u,1),2*p.both)]
  else [((0,u),leftPrice p false),((u,1),leftPrice p true),
    ((0,v),rightPrice p false),((v,1),rightPrice p true),((u,v),coupling p),((v,u),coupling p)]

def offset (r : Term) : Nat := if r.1.1 = r.1.2 then 0 else offDiagonal r.2

def cutOffset (rows : List Term) : Nat := (rows.map offset).sum

def arcs (ns : List Nat) (rows : List Term) : List Arc := rows.flatMap (arcsFor ns)

def paidArc (s : Assignment) (a : Arc) : Nat := if s a.1.1 && !s a.1.2 then a.2 else 0

def paidArcs (s : Assignment) (as : List Arc) : Nat := (as.map (paidArc s)).sum

theorem arcs_for_value (ns : List Nat) (r : Term) (s : Assignment)
    (on : s 0 = true) (off : s 1 = false)
    (good : r.1.1 = r.1.2 ∨ Submodular r.2) :
    paidArcs s (arcsFor ns r) =
      2*atMask r.2 (s (place ns r.1.1)) (s (place ns r.1.2))+offset r := by
  by_cases loop : r.1.1 = r.1.2
  · cases bit : s (place ns r.1.2) <;> simp [arcsFor,offset,loop,paidArcs,paidArc,on,off,atMask,bit]
  · have balance := two_sides_value (good.resolve_left loop) (s (place ns r.1.1)) (s (place ns r.1.2))
    cases left : s (place ns r.1.1) <;> cases right : s (place ns r.1.2) <;>
      simp [arcsFor,offset,loop,paidArcs,paidArc,on,off,left,right] <;>
      simpa [left,right,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using balance

theorem arcs_value (ns : List Nat) (rows : List Term) (s : Assignment)
    (on : s 0 = true) (off : s 1 = false)
    (good : ∀ r ∈ rows, r.1.1 = r.1.2 ∨ Submodular r.2) :
    paidArcs s (arcs ns rows) = 2*score rows (fun v => s (place ns v))+cutOffset rows := by
  induction rows with
  | nil => rfl
  | cons r tail ih =>
    have a := arcs_for_value ns r s on off (good r (by simp))
    have b := ih (fun r hr => good r (List.mem_cons_of_mem _ hr))
    change ((arcsFor ns r++arcs ns tail).map (paidArc s)).sum =
      2*(atMask r.2 (s (place ns r.1.1)) (s (place ns r.1.2))+score tail (fun v => s (place ns v)))+
        (offset r+cutOffset tail)
    simp only [List.map_append,List.sum_append]
    change paidArcs s (arcsFor ns r)+paidArcs s (arcs ns tail) = _
    omega

def capacity (as : List Arc) (u v : Nat) : Nat :=
  ((as.filter fun a => a.1 == (u,v)).map Prod.snd).sum

private theorem capacity_cons (a : Arc) (rest : List Arc) (u v : Nat) :
    capacity (a::rest) u v = (if a.1 = (u,v) then a.2 else 0)+capacity rest u v := by
  by_cases eq : a.1 = (u,v) <;> simp [capacity,eq]

def cutSide (n : Nat) (s : Finset (Fin n)) (v : Nat) : Bool :=
  if h : v < n then decide ((⟨v,h⟩ : Fin n) ∈ s) else false

theorem cut_side_at_fin {n : Nat} (s : Finset (Fin n)) (x : Fin n) :
    cutSide n s x.val = decide (x ∈ s) := by
  simp [cutSide,x.isLt]

theorem capacity_is_sum {n : Nat} (as : List Arc) (s : Finset (Fin n))
    (bounded : ∀ a ∈ as, a.1.1 < n ∧ a.1.2 < n) :
    (∑ u ∈ s, ∑ v ∈ Finset.univ \ s, capacity as u.val v.val) =
      paidArcs (cutSide n s) as := by
  induction as with
  | nil => simp [capacity,paidArcs]
  | cons a rest ih =>
    obtain ⟨hu,hv⟩ := bounded a (by simp)
    let x : Fin n := ⟨a.1.1,hu⟩
    let y : Fin n := ⟨a.1.2,hv⟩
    have eq (u v : Fin n) : a.1 = (u.val,v.val) ↔ u = x ∧ v = y := by
      rw [Prod.ext_iff]
      constructor
      · intro h
        exact ⟨Fin.ext h.1.symm,Fin.ext h.2.symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨rfl,rfl⟩
    have single (u : Fin n) :
        (∑ v ∈ Finset.univ \ s, if u = x ∧ v = y then a.2 else 0) =
          if u = x ∧ y ∉ s then a.2 else 0 := by
      by_cases same : u = x
      · simp [same,Finset.sum_ite_eq',Finset.mem_sdiff]
      · simp [same]
    have total : (∑ u ∈ s, if u = x ∧ y ∉ s then a.2 else 0) = paidArc (cutSide n s) a := by
      have xBit : cutSide n s a.1.1 = decide (x ∈ s) := cut_side_at_fin s x
      have yBit : cutSide n s a.1.2 = decide (y ∈ s) := cut_side_at_fin s y
      by_cases member : y ∈ s <;>
        simp [paidArc,xBit,yBit,member,Finset.sum_ite_eq']
    simp only [capacity_cons,eq,Finset.sum_add_distrib,single,total,paidArcs,List.map_cons,List.sum_cons]
    rw [ih (fun a ha => bounded a (List.mem_cons_of_mem _ ha))]
    rfl

private theorem term_nodes (rows : List Term) (r : Term) (hr : r ∈ rows) :
    r.1.1 ∈ names rows ∧ r.1.2 ∈ names rows :=
  ⟨vertices_iff.mpr ⟨r.1,List.mem_map_of_mem hr,.inl rfl⟩,
    vertices_iff.mpr ⟨r.1,List.mem_map_of_mem hr,.inr rfl⟩⟩

theorem arcs_bounded (rows : List Term) (a : Arc) (seen : a ∈ arcs (names rows) rows) :
    a.1.1 < (names rows).length+2 ∧ a.1.2 < (names rows).length+2 := by
  obtain ⟨r,hr,use⟩ := List.mem_flatMap.mp seen
  have live := term_nodes rows r hr
  have x := List.idxOf_lt_length_iff.mpr live.1
  have y := List.idxOf_lt_length_iff.mpr live.2
  unfold arcsFor at use
  dsimp only at use
  split at use <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at use
  · rcases use with rfl | rfl <;> unfold place <;> dsimp only <;> omega
  · rcases use with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold place <;> dsimp only <;> omega

def network (rows : List Term) : Network (Fin ((names rows).length+2)) where
  cap u v := capacity (arcs (names rows) rows) u.val v.val
  s := ⟨0,by omega⟩
  t := ⟨1,by omega⟩

theorem terminals_different (rows : List Term) : (network rows).s ≠ (network rows).t := by
  intro same
  have impossible := congrArg Fin.val same
  change (0 : Nat) = 1 at impossible
  omega

def cutAssignment (rows : List Term) (s : Finset (Fin ((names rows).length+2))) : Assignment :=
  fun v => cutSide _ s (place (names rows) v)

theorem network_cut_value (rows : List Term) (s : Finset (Fin ((names rows).length+2)))
    (sides : (network rows).IsCut s)
    (good : ∀ r ∈ rows, r.1.1 = r.1.2 ∨ Submodular r.2) :
    (network rows).cutCapacity s = 2*score rows (cutAssignment rows s)+cutOffset rows := by
  have source : cutSide ((names rows).length+2) s 0 = true := by
    change cutSide ((names rows).length+2) s (network rows).s.val = true
    rw [cut_side_at_fin,decide_eq_true_eq]
    exact sides.1
  have sink : cutSide ((names rows).length+2) s 1 = false := by
    change cutSide ((names rows).length+2) s (network rows).t.val = false
    rw [cut_side_at_fin,decide_eq_false_iff_not]
    exact sides.2
  unfold Network.cutCapacity network
  rw [capacity_is_sum _ _ (arcs_bounded rows)]
  exact arcs_value (names rows) rows _ source sink good

def packBits (ns : List Nat) (a : Assignment) (x : Nat) : Bool :=
  if x < 2 then x == 0 else a (ns.getD (x-2) 0)

def cutFrom (rows : List Term) (a : Assignment) : Finset (Fin ((names rows).length+2)) :=
  Finset.univ.filter (fun x => packBits (names rows) a x.val)

theorem cut_from_valid (rows : List Term) (a : Assignment) :
    (network rows).IsCut (cutFrom rows a) := by
  change (⟨0,_⟩ : Fin _) ∈ cutFrom rows a ∧ (⟨1,_⟩ : Fin _) ∉ cutFrom rows a
  simp [cutFrom,packBits]

theorem cut_from_read {rows : List Term} {a : Assignment} {v : Nat} (live : v ∈ names rows) :
    cutAssignment rows (cutFrom rows a) v = a v := by
  let p : Fin ((names rows).length+2) := ⟨place (names rows) v,by
    have below := List.idxOf_lt_length_iff.mpr live
    unfold place
    omega⟩
  have paint := cut_side_at_fin (cutFrom rows a) p
  change cutSide _ (cutFrom rows a) p.val = a v
  rw [paint]
  have read := List.getElem?_idxOf live
  simp [cutFrom,packBits,p,place,List.getD_eq_getElem?_getD,read]

theorem cut_from_value (rows : List Term) (a : Assignment)
    (good : ∀ r ∈ rows, r.1.1 = r.1.2 ∨ Submodular r.2) :
    (network rows).cutCapacity (cutFrom rows a) = 2*score rows a+cutOffset rows := by
  rw [network_cut_value rows _ (cut_from_valid rows a) good]
  congr 2
  unfold score
  congr 1
  apply List.map_congr_left
  intro r hr
  have live := term_nodes rows r hr
  rw [cut_from_read live.1,cut_from_read live.2]

def minimumCutCost (rows : List Term) : Nat :=
  (network rows).cutCapacity (edmondsKarpDense (network rows)).cut

theorem minimum_cut_spec (rows : List Term) :
    (network rows).IsMinCut (edmondsKarpDense (network rows)).cut :=
  (edmondsKarpDense_correct (terminals_different rows)).2.1

theorem minimum_cut_threshold (rows : List Term) (k : Nat)
    (good : ∀ r ∈ rows, r.1.1 = r.1.2 ∨ Submodular r.2) :
    minimumCutCost rows ≤ 2*k+cutOffset rows ↔ within rows k := by
  obtain ⟨valid,low⟩ := minimum_cut_spec rows
  constructor
  · intro bound
    let s := (edmondsKarpDense (network rows)).cut
    refine ⟨cutAssignment rows s,?_⟩
    have eq := network_cut_value rows s valid good
    change (network rows).cutCapacity s ≤ _ at bound
    omega
  · rintro ⟨a,yes⟩
    have le := low _ (cut_from_valid rows a)
    rw [cut_from_value rows a good] at le
    change (network rows).cutCapacity (edmondsKarpDense (network rows)).cut ≤ _
    omega

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction
