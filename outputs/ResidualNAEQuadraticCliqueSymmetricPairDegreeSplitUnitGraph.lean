import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitModel

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

open ClassCounts
open Iteration (Feasible)
open DensePairs.SoftLock.PairBand (endpoints)

set_option maxHeartbeats 1900000

private theorem terminal_room {n : Nat} (i : Fin n) : i.val%2 < width n := by unfold width; omega

private theorem terminal_div {n : Nat} (i : Fin n) : terminal i/width n = i.val := address_div i (terminal_room i)

private theorem terminal_mod {n : Nat} (i : Fin n) : terminal i%width n = i.val%2 := address_mod i (terminal_room i)

private theorem term_inj {n : Nat} {i j : Fin n} {a b : Bool} (same : terminal (port i a) = terminal (port j b)) :
    i = j ∧ a = b := by
  have div := congrArg (· / width (2*n)) same
  rw [terminal_div,terminal_div] at div
  cases a <;> cases b <;> simp only [port,Bool.false_eq_true,ite_false,ite_true] at div <;>
    first | exact ⟨Fin.ext (by omega),rfl⟩ | omega

private theorem address_less {n : Nat} {i j : Fin n} {u v : Nat} (before : i < j) (room : u < width n) :
    address i u < address j v := by
  have next : i.val+1 ≤ j.val := Nat.succ_le_of_lt before
  have off := Nat.mul_le_mul_right (width n) next
  simp only [Nat.add_mul,one_mul] at off
  dsimp only [address]
  omega

private def termLink (ts : List UnitTerm) (u v : Nat) : Prop :=
  ∃ i : Fin ts.length, u = terminal (port i false) ∧ v = terminal (port i true)

private def spineLink (n u v : Nat) : Prop :=
  ∃ i j : Fin n, i < j ∧ u = address i (2*j.val+2) ∧ v = address j (2*i.val+3)

private def extra (ts : List UnitTerm) (u v : Nat) : Prop :=
  (termLink ts u v ∨ termLink ts v u) ∨ (spineLink (2*ts.length) u v ∨ spineLink (2*ts.length) v u)

private theorem term_link_view {ts : List UnitTerm} {u v : Nat} (h : termLink ts u v ∨ termLink ts v u) :
    ∃ (i : Fin ts.length) (side : Bool), u = terminal (port i side) ∧ v = terminal (port i (!side)) := by
  rcases h with ⟨i,h,k⟩ | ⟨i,k,h⟩
  · exact ⟨i,false,h,k⟩
  · exact ⟨i,true,h,k⟩

private theorem terminal_slot_small {ts : List UnitTerm} {u v : Nat} (h : termLink ts u v ∨ termLink ts v u) :
    u % width (2*ts.length) < 2 := by
  obtain ⟨i,b,rfl,_⟩ := term_link_view h
  rw [terminal_mod]
  omega

private theorem spine_slot_large {n u v : Nat} (h : spineLink n u v ∨ spineLink n v u) : 2 ≤ u % width n := by
  rcases h with ⟨i,j,_,rfl,_⟩ | ⟨i,j,before,_,rfl⟩
  · rw [address_mod i (left_room j)]
    omega
  · rw [address_mod j (right_room before)]
    omega

private theorem spine_sides_unique {n : Nat} {i j k l : Fin n} (a : i < j) (b : k < l)
    {u x y : Nat} (start : (u = address i (2*j.val+2) ∧ x = address j (2*i.val+3)) ∨
      (x = address i (2*j.val+2) ∧ u = address j (2*i.val+3)))
    (other : (u = address k (2*l.val+2) ∧ y = address l (2*k.val+3)) ∨
      (y = address k (2*l.val+2) ∧ u = address l (2*k.val+3))) : x = y := by
  rcases start with ⟨a₁,rfl⟩ | ⟨rfl,a₂⟩ <;> rcases other with ⟨b₁,rfl⟩ | ⟨rfl,b₂⟩
  · have eq := a₁.symm.trans b₁
    have home := congrArg (· / width n) eq
    have site := congrArg (· % width n) eq
    rw [address_div i (left_room j),address_div k (left_room l)] at home
    rw [address_mod i (left_room j),address_mod k (left_room l)] at site
    rw [show i = k from Fin.ext home,show j = l from Fin.ext (by omega)]
  · have eq := congrArg (· % 2) (a₁.symm.trans b₂)
    rw [address_parity,address_parity] at eq
    omega
  · have eq := congrArg (· % 2) (a₂.symm.trans b₁)
    rw [address_parity,address_parity] at eq
    omega
  · have eq := a₂.symm.trans b₂
    have home := congrArg (· / width n) eq
    have site := congrArg (· % width n) eq
    rw [address_div j (right_room a),address_div l (right_room b)] at home
    rw [address_mod j (right_room a),address_mod l (right_room b)] at site
    rw [show i = k from Fin.ext (by omega),show j = l from Fin.ext home]

private theorem extra_unique {ts : List UnitTerm} {u x y : Nat} (a : extra ts u x) (b : extra ts u y) : x = y := by
  rcases a with ta | sa <;> rcases b with tb | sb
  · obtain ⟨i,c,first,rfl⟩ := term_link_view ta
    obtain ⟨j,d,second,rfl⟩ := term_link_view tb
    obtain ⟨rfl,rfl⟩ := term_inj (first.symm.trans second)
    rfl
  · have lo := spine_slot_large sb
    have hi := terminal_slot_small ta
    omega
  · have lo := spine_slot_large sa
    have hi := terminal_slot_small tb
    omega
  · rcases sa with ⟨i,j,before,p,q⟩ | ⟨i,j,before,p,q⟩ <;>
      rcases sb with ⟨k,l,ordered,r,s⟩ | ⟨k,l,ordered,r,s⟩
    · exact spine_sides_unique before ordered (.inl ⟨p,q⟩) (.inl ⟨r,s⟩)
    · exact spine_sides_unique before ordered (.inl ⟨p,q⟩) (.inr ⟨r,s⟩)
    · exact spine_sides_unique before ordered (.inr ⟨p,q⟩) (.inl ⟨r,s⟩)
    · exact spine_sides_unique before ordered (.inr ⟨p,q⟩) (.inr ⟨r,s⟩)

private theorem unit_interaction_shape {ts : List UnitTerm} {r : Coupling} (used : r ∈ (unitModel ts).2) :
    termLink ts r.1.1 r.1.2 ∨ spineLink (2*ts.length) r.1.1 r.1.2 ∨ r.1.1+1 = r.1.2 := by
  rcases List.mem_append.mp used with terminals | glue
  · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp terminals
    cases value : ts[i.val] with
    | square v => simp [terminalInteractions,value] at h
    | product u v neg =>
      simp only [terminalInteractions,value,List.mem_cons,List.not_mem_nil,or_false] at h
      subst r
      exact .inl ⟨i,rfl,rfl⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp glue
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
    have good := event_valid he
    cases e with
    | wire i j =>
      right; right
      simp [ends,address,Nat.add_assoc]
    | contact i j => exact .inr (.inl ⟨i,j,good.1,rfl,rfl⟩)

theorem unit_interaction_sorted {ts : List UnitTerm} {r : Coupling} (used : r ∈ (unitModel ts).2) : r.1.1 < r.1.2 := by
  rcases unit_interaction_shape used with ⟨i,a,b⟩ | ⟨i,j,before,a,b⟩ | wire
  · rw [a,b]
    apply address_less _ (terminal_room _)
    change 2*i.val+0 < 2*i.val+1
    omega
  · rw [a,b]
    exact address_less before (left_room j)
  · omega

theorem unit_interaction_opposite_parity {ts : List UnitTerm} {r : Coupling} (used : r ∈ (unitModel ts).2) : r.1.1%2 ≠ r.1.2%2 := by
  rcases unit_interaction_shape used with ⟨i,a,b⟩ | ⟨i,j,before,a,b⟩ | wire
  · rw [a,b]
    simp only [terminal,address_parity,port,Bool.false_eq_true,ite_false,ite_true]
    omega
  · rw [a,b,address_parity,address_parity]
    omega
  · omega

theorem unit_contacts_three (ts : List UnitTerm) (u : Nat) : ∃ x, ∀ v,
    Touch (unitModel ts).2 u v → v ∈ [u-1,u+1,x] := by
  classical
  let chosen := if h : ∃ v, extra ts u v then Classical.choose h else u
  refine ⟨chosen,fun v ⟨r,hr,hk⟩ => ?_⟩
  have known := unit_interaction_shape hr
  have handled (seen : extra ts u v) : v ∈ [u-1,u+1,chosen] := by
    have existsExtra : ∃ v, extra ts u v := ⟨v,seen⟩
    have same := extra_unique seen (Classical.choose_spec existsExtra)
    rw [show chosen = Classical.choose existsExtra from dite_eq_left existsExtra,← same]
    simp
  rcases edge_orientation hk with ⟨a,b⟩ | ⟨a,b⟩
  · rcases known with term | link | wire
    · exact handled (.inl (.inl (by rwa [a,b])))
    · exact handled (.inr (.inl (by rwa [a,b])))
    · simp only [List.mem_cons,List.mem_nil_iff,or_false]
      omega
  · rcases known with term | link | wire
    · exact handled (.inl (.inr (by rwa [a,b])))
    · exact handled (.inr (.inr (by rwa [a,b])))
    · simp only [List.mem_cons,List.mem_nil_iff,or_false]
      omega

def unitFrame (m : Model) : Energy × List Key :=
  let split := unitModel (unitTerms m)
  ((constant split.1-1,compile split),(vertices split).map pairOf)

private theorem unit_roster_unique (ts : List UnitTerm) :
    (endpoints ((vertices (unitModel ts)).map pairOf)).Nodup := by
  simp only [endpoints,List.flatMap_map,pairOf]
  apply List.nodup_flatMap.mpr
  refine ⟨fun v _ => by simp,?_⟩
  apply (List.nodup_eraseDups _).imp
  intro u v h
  apply List.disjoint_left.mpr
  intro p hp hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hp hq
  rcases hp with x | x <;> rcases hq with y | y <;> omega

theorem unit_frame_sparse (m : Model) : SparseFrame (unitFrame m) := by
  let ts := unitTerms m
  let mm := unitModel ts
  let ps := (vertices mm).map pairOf
  have nd := roster_nodup (unit_roster_unique ts)
  refine ⟨⟨unit_roster_unique ts,mm.1,mm.2,rfl,?_,?_⟩,?_,?_⟩
  · intro d used
    refine ⟨List.mem_map_of_mem (node_of_unit used),?_⟩
    rcases List.mem_append.mp used with unit | glue
    · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp unit
      cases eq : ts[i.val] <;> simp [terminalDiagonals,eq] at h
      subst d
      norm_num [lockRow,uniformRow]
    · obtain ⟨r,_,h⟩ := List.mem_flatMap.mp glue
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> norm_num [lockRow,uniformRow]
  · intro r hr
    obtain ⟨first,second⟩ := nodes_of_bond hr
    exact ⟨List.mem_map_of_mem first,List.mem_map_of_mem second,unit_interaction_sorted hr⟩
  · intro p hp
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨x,allowed⟩ := unit_contacts_three ts u
    let candidates := [u-1,u+1,x].map pairOf
    apply ((nd.filter _).length_le_of_subset (l₂ := candidates) ?_).trans (by decide : 3 ≤ 3)
    intro q hq
    obtain ⟨inside,apart,diff⟩ := TwoSum.Sparse.neighbour_mem.mp hq
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp inside
    have distinct : u ≠ v := fun eq => apart (by rw [eq])
    have nonzero : bias (compile mm) (pairOf u) (pairOf v) ≠ 0 := diff
    exact List.mem_map_of_mem (allowed _ (bias_contact distinct nonzero))
  · intro p hp q hq apart nonzero
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hq
    have distinct : u ≠ v := fun eq => apart (by rw [eq])
    obtain ⟨r,hr,key⟩ := bias_contact distinct nonzero
    have parity := unit_interaction_opposite_parity (ts := ts) hr
    have off : u%2 ≠ v%2 := by
      rcases edge_orientation key with ⟨x,y⟩ | ⟨x,y⟩ <;> rw [x,y]
      · exact parity
      · exact parity.symm
    change (2*u)/2%2 ≠ (2*v)/2%2
    omega

theorem unit_frame_exact {m : Model} (positive : ∀ d ∈ m.1, 0 ≤ d.2) :
    Feasible (unitFrame m).1 ↔ ∃ s, Ternary s ∧ energy m s < 0 :=
  (negative_iff_feasible (unitModel (unitTerms m))).trans (unit_model_exact positive)

theorem unit_frame_row_weights (m : Model) : ∀ r ∈ (unitFrame m).1.2, r.2.natAbs ∈ ([1,2,4] : List Nat) := by
  intro r hr
  rcases List.mem_append.mp hr with lock | links
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp lock
    rcases List.mem_append.mp hd with unit | glue
    · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp unit
      cases eq : (unitTerms m)[i.val] <;> simp [terminalDiagonals,eq] at h
      subst d
      norm_num [lockRow,uniformRow]
    · obtain ⟨p,_,h⟩ := List.mem_flatMap.mp glue
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl <;> norm_num [lockRow,uniformRow]
  · obtain ⟨b,hb,linked⟩ := List.mem_flatMap.mp links
    have abs : b.2.natAbs = 1 ∨ b.2.natAbs = 4 := by
      rcases List.mem_append.mp hb with unit | glue
      · obtain ⟨i,_,h⟩ := List.mem_flatMap.mp unit
        cases eq : (unitTerms m)[i.val] with
        | square _ => simp [terminalInteractions,eq] at h
        | product _ _ neg =>
          cases neg <;> simp [terminalInteractions,eq] at h <;> subst b <;> norm_num
      · obtain ⟨p,_,rfl⟩ := List.mem_map.mp glue
        norm_num
    simp only [bondRows,DensePairs.SoftLock.PairBand.linkRows,List.mem_cons,List.mem_nil_iff,or_false] at linked
    rcases linked with rfl | rfl | rfl | rfl <;> simp only [uniformRow,Int.natAbs_neg,List.mem_cons,List.mem_nil_iff,or_false] <;>
      exact abs.elim Or.inl (fun four => Or.inr (Or.inr four))

#print axioms unit_contacts_three
#print axioms unit_frame_sparse
#print axioms unit_frame_exact
#print axioms unit_frame_row_weights

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
