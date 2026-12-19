import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitPriceRead
import ResidualNAEQuadraticCliqueSymmetricPairMixedObstruction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

open ClassCounts
open DensePairs.SoftLock.PairBand (endpoints linkRows)

set_option maxHeartbeats 1900000

private def nearTerminal {ts : List UnitTerm} (i : Fin ts.length) : Nat :=
  address (port i false) 1

private theorem near_terminal_slot {ts : List UnitTerm} (i : Fin ts.length) :
    nearTerminal (ts := ts) i % width (2*ts.length) = 1 :=
  address_mod _ (by unfold width; omega)

private theorem near_terminal_index {ts : List UnitTerm} (i : Fin ts.length) :
    nearTerminal (ts := ts) i / width (2*ts.length) = (port i false).val :=
  address_div _ (by unfold width; omega)

private theorem near_not_terminal {ts : List UnitTerm} (i : Fin ts.length) (j : Fin (2*ts.length)) :
    nearTerminal (ts := ts) i ≠ terminal j := by
  intro same
  have home := congrArg (· / width (2*ts.length)) same
  have slot := congrArg (· % width (2*ts.length)) same
  rw [near_terminal_index,terminal_index] at home
  rw [near_terminal_slot,terminal_slot] at slot
  simp only [port,Bool.false_eq_true,ite_false,add_zero] at home
  omega

private theorem different_right_spine {ts : List UnitTerm} (i : Fin ts.length) :
    terminal (port i true)/width (2*ts.length) ≠ nearTerminal (ts := ts) i/width (2*ts.length) := by
  rw [terminal_index,near_terminal_index]
  simp [port]

private theorem near_not_touch_right {ts : List UnitTerm} (i : Fin ts.length) :
    ¬ Touch (unitModel ts).2 (terminal (port i true)) (nearTerminal i) := by
  let v := nearTerminal i
  let q := terminal (port i true)
  rintro ⟨b,hb,edges⟩
  have endpointOr : (b.1.1 = v ∧ b.1.2 = q) ∨ (b.1.1 = q ∧ b.1.2 = v) := by
    rcases edge_orientation edges with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inr ⟨a.symm,b.symm⟩
    · exact .inl ⟨b.symm,a.symm⟩
  rcases bonds_split_view hb with item | ⟨_,wire | link⟩
  · obtain ⟨j,_,_,_,_,rfl⟩ := item_bond_view item
    exact endpointOr.elim (fun h => near_not_terminal i (port j false) h.1.symm)
      (fun h => near_not_terminal i (port j true) h.2.symm)
  · have same := wire_index_same wire
    rcases endpointOr with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at same
    · exact different_right_spine i same.symm
    · exact different_right_spine i same
  · obtain ⟨lo,hi⟩ := contact_slots link
    rcases endpointOr with ⟨a,_⟩ | ⟨_,b⟩
    · rw [a,near_terminal_slot] at lo
      omega
    · rw [b,near_terminal_slot] at hi
      omega

private theorem minus_one_off_near {ts : List UnitTerm} (i : Fin ts.length) :
    2*nearTerminal (ts := ts) i ∉ endpoints (matching (spineRows ts) (-1)) := by
  intro hit
  obtain ⟨p,hp,ends⟩ := List.mem_flatMap.mp hit
  have seen := mem_matching.mp hp
  have cross := minus_one_cross seen
  have view := cross_price_view seen cross (show (-1 : Int) < 0 by decide)
  obtain ⟨b,hb,used⟩ : ∃ b ∈ itemBonds ts, (p,(-1 : Int)) ∈ bondRows b := by
    rcases view with impossible | good
    · omega
    · exact good.2
  obtain ⟨j,_,_,_,_,rfl⟩ := item_bond_view hb
  have own := link_owners used
  have onSide : 2*nearTerminal (ts := ts) i = p.1 ∨ 2*nearTerminal (ts := ts) i = p.2 := by
    simpa only [List.mem_cons,List.mem_nil_iff,or_false] using ends
  have left := near_not_terminal i (port j false)
  have right := near_not_terminal i (port j true)
  rcases edge_orientation own with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases onSide with eq | eq <;>
    have ownerEq := congrArg (· / 2) eq <;> dsimp [owners] at * <;> omega

private theorem product_pair_mismatch {ts : List UnitTerm} (i : Fin ts.length) (a b : Bool)
    (used : (2*terminal (port i false)+(if a then 1 else 0),2*terminal (port i true)+(if b then 1 else 0)) ∈
      matching (spineRows ts) (-1)) : hasMixedMismatch (spineRows ts) (matching (spineRows ts) (-1)) = true := by
  let j := port i false
  let v := nearTerminal i
  let left := 2*terminal j+(if a then 1 else 0)
  let right := 2*terminal (port i true)+(if b then 1 else 0)
  have start : terminal j = address j 0 := by simp [terminal,j,port]
  have goes := spine_wire_raw (i := j) (slot := 0) (by unfold width; omega) a false
  have read : (edge left (2*v),if a = false then (-4 : Int) else 4) ∈ spineRows ts := by
    have ordered : left < 2*v := by
      dsimp only [left,v,nearTerminal]
      rw [start]
      change 2*address j 0+(if a then 1 else 0) < 2*address j 1
      unfold address
      split <;> omega
    rw [show edge left (2*v) = (left,2*v) from ite_eq_left ordered.le]
    simpa only [Bool.false_eq_true,ite_false,add_zero,left,v,nearTerminal,start] using goes
  have nonzero : TwoClasses.lookupWeight (spineRows ts) left (2*v) ≠ 0 := by
    rw [spine_lookup_row read]
    split <;> decide
  have zero : TwoClasses.lookupWeight (spineRows ts) right (2*v) = 0 := by
    have apart : terminal (port i true) ≠ v :=
      fun h => different_right_spine i (congrArg (· / width (2*ts.length)) h)
    have noTouch := near_not_touch_right i
    simpa only [right,Nat.add_zero] using
      (spine_lookup_zero (ts := ts) (a := if b then 1 else 0) (b := 0) apart
        (by split <;> decide) (by decide) noTouch)
  exact (has_mixed_mismatch_iff _ _).mpr ⟨(left,right),used,2*v,minus_one_off_near i,by rwa [zero]⟩

theorem minus_one_price_mismatch {ts : List UnitTerm} {r : Coupling} (present : r ∈ spineRows ts)
    (price : r.2 = -1) : hasMixedMismatch (spineRows ts) (matching (spineRows ts) (-1)) = true := by
  have used : (r.1,(-1 : Int)) ∈ spineRows ts := price ▸ present
  have cross := minus_one_cross used
  have found := cross_price_view used cross (show (-1 : Int) < 0 by decide)
  have fromItem : ∃ b ∈ itemBonds ts, (r.1,(-1 : Int)) ∈ bondRows b := by
    rcases found with nope | product
    · omega
    · exact product.2
  obtain ⟨b,hb,source⟩ := fromItem
  have order := unit_interaction_sorted (ts := ts) (List.mem_append_left _ hb)
  obtain ⟨i,_,_,sign,_,rfl⟩ := item_bond_view hb
  have ordered (a b : Nat) (ha : a ≤ 1) (hb : b ≤ 1) :
      edge (2*terminal (port i false)+a) (2*terminal (port i true)+b) =
        (2*terminal (port i false)+a,2*terminal (port i true)+b) :=
    ite_eq_left (by dsimp only at order; omega)
  have matched := (mem_matching (es := spineRows ts) (w := -1)).mpr used
  simp only [bondRows,linkRows,List.mem_cons,List.mem_nil_iff,or_false,uniformRow,Prod.mk.injEq] at source
  have accept (a b : Bool) (h : r.1 =
      edge (2*terminal (port i false)+(if a then 1 else 0))
        (2*terminal (port i true)+(if b then 1 else 0))) :
      hasMixedMismatch (spineRows ts) (matching (spineRows ts) (-1)) = true := by
    apply product_pair_mismatch i a b
    rw [h,ordered _ _ (by split <;> decide) (by split <;> decide)] at matched
    exact matched
  rcases source with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩
  · exact accept false false (by simpa only [pairOf,Bool.false_eq_true,ite_false,add_zero] using h)
  · exact accept false true (by simpa only [pairOf,Bool.false_eq_true,ite_false,ite_true,add_zero] using h)
  · exact accept true false (by simpa only [pairOf,Bool.false_eq_true,ite_false,ite_true,add_zero] using h)
  · exact accept true true (by simpa only [pairOf,ite_true] using h)

#print axioms minus_one_price_mismatch

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
