import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitPriceRead

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

set_option maxHeartbeats 1900000

private theorem charge_at_cons (d : Nat × Int) (ds : Charges) (u : Nat) :
    chargeAt (d::ds) u = (if d.1 == u then d.2 else 0)+chargeAt ds u := by
  unfold chargeAt
  cases same : (d.1 == u) <;> simp [same]

theorem charge_at_append (ds es : Charges) (u : Nat) :
    chargeAt (ds++es) u = chargeAt ds u + chargeAt es u := by
  simp only [chargeAt,List.filter_append,List.map_append,List.sum_append]

private theorem charge_at_glue (ws : List Key) (u : Nat) :
    chargeAt (glueCharges 2 ws) u =
      2*((ws.filter fun p => endpoint false p == u).length :
        Int)+2*((ws.filter fun p => endpoint true p == u).length : Int) := by
  induction ws with
  | nil => rfl
  | cons p ws ih =>
    change chargeAt ((p.1,2)::(p.2,2)::glueCharges 2 ws) u = _
    rw [charge_at_cons,charge_at_cons,ih]
    simp only [endpoint,ite_true,Bool.false_eq_true,ite_false,List.filter_cons]
    cases (p.1 == u) <;> cases (p.2 == u) <;> simp <;> ring

theorem charged_vertex {ds : Charges} {u : Nat} (nonzero : chargeAt ds u ≠ 0) :
    ∃ d ∈ ds, d.1 = u := by
  by_contra absent
  have empty : (ds.filter fun d => d.1 == u) = [] :=
    List.filter_eq_nil_iff.mpr (fun d hd h => absent ⟨d,hd,beq_iff_eq.mp h⟩)
  exact nonzero (by simp [chargeAt,empty])

theorem last_spine_charge (ts : List UnitTerm) (i : Fin (2*ts.length)) :
    chargeAt (unitModel ts).1 (address i (width (2*ts.length)-1)) = 2 := by
  let n := 2*ts.length
  let last := width n-1
  let u := address i last
  let diag : Charges := (List.finRange ts.length).flatMap (terminalDiagonals ts)
  have wide : 2 ≤ last := by dsimp only [last,n]; unfold width; have hi := i.isLt; omega
  have lastRoom : last < width n := by dsimp only [last]; omega
  have uSlot : u%width n = last := address_mod i lastRoom
  have noDiag : chargeAt diag u = 0 := by
    by_contra nz
    obtain ⟨d,hd,read⟩ := charged_vertex nz
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hd
    cases h : ts[j.val] <;> simp [terminalDiagonals,h] at hj
    subst d
    have same := congrArg (· % width n) read
    change terminal (port j false)%width n = u%width n at same
    rw [terminal_slot,uSlot] at same
    omega
  have noLeft : (wireKeys n).filter (fun p => endpoint false p == u) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp eq
    obtain ⟨j,k,room,rfl⟩ := wire_key_view hp
    have same : address j k = u := beq_iff_eq.mp eq
    have mod := congrArg (· % width n) same
    rw [address_mod j (by omega : k < width n),uSlot] at mod
    dsimp only [last] at mod
    omega
  have rightOne : ((wireKeys n).filter fun p => endpoint true p == u).length = 1 := by
    have upper := wires_at_endpoint n true u
    have room : width n-2 < width n-1 := by dsimp only [last] at wide; omega
    have read : width n-2+1 = last := by dsimp only [last]; omega
    have wire : (address i (width n-2),u) ∈ wireKeys n := by
      apply List.mem_flatMap.mpr
      exact ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨_,List.mem_range.mpr room,by rw [read]⟩⟩
    have present : (address i (width n-2),u) ∈ (wireKeys n).filter (fun p => endpoint true p == u) :=
      List.mem_filter.mpr ⟨wire,beq_self_eq_true _⟩
    have positive := List.length_pos_of_mem present
    omega
  have noContact (side : Bool) : (contactKeys (termLabel ts)).filter (fun p => endpoint side p == u) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro p hp eq
    obtain ⟨j,k,before,rfl⟩ := contact_key_view hp
    have same := congrArg (· % width n) (beq_iff_eq.mp eq)
    have kt := k.isLt
    have jt : j.val < k.val := before
    cases side
    · change address j (2*k.val+2)%width n = u%width n at same
      rw [address_mod j (left_room k),uSlot] at same
      dsimp only [last] at same
      unfold width at same
      omega
    · change address k (2*j.val+3)%width n = u%width n at same
      rw [address_mod k (right_room before),uSlot] at same
      dsimp only [last] at same
      unfold width at same
      omega
  change chargeAt (diag ++ glueCharges 2 (syncKeys ts)) u = 2
  rw [charge_at_append,noDiag,charge_at_glue,sync_keys_append,List.filter_append,List.filter_append,
    List.length_append,List.length_append,noLeft,rightOne,noContact false,noContact true]
  norm_num

#print axioms charged_vertex
#print axioms last_spine_charge

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
