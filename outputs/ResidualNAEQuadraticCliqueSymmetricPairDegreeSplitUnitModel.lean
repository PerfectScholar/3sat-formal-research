import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitTerms

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

set_option maxHeartbeats 1700000

def terminalDiagonals (ts : List UnitTerm) (i : Fin ts.length) : Charges :=
  match ts[i.val] with
  | .square _ => [(terminal (port i false),1)]
  | .product .. => []

def terminalInteractions (ts : List UnitTerm) (i : Fin ts.length) : List Coupling :=
  match ts[i.val] with
  | .square _ => []
  | .product _ _ negative => [((terminal (port i false),terminal (port i true)),if negative then -1 else 1)]

def syncKeys (ts : List UnitTerm) : List Key := (events (termLabel ts)).map ends

def unitModel (ts : List UnitTerm) : Model :=
  (((List.finRange ts.length).flatMap (terminalDiagonals ts)) ++ glueCharges 2 (syncKeys ts),
    ((List.finRange ts.length).flatMap (terminalInteractions ts)) ++ glueBonds 2 (syncKeys ts))

private theorem unit_local_read (ts : List UnitTerm) (s : Nat → Int) :
    (List.map (unary s) ((List.finRange ts.length).flatMap (terminalDiagonals ts))).sum+
      (List.map (bond s) ((List.finRange ts.length).flatMap (terminalInteractions ts))).sum =
    unitScore ts (fun p => s (terminal p)) := by
  rw [Recover.Articulation.sum_flat,Recover.Articulation.sum_flat,← List.sum_map_add]
  unfold unitScore
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  cases h : ts[i.val] with
  | square v => simp [terminalDiagonals,terminalInteractions,UnitTerm.read,h,unary]
  | product u v negative => cases negative <;> simp [terminalDiagonals,terminalInteractions,UnitTerm.read,h,bond]

private theorem sync_energy (ws : List Key) (s : Nat → Int) :
    (List.map (unary s) (glueCharges 2 ws)).sum+(List.map (bond s) (glueBonds 2 ws)).sum =
      2*((ws.map fun w => (s w.1-s w.2)^2).sum) := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    simp only [glueCharges,glueBonds,List.flatMap_cons,List.map_append,List.map_cons,List.map_nil,List.sum_append,
      List.sum_cons,List.sum_nil,unary,bond,add_zero] at ih ⊢
    linarith only [ih,show 2*(s w.1)^2+2*(s w.2)^2+(-2*2)*s w.1*s w.2 = 2*(s w.1-s w.2)^2 by ring]

theorem unit_model_cost (ts : List UnitTerm) (s : Nat → Int) :
    energy (unitModel ts) s = unitScore ts (fun p => s (terminal p))+2*penalty (termLabel ts) s := by
  have a := unit_local_read ts s
  have b := sync_energy (syncKeys ts) s
  have same : (List.map (fun w : Key => (s w.1-s w.2)^2) (syncKeys ts)).sum = penalty (termLabel ts) s := by
    simp only [syncKeys,List.map_map,Function.comp_def,penalty]
  rw [same] at b
  simp only [energy,unitModel,List.map_append,List.sum_append]
  omega

def liftSpin {n : Nat} (label : Fin n → Nat) (z : Nat → Int) (u : Nat) : Int :=
  if h : u/width n < n then z (label ⟨u/width n,h⟩) else 0

private theorem lifted_spin_at {n : Nat} (label : Fin n → Nat) (z : Nat → Int) (i : Fin n) {j : Nat}
    (room : j < width n) : liftSpin label z (address i j) = z (label i) := by
  have decodes := address_div i room
  have slot : address i j/width n < n := by rw [decodes]; exact i.isLt
  have same : (⟨address i j/width n,slot⟩ : Fin n) = i := Fin.ext decodes
  simp only [liftSpin,dite_eq_left slot,same]

private theorem lift_spin_ternary {n : Nat} (label : Fin n → Nat) {z : Nat → Int} (hz : Ternary z) :
    Ternary (liftSpin label z) := by
  intro v
  unfold liftSpin
  split
  · exact hz _
  · exact .inr (.inl rfl)

private theorem lifted_penalty_zero {n : Nat} (label : Fin n → Nat) (z : Nat → Int) :
    penalty label (liftSpin label z) = 0 := by
  unfold penalty
  apply List.sum_eq_zero
  intro e he
  obtain ⟨tag,used,rfl⟩ := List.mem_map.mp he
  have good := event_valid used
  cases tag with
  | wire i j =>
    change j+1 < width n at good
    simp only [ends,lifted_spin_at label z i (by omega : j < width n),lifted_spin_at label z i good,sub_self]
    norm_num
  | contact i j =>
    obtain ⟨ordered,shared⟩ := good
    simp only [ends,lifted_spin_at label z i (left_room j),lifted_spin_at label z j (right_room ordered),shared,sub_self]
    norm_num

theorem unit_model_exact {m : Model} (positive : ∀ d ∈ m.1, 0 ≤ d.2) :
    (∃ s, Ternary s ∧ energy (unitModel (unitTerms m)) s < 0) ↔ ∃ z, Ternary z ∧ energy m z < 0 := by
  let ts := unitTerms m
  constructor
  · rintro ⟨s,ternary,negative⟩
    let z := rounded (termLabel ts) s
    refine ⟨z,rounded_ternary ternary,?_⟩
    have repair := unit_repair_bound ts ternary
    change unitScore (unitTerms m) (fun p => z (termLabel (unitTerms m) p)) ≤ _ at repair
    rw [unit_terms_energy positive] at repair
    exact lt_of_le_of_lt (repair.trans_eq (unit_model_cost ts s).symm) negative
  · rintro ⟨z,ternary,negative⟩
    let s := liftSpin (termLabel ts) z
    refine ⟨s,lift_spin_ternary _ ternary,?_⟩
    have terminalEq : (fun i => s (terminal i)) = fun i => z (termLabel ts i) := by
      funext i
      exact lifted_spin_at _ _ i (by unfold width; omega)
    change energy (unitModel ts) s < 0
    rw [unit_model_cost,terminalEq,lifted_penalty_zero,unit_terms_energy positive,mul_zero,add_zero]
    exact negative

#print axioms unit_model_cost
#print axioms unit_model_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
