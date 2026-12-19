import ResidualColourNeighbourhoodBoundaryNAEAffineGuideScope

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide

open Cslib.Logic.PL Cslib.Complexity
open PrefixAutarky.PairChoices (template)

set_option maxRecDepth 23200
set_option maxHeartbeats 15000000

private theorem row_zero {f : Formula} (positive : OneSAT.positiveCheck f = true)
    (ternary : ∀ r ∈ f, r.length = 3) {r : Row} (used : r ∈ f) :
    (rowEquation r).Holds (fun _ => false) := by
  have signs := (OneSAT.positiveCheck_iff f).mp positive r used
  have names (l : Lit) (hl : l ∈ r) : Bool.not l.2 = false := by simp [signs l hl]
  have sum_of_false (xs : List Bool) (all : ∀ b ∈ xs,b = false) : xs.sum = false := by
    induction xs with
    | nil => rfl
    | cons v vs ih =>
      have first := all v List.mem_cons_self
      have rest := ih (fun b hb => all b (List.mem_cons_of_mem _ hb))
      rw [List.sum_cons,first,rest]
      rfl
  have left : ((r.map Prod.fst).map (fun _ => false)).sum = false :=
    sum_of_false _ (by simp)
  have right : (r.map (fun l => !l.2)).sum = false :=
    sum_of_false _ (fun _ hb => by obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hb; exact names l hl)
  change ((r.map Prod.fst).map (fun _ => false)).sum = (r.map (fun l => !l.2)).sum + decide (r.length = 2)
  rw [left,right,ternary r used]
  rfl

private theorem chart_congr_row {r : Row} {a b : Nat → Bool}
    (same : ∀ l ∈ r, a l.1 = b l.1) :
    (rowEquation r).Holds a ↔ (rowEquation r).Holds b := by
  have mapEq : (r.map Prod.fst).map a = (r.map Prod.fst).map b := by
    apply List.map_congr_left
    intro x seen
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp seen
    exact same l hl
  change ((r.map Prod.fst).map a).sum = _ ↔ ((r.map Prod.fst).map b).sum = _
  rw [mapEq]

theorem independent_single_gate_impossible {f g : Formula}
    (positiveF : OneSAT.positiveCheck f = true) (positiveG : OneSAT.positiveCheck g = true)
    (ternaryF : ∀ r ∈ f, r.length = 3) (ternaryG : ∀ r ∈ g, r.length = 3)
    (nonemptyF : f ≠ []) (nonemptyG : g ≠ [])
    (disjoint : ∀ x ∈ f.vars, x ∉ g.vars) :
    ¬ HasAffineGuide (f ++ g) := by
  rintro ⟨e,⟨a,good⟩,all⟩
  let left (x : Nat) := if f.vars.contains x then a x else false
  let right (x : Nat) := if f.vars.contains x then false else a x
  have fLive {r : Row} (row : r ∈ f) (l : Lit) (atRow : l ∈ r) : l.1 ∈ f.vars :=
    CNF.mem_vars.mpr ⟨r,row,l.2,l.eta ▸ atRow⟩
  have gOff {r : Row} (row : r ∈ g) (l : Lit) (atRow : l ∈ r) : l.1 ∉ f.vars :=
    fun inside => disjoint _ inside (CNF.mem_vars.mpr ⟨r,row,l.2,l.eta ▸ atRow⟩)
  have fromOriginal {r : Row} (row : r ∈ f ++ g) : (rowEquation r).Holds a :=
    good _ (List.mem_cons_of_mem _ (List.mem_map_of_mem row))
  have leftBase : (chart (f ++ g)).Holds left := by
    intro eq used
    obtain ⟨r,row,rfl⟩ := List.mem_map.mp used
    rcases List.mem_append.mp row with inF | inG
    · exact (chart_congr_row (fun l hl => by simp [left,fLive inF l hl])).mpr (fromOriginal row)
    · exact (chart_congr_row (fun l hl => by simp [left,gOff inG l hl])).mpr (row_zero positiveG ternaryG inG)
  have rightBase : (chart (f ++ g)).Holds right := by
    intro eq used
    obtain ⟨r,row,rfl⟩ := List.mem_map.mp used
    rcases List.mem_append.mp row with inF | inG
    · exact (chart_congr_row (fun l hl => by simp [right,fLive inF l hl])).mpr (row_zero positiveF ternaryF inF)
    · exact (chart_congr_row (fun l hl => by simp [right,gOff inG l hl])).mpr (fromOriginal row)
  have makeHolds (b : Nat → Bool) (base : (chart (f ++ g)).Holds b) (pinB : e.Holds b) :
      AffineSystem.Holds (e :: chart (f ++ g)) b := by
    intro eq used
    rcases List.mem_cons.mp used with rfl | row
    · exact pinB
    · exact base _ row
  have noRow (b : Nat → Bool) {r : Row} (used : r ∈ f ++ g) (off : ∀ l ∈ r,l.eval b = false) :
      ¬ (f ++ g : Formula).evalNAE b = true := by
    intro yes
    obtain ⟨⟨l,atRow,on⟩,_⟩ := (AffineSubsumption.mix_literals ..).mp ((models_iff ..).mp yes r used)
    rw [off l atRow] at on
    contradiction
  obtain ⟨r,inF⟩ := List.exists_mem_of_ne_nil f nonemptyF
  obtain ⟨s,inG⟩ := List.exists_mem_of_ne_nil g nonemptyG
  have offLeft : ¬ e.Holds left := by
    intro pinL
    apply noRow left (List.mem_append_right _ inG) _ (all _ (makeHolds _ leftBase pinL))
    intro l hl
    simp [Literal.eval,left,gOff inG l hl,(OneSAT.positiveCheck_iff g).mp positiveG s inG l hl]
  have offRight : ¬ e.Holds right := by
    intro pinR
    apply noRow right (List.mem_append_left _ inF) _ (all _ (makeHolds _ rightBase pinR))
    intro l hl
    simp [Literal.eval,right,fLive inF l hl,(OneSAT.positiveCheck_iff f).mp positiveF r inF l hl]
  have zeroGate := gate_swap (good e List.mem_cons_self) offLeft offRight
  have sum : a+left+right = (fun _ => false) := by
    funext x
    cases f.vars.contains x <;> cases b : a x <;>
      simp [Pi.add_apply,left,right,b,Bool.add_eq_xor]
  have baseA : (chart (f ++ g)).Holds a := fun eq used => good eq (List.mem_cons_of_mem _ used)
  have baseZero : (chart (f ++ g)).Holds (a+left+right) :=
    (isPolymorphism_parity_iff.mp (chart (f ++ g)).isPolymorphism_parity) _ baseA _ leftBase _ rightBase
  rw [sum] at zeroGate baseZero
  apply noRow (fun _ => false) (List.mem_append_left _ inF) _ (all _ (makeHolds _ baseZero zeroGate))
  intro l hl
  simp [Literal.eval,(OneSAT.positiveCheck_iff f).mp positiveF r inF l hl]

#print axioms independent_single_gate_impossible

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide
