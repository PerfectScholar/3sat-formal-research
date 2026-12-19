import ResidualCyclicWindowScheduleAnchors
import ResidualTrailRestriction

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleAnchors

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open SchedulePadding (Contact single_phase_of_star removeTautologies)
open BalancedSplit (phase locate locate_spec children atPivot)

set_option maxHeartbeats 7500000

private theorem contact_name {f : Formula} {a b : Nat} (h : Contact f a b) : a ∈ f.vars := by
  obtain ⟨r,hr,s,_,hs,_⟩ := h
  exact CNF.mem_vars.mpr ⟨r,hr,s,hs⟩

private theorem contact_other {f : Formula} {a b : Nat} (h : Contact f a b) : b ∈ f.vars := by
  obtain ⟨r,hr,_,s,_,hs⟩ := h
  exact CNF.mem_vars.mpr ⟨r,hr,s,hs⟩

private theorem contact_relabel {f : Formula} {a b : Nat} (h : Contact f a b) (ρ : Nat → Nat) :
    Contact (f.relabel ρ) (ρ a) (ρ b) := by
  obtain ⟨r,hr,c,d,hc,hd⟩ := h
  exact ⟨r.relabel ρ,List.mem_map_of_mem hr,c,d,List.mem_map_of_mem (f := Prod.map ρ id) hc,
    List.mem_map_of_mem (f := Prod.map ρ id) hd⟩

private theorem relabel_star {f : Formula} {center : Nat} {ρ : Nat → Nat} (inj : Function.Injective ρ)
    (live : center ∈ f.vars) (star : ∀ z ∈ f.vars, z≠center → Contact f center z) (sat : f.Satisfiable) :
    phase (f.relabel ρ) = some [f.relabel ρ] := by
  apply single_phase_of_star (center := ρ center)
  · rw [CNF.vars_relabel]
    exact List.mem_map_of_mem live
  · intro u hu different
    rw [CNF.vars_relabel] at hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    exact contact_relabel (star z hz (fun eq => different (congrArg ρ eq))) ρ
  · exact (CNF.satisfiable_relabel inj _).mpr sat

private theorem numVars_relabel {f : Formula} {ρ : Nat → Nat} (inj : Function.Injective ρ) :
    (f.relabel ρ).numVars = f.numVars := by
  have image : (f.vars.map ρ).toFinset = f.vars.toFinset.image ρ := by
    ext v
    simp [List.mem_toFinset,List.mem_map]
  rw [CNF.numVars,CNF.numVars,CNF.vars_relabel,image,Finset.card_image_of_injective _ inj]

private theorem numVars_family {k : Nat} (positive : 0<k) : (family k).numVars = k+2 := by
  change (family k).vars.toFinset.card = k+2
  have range : (family k).vars.toFinset = Finset.range (k+2) := by
    ext z
    rw [List.mem_toFinset,family_vars positive,Finset.mem_range]
  rw [range,Finset.card_range]

private theorem root_contact {k z : Nat} (positive : 0<k) (inRange : z<k+2) (away : z≠0) :
    Contact (family k) 0 z := by
  let i := if z=1 then 0 else z-2
  have hi : i<k := by dsimp [i]; split <;> omega
  refine ⟨row false true (i+2),family_mem hi _ _,true,true,by simp [row],?_⟩
  by_cases one : z=1
  · simp [row,one]
  · have leaf : i+2=z := by simp [i,one]; omega
    simp [row,leaf]

theorem quotient_phase {k : Nat} (positive : 0<k) :
    phase (wireQuotient (input k)) = some [wireQuotient (input k)] := by
  rw [input,copy_quotient_relabel]
  apply relabel_star (copyLabel_injective _) (center := 0)
  · exact (family_vars positive 0).mpr (by omega)
  · exact fun z hz => root_contact positive ((family_vars positive z).mp hz)
  · exact ⟨assignment (k := k) (fun _ => false),model_family (assignment_anchors _) _⟩

private def pivotBit (p : Nat) : Bool := p == 1

private def center (p : Nat) : Nat := if p=0 then 1 else 0

private def cofactor (k p : Nat) : Formula := (family k).restrict p (pivotBit p)

private theorem cofactor_sat (k p : Nat) : (cofactor k p).Satisfiable := by
  let a := assignment (k := k) (fun _ => false)
  have value : a p = pivotBit p := by
    by_cases h : p=1 <;> simp [a,assignment,pivotBit,h]
  exact (CNF.satisfiable_restrict_iff ..).mpr ⟨a,value,model_family (assignment_anchors _) _⟩

private theorem cofactor_spoke {k p z : Nat} (enough : 2≤k)
    (within : z<k+2) (skip : z≠p) (notCenter : z≠center p) :
    Contact (cofactor k p) (center p) z := by
  let i := if z<2 then 0 else z-2
  have hi : i<k := by dsimp [i]; split <;> omega
  let s := !pivotBit p
  let c := row false s (i+2)
  let cut := c.filter (· ≠ (p,!pivotBit p))
  have avoid : (p,pivotBit p) ∉ c := by
    intro bad
    cases value : pivotBit p <;> simp [c,row,s,value] at bad
  have here : cut ∈ cofactor k p := CNF.mem_restrict.mpr ⟨c,family_mem hi _ _,avoid,rfl⟩
  have liveCenter : (center p,s) ∈ c := by by_cases h : p=0 <;> simp [c,row,center,h]
  have liveOther : (z,s) ∈ c := by
    by_cases h : z<2
    · have zz : z=0 ∨ z=1 := by omega
      rcases zz with rfl | rfl <;> simp [c,row]
    · have zz : i+2=z := by simp [i,h]; omega
      simp [c,row,zz]
  refine ⟨cut,here,s,s,List.mem_filter.mpr ⟨liveCenter,?_⟩,List.mem_filter.mpr ⟨liveOther,?_⟩⟩
  · apply decide_eq_true
    intro eq
    have same := congrArg Prod.fst eq
    change center p = p at same
    by_cases h : p=0
    · simp [center,h] at same
    · exact h (by simpa [center,h] using same.symm)
  · exact decide_eq_true (fun eq => skip (congrArg Prod.fst eq))

private theorem cofactor_center {k : Nat} (enough : 2≤k) (p : Nat) : center p ∈ (cofactor k p).vars := by
  let leaf := if p=2 then 3 else 2
  have h₁ : leaf < k+2 := by dsimp [leaf]; split <;> omega
  have h₂ : leaf ≠ p := by dsimp [leaf]; split <;> omega
  have h₃ : leaf ≠ center p := by dsimp [leaf,center]; split <;> split <;> omega
  exact contact_name (cofactor_spoke enough h₁ h₂ h₃)

private theorem cofactor_vars {k p : Nat} (enough : 2≤k) (z : Nat) :
    z ∈ (cofactor k p).vars ↔ z<k+2 ∧ z≠p := by
  constructor
  · intro h
    have subset := CNF.vars_restrict_subset (List.mem_toFinset.mpr h)
    obtain ⟨ne,inF⟩ := Finset.mem_erase.mp subset
    exact ⟨(family_vars (by omega) z).mp (List.mem_toFinset.mp inF),ne⟩
  · rintro ⟨range,away⟩
    by_cases eq : z = center p
    · exact eq.symm ▸ cofactor_center enough p
    · exact contact_other (cofactor_spoke enough range away eq)

private theorem cofactor_numVars {k p : Nat} (enough : 2≤k) (within : p<k+2) :
    (cofactor k p).numVars = k+1 := by
  change (cofactor k p).vars.toFinset.card = k+1
  have setEq : (cofactor k p).vars.toFinset = (Finset.range (k+2)).erase p := by
    ext z
    simp only [List.mem_toFinset,cofactor_vars enough,Finset.mem_erase,Finset.mem_range,and_comm]
  rw [setEq,Finset.card_erase_of_mem (Finset.mem_range.mpr within),Finset.card_range]
  omega

theorem quotient_has_no_pivot {k : Nat} (enough : 2≤k) : locate (wireQuotient (input k)) = none := by
  rw [input,copy_quotient_relabel]
  let f := family k
  let ρ := copyLabel f
  let g := f.relabel ρ
  have inj := copyLabel_injective f
  change locate g = none
  cases h : locate g with
  | none => rfl
  | some plan =>
    obtain ⟨⟨v,live,rfl⟩,small⟩ := locate_spec h
    have used := CNF.mem_distinctVars.mp live
    change v ∈ (f.relabel ρ).vars at used
    rw [CNF.vars_relabel] at used
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp used
    have within := (family_vars (by omega) p).mp hp
    have eq : g.restrict (ρ p) (pivotBit p) = (cofactor k p).relabel ρ :=
      CanonicalResidual.TrailRestriction.restrict_relabel inj _ _ _
    have single : phase ((cofactor k p).relabel ρ) = some [(cofactor k p).relabel ρ] := by
      apply relabel_star inj (cofactor_center enough p) _ (cofactor_sat ..)
      intro z hz ne
      obtain ⟨range,away⟩ := (cofactor_vars enough z).mp hz
      exact cofactor_spoke enough range away ne
    have child : (cofactor k p).relabel ρ ∈ children (atPivot g (ρ p)) := by
      have present : (cofactor k p).relabel ρ ∈ (phase (g.restrict (ρ p) (pivotBit p))).getD [] := by
        rw [eq,single]
        exact List.mem_cons_self
      cases b : pivotBit p
      · rw [b] at present
        exact List.mem_append_left _ present
      · rw [b] at present
        exact List.mem_append_right _ present
    have limited := small _ child
    change ((cofactor k p).relabel ρ).numVars ≤ (f.relabel ρ).numVars/2 at limited
    rw [numVars_relabel inj,numVars_relabel inj,cofactor_numVars enough within,numVars_family (by omega)] at limited
    omega

theorem quotient_clean (k : Nat) : removeTautologies (wireQuotient (input k)) = wireQuotient (input k) := by
  rw [input,copy_quotient_relabel]
  apply List.filter_eq_self.mpr
  intro c used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨i,hi,flip,b,rfl⟩ := family_row hr
  have inject := copyLabel_injective (family k)
  have a : copyLabel (family k) 0 ≠ copyLabel (family k) 1 := inject.ne (by decide)
  have x : copyLabel (family k) 0 ≠ copyLabel (family k) (i+2) := inject.ne (by omega)
  have y : copyLabel (family k) 1 ≠ copyLabel (family k) (i+2) := inject.ne (by omega)
  cases b <;> cases flip <;>
    simp [row,Clause.relabel,Prod.map,SignedPropagationSubstitution.tautology,PropagationRepair.opposite,a,x,y,
      Ne.symm a,Ne.symm x,Ne.symm y]

#print axioms quotient_phase
#print axioms quotient_has_no_pivot
#print axioms quotient_clean

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleAnchors
