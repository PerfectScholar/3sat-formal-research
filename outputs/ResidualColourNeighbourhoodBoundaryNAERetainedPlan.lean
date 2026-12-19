import ResidualColourNeighbourhoodBoundaryNAERetained

namespace CanonicalResidual.NAE.LowOccurrence.RetainedBoundary

open Cslib.Logic.PL

set_option maxRecDepth 16000
set_option maxHeartbeats 1700000

theorem fits_downward {f : Formula} {small large : List Nat} (sub : List.Subset small large)
    (fit : fits f large = true) : fits f small = true := by
  apply (fits_iff _ _).mpr
  intro r used
  have same : (interior large r).filter (fun l => small.contains l.1) = interior small r := by
    unfold interior
    rw [List.filter_filter]
    apply List.filter_congr
    intro l _
    by_cases used : l.1 ∈ small
    · have retained : l.1 ∈ large := sub used
      simp [used,retained]
    · simp [used]
  have filters : (interior small r).Sublist (interior large r) := same ▸ List.filter_sublist
  exact filters.length_le.trans ((fits_iff _ _).mp fit r used)

def consider (f : Formula) (h : List Nat) (v : Nat) : List Nat :=
  if fits f (h ++ [v]) then h ++ [v] else h

def scan (f : Formula) (h order : List Nat) : List Nat :=
  order.foldl (consider f) h

def plan (f : Formula) : List Nat := scan f [] f.distinctVars

def outsideNames (f : Formula) (h : List Nat) : List Nat :=
  f.distinctVars.filter (fun x => !h.contains x)

theorem scan_preserves_fits (f : Formula) (h order : List Nat) (safe : fits f h = true) :
    fits f (scan f h order) = true := by
  induction order generalizing h with
  | nil => exact safe
  | cons v rest ih =>
    apply ih
    unfold consider
    split
    · assumption
    · exact safe

theorem scan_extends (f : Formula) (h order : List Nat) : List.Subset h (scan f h order) := by
  induction order generalizing h with
  | nil => exact fun _ x => x
  | cons v rest ih =>
    intro x old
    apply ih (consider f h v)
    unfold consider
    split
    · exact List.mem_append_left _ old
    · exact old

theorem scan_sublist (f : Formula) (h order : List Nat) :
    ∃ chosen : List Nat, chosen.Sublist order ∧ scan f h order = h ++ chosen := by
  induction order generalizing h with
  | nil => exact ⟨[],List.Sublist.refl [],(List.append_nil _).symm⟩
  | cons v rest ih =>
    change ∃ chosen : List Nat, chosen.Sublist (v::rest) ∧ scan f (consider f h v) rest = h ++ chosen
    by_cases fit : fits f (h ++ [v]) = true
    · obtain ⟨take,subset,eq⟩ := ih (h ++ [v])
      exact ⟨v::take,subset.cons_cons v,by simp [consider,fit,eq,List.append_assoc]⟩
    · obtain ⟨take,subset,eq⟩ := ih h
      exact ⟨take,subset.cons v,by simp [consider,fit,eq]⟩

theorem plan_sublist (f : Formula) : (plan f).Sublist f.distinctVars := by
  obtain ⟨chosen,sub,eq⟩ := scan_sublist f [] f.distinctVars
  have identified : plan f = chosen := eq
  exact identified.symm ▸ sub

theorem plan_fits (f : Formula) : fits f (plan f) = true := by
  apply scan_preserves_fits
  exact (fits_iff _ _).mpr (fun r _ => by simp [interior])

private theorem scan_refuses_unselected (f : Formula) (h order : List Nat) {x : Nat}
    (listed : x ∈ order) (absent : x ∉ scan f h order) :
    fits f (scan f h order ++ [x]) ≠ true := by
  induction order generalizing h with
  | nil => contradiction
  | cons v rest ih =>
    rcases List.mem_cons.mp listed with rfl | later
    · intro hypothetical
      have contained : List.Subset (h ++ [x]) (scan f h (x::rest) ++ [x]) :=
        fun _ used => List.mem_append.mpr
          ((List.mem_append.mp used).imp (fun inH => scan_extends f h (x::rest) inH) id)
      have could := fits_downward contained hypothetical
      have inNext : x ∈ consider f h x := by simp [consider,could]
      exact absent (scan_extends f (consider f h x) rest inNext)
    · exact ih (consider f h v) later absent

theorem plan_maximal (f : Formula) {x : Nat} (visible : x ∈ outsideNames f (plan f)) :
    fits f (plan f ++ [x]) ≠ true := by
  obtain ⟨used,notHidden⟩ := List.mem_filter.mp visible
  have off : x ∉ plan f := by simpa using notHidden
  exact scan_refuses_unselected f [] f.distinctVars used off

theorem mem_outside_names {f : Formula} {h : List Nat} {x : Nat} :
    x ∈ outsideNames f h ↔ x ∈ f.vars ∧ x ∉ h := by
  simp [outsideNames,CNF.mem_distinctVars]

theorem exact_three_mask_iff_hit {f : Formula} (shape : f.IsExactThreeDistinct) (h : List Nat) :
    fits f h = true ↔ ∀ r ∈ f, ∃ l ∈ r, l.1 ∈ outsideNames f h := by
  rw [fits_iff]
  constructor
  · intro safe r used
    have short : (interior h r).length < r.length := by
      rw [(shape r used).1]
      exact Nat.lt_of_le_of_lt (safe r used) (by decide)
    obtain ⟨l,live,skipped⟩ := List.length_filter_lt_length_iff_exists.mp short
    have off : l.1 ∉ h := fun inH => skipped (List.contains_iff_mem.mpr inH)
    exact ⟨l,live,mem_outside_names.mpr ⟨CNF.mem_vars.mpr ⟨r,used,l.2,live⟩,off⟩⟩
  · intro hits r used
    obtain ⟨l,live,outside⟩ := hits r used
    have no : ¬ h.contains l.1 = true := fun yes => (mem_outside_names.mp outside).2
      (List.contains_iff_mem.mp yes)
    have short : (interior h r).length < r.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨l,live,no⟩
    rw [(shape r used).1] at short
    omega

theorem sat_via_queries {f : Formula} {h : List Nat} (fitsH : fits f h = true) :
    f.NAESatisfiable ↔ ∃ pins : List Nat,
      pins.Sublist (outsideNames f h) ∧ query f h pins = some true := by
  constructor
  · rintro ⟨a,model⟩
    let pins := (outsideNames f h).filter a
    have agree : ∀ x ∈ f.vars, merge h pins.contains a x = a x := by
      intro x hx
      by_cases inside : x ∈ h
      · simp [merge,inside]
      · have view : x ∈ outsideNames f h := mem_outside_names.mpr ⟨hx,inside⟩
        have lookup : pins.contains x = a x := by simp [pins,view]
        rw [merge,ite_eq_right (fun yes => inside (List.contains_iff_mem.mp yes))]
        exact lookup
    have onBoundary : Boundary f h pins.contains := by
      refine ⟨merge h pins.contains a, (CNF.evalNAE_congr agree).trans model,fun x off => ?_⟩
      simp [merge,off]
    obtain ⟨answer,reply⟩ := Option.isSome_iff_exists.mp (query_total fitsH pins)
    have yes := (query_exact reply).mpr onBoundary
    exact ⟨pins,List.filter_sublist,yes ▸ reply⟩
  · rintro ⟨pins,_,reply⟩
    obtain ⟨a,model,_⟩ := (query_exact reply).mp rfl
    exact ⟨a,model⟩

def setPin (pins : List Nat) (x : Nat) (b : Bool) : List Nat :=
  if b then x :: pins else pins.filter (· != x)

private theorem set_pin_lookup (pins : List Nat) (x : Nat) (b : Bool) :
    (setPin pins x b).contains = assignAt pins.contains x b := by
  funext y
  cases b <;> by_cases atX : y = x
  · subst y
    simp [setPin,assignAt]
  · simp [setPin,assignAt,atX]
  · subst y
    simp [setPin,assignAt]
  · simp [setPin,assignAt,atX]

theorem accepted_query_iff {f : Formula} {h : List Nat} (safe : fits f h = true)
    (pins : List Nat) : query f h pins = some true ↔ Boundary f h pins.contains := by
  constructor
  · intro reply
    exact (query_exact reply).mp rfl
  · intro boundary
    obtain ⟨b,reply⟩ := Option.isSome_iff_exists.mp (query_total safe pins)
    have yes := (query_exact reply).mpr boundary
    exact yes ▸ reply

theorem query_after_absorption {f : Formula} {h : List Nat} {x : Nat}
    (safe : fits f (h ++ [x]) = true) (pins : List Nat) :
    query f (h ++ [x]) pins = some true ↔
      query f h (setPin pins x false) = some true ∨ query f h (setPin pins x true) = some true := by
  have prior : fits f h = true :=
    fits_downward (fun _ used => List.mem_append_left _ used) safe
  rw [accepted_query_iff safe,accepted_query_iff prior,accepted_query_iff prior,absorb_exact]
  simp only [set_pin_lookup]
  constructor
  · rintro ⟨b,one⟩
    cases b
    · exact Or.inl one
    · exact Or.inr one
  · intro result
    exact result.elim (fun left => ⟨false,left⟩) (fun right => ⟨true,right⟩)

#print axioms fits_downward
#print axioms plan_sublist
#print axioms plan_fits
#print axioms plan_maximal
#print axioms exact_three_mask_iff_hit
#print axioms sat_via_queries
#print axioms query_after_absorption

end CanonicalResidual.NAE.LowOccurrence.RetainedBoundary

