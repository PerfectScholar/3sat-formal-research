import ResidualGuardTail

/-! Co-occurrence with both polarities at one endpoint is stable under every bit flip. -/
namespace CanonicalResidual.SignedIncidence

open Cslib.Logic.PL
open SignedPropagationSubstitution (signedValue)

def seen (f : CNF Nat) (v w : Nat) (b : Bool) : Bool :=
  f.any fun r => CommonPivot.hasSign v b r && CommonPivot.touches w r

def both (f : CNF Nat) (v w : Nat) : Bool := seen f v w false && seen f v w true

def edge (f : CNF Nat) (v w : Nat) : Bool := both f v w || both f w v

theorem seen_iff (f : CNF Nat) (v w : Nat) (b : Bool) :
    seen f v w b = true ↔ ∃ r ∈ f, (v,b) ∈ r ∧ ∃ l ∈ r, l.1 = w := by
  simp only [seen,List.any_eq_true,Bool.and_eq_true,CommonPivot.hasSign_iff,CommonPivot.touches_iff]

theorem edge_comm (f : CNF Nat) (v w : Nat) : edge f v w = edge f w v := by
  simp only [edge,Bool.or_comm]

theorem changed_lit (mask : Nat → Bool) (r : Clause Nat) (v : Nat) (b : Bool) :
    (v,b) ∈ PolarityChange.row mask r ↔ (v,signedValue b (mask v)) ∈ r := by
  constructor
  · intro used
    obtain ⟨⟨w,c⟩,hw,h⟩ := List.mem_map.mp used
    have eq : w = v := congrArg Prod.fst h
    subst w
    have bit : signedValue c (mask v) = b := congrArg Prod.snd h
    have same : c = signedValue b (mask v) := by
      cases h : mask v <;> simp [signedValue,h] at bit ⊢ <;> simp [← bit]
    exact same ▸ hw
  · intro old
    refine List.mem_map.mpr ⟨(v,signedValue b (mask v)),old,?_⟩
    cases h : mask v <;> simp [PolarityChange.lit,signedValue,h]

theorem seen_changed (f : CNF Nat) (mask : Nat → Bool) (v w : Nat) (b : Bool) :
    seen (PolarityChange.formula mask f) v w b = seen f v w (signedValue b (mask v)) := by
  apply Bool.eq_iff_iff.mpr
  rw [seen_iff,seen_iff]
  constructor
  · rintro ⟨r,hr,lit,touch⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,hl,rfl⟩ := touch
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hl
    exact ⟨q,hq,(changed_lit ..).mp lit,s,hs,rfl⟩
  · rintro ⟨r,hr,lit,⟨l,hl,rfl⟩⟩
    exact ⟨_,List.mem_map_of_mem hr,(changed_lit ..).mpr lit,PolarityChange.lit mask l,
      List.mem_map_of_mem hl,rfl⟩

theorem edge_changed (f : CNF Nat) (mask : Nat → Bool) (v w : Nat) :
    edge (PolarityChange.formula mask f) v w = edge f v w := by
  unfold edge both
  simp only [seen_changed]
  cases mask v <;> cases mask w <;> simp [signedValue,Bool.and_comm]

def expand (f : CNF Nat) (names : List Nat) : List Nat :=
  f.distinctVars.filter fun w => names.contains w || names.any (fun v => edge f v w)

/-- The earlier block family has diameter at most four in the signed-incidence graph. -/
def region (f : CNF Nat) (v : Nat) : List Nat := (expand f)^[4] [v]

theorem expand_iff (f : CNF Nat) (names : List Nat) (w : Nat) :
    w ∈ expand f names ↔ w ∈ f.distinctVars ∧ (w ∈ names ∨ ∃ v ∈ names, edge f v w = true) := by
  simp [expand,List.any_eq_true]

theorem region_changed (f : CNF Nat) (mask : Nat → Bool) (v : Nat) :
    region (PolarityChange.formula mask f) v = region f v := by
  have same : expand (PolarityChange.formula mask f) = expand f := by
    funext names
    have vars : (PolarityChange.formula mask f).distinctVars = f.distinctVars := by
      simp only [CNF.distinctVars,PolarityChange.vars_formula]
    simp only [expand,vars,edge_changed]
  simp only [region,same]

def crossing (f : CNF Nat) (r : Clause Nat) : Bool :=
  r.any fun l => !GuardDiscovery.inside (region f l.1) r

def crossRows (f : CNF Nat) : CNF Nat := f.filter (crossing f)

theorem crossing_changed (f : CNF Nat) (mask : Nat → Bool) (r : Clause Nat) :
    crossing (PolarityChange.formula mask f) (PolarityChange.row mask r) = crossing f r := by
  simp only [crossing,PolarityChange.row,List.any_map,Function.comp_def,PolarityChange.lit,region_changed,
    GuardDiscovery.inside,List.all_map]

theorem crossRows_changed (f : CNF Nat) (mask : Nat → Bool) :
    crossRows (PolarityChange.formula mask f) = PolarityChange.formula mask (crossRows f) := by
  unfold crossRows PolarityChange.formula
  rw [List.filter_map]
  apply congrArg (List.map (PolarityChange.row mask))
  apply List.filter_congr
  intro r _
  exact crossing_changed f mask r

end CanonicalResidual.SignedIncidence

#print axioms CanonicalResidual.SignedIncidence.edge_changed
#print axioms CanonicalResidual.SignedIncidence.crossRows_changed
