import ResidualInterfaceUnitSide

/-! Try one changed hypothesis suggested by the first uncovered crossing. -/
namespace CanonicalResidual.InterfaceRepairs

open Finset Cslib.Logic.PL InterfaceSplit

def crossingRows (f : Key) (L : Finset Nat) : Key :=
  f \ (localKey f L ∪ localKey f (vars f \ L))

def missed (f : Key) (L : Finset Nat) (p q : Row) : Key :=
  (crossingRows f L).filter fun row => Disjoint row (p ∪ q)

def firstMiss (f : Key) (L : Finset Nat) (p q : Row) : Option (Clause Nat) :=
  (InterfaceUnits.rows (missed f L p q)).head?

theorem firstMiss_witness {f : Key} {L : Finset Nat} {p q : Row} {c : Clause Nat}
    (found : firstMiss f L p q = some c) :
    ∃ r ∈ crossingRows f L, Disjoint r (p ∪ q) ∧ InterfaceUnits.ordered r = c := by
  obtain ⟨r,hr,h⟩ := InterfaceUnits.rows_member (List.mem_of_head? found)
  exact ⟨r,(Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2,h⟩

def pin (p : Row) (l : Literal Nat) : Row := insert l (p.filter fun k => k.1 ≠ l.1)

theorem pinned_names {p : Row} {l : Literal Nat} {S : Finset Nat}
    (old : Obligation.names p ⊆ S) (live : l.1 ∈ S) : Obligation.names (pin p l) ⊆ S := by
  intro v used
  obtain ⟨s,hs⟩ := Obligation.mem_names.mp used
  rcases Finset.mem_insert.mp hs with eq | found
  · exact (show v = l.1 from congrArg Prod.fst eq).symm ▸ live
  · exact old (Obligation.mem_names.mpr ⟨s,(Finset.mem_filter.mp found).1⟩)

def proposal (g h : Key) (L : Finset Nat) (p q : Row) (l : Literal Nat) : Option (Row × Row) :=
  if l.1 ∈ L then
    if l.1 ∈ vars g then some (InterfaceUnits.extend g (pin (SignedPlan.plan g) l),q) else none
  else
    if l.1 ∈ vars h then some (p,InterfaceUnits.extend h (pin (SignedPlan.plan h) l)) else none

private theorem proposal_names {g h : Key} {L : Finset Nat} {p q u v : Row} {l : Literal Nat}
    (pLive : Obligation.names p ⊆ vars g) (qLive : Obligation.names q ⊆ vars h)
    (chosen : proposal g h L p q l = some (u,v)) : Obligation.names u ⊆ vars g ∧ Obligation.names v ⊆ vars h := by
  unfold proposal at chosen
  split at chosen
  · split at chosen
    · rename_i _ active
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj chosen)
      exact ⟨InterfaceUnits.extend_vars (pinned_names (plan_vars _) active),qLive⟩
    · contradiction
  · split at chosen
    · rename_i _ active
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj chosen)
      exact ⟨pLive,InterfaceUnits.extend_vars (pinned_names (plan_vars _) active)⟩
    · contradiction

def offers (f : Key) (L : Finset Nat) : List (Row × Row) :=
  let g := localKey f L
  let h := localKey f (vars f \ L)
  let p := InterfaceUnits.marks g
  let q := InterfaceUnits.marks h
  match firstMiss f L p q with
  | none => [(p,q)]
  | some c => c.filterMap (proposal g h L p q)

theorem offers_budget (f : Key) (L : Finset Nat) (w : Nat) (width : ∀ r ∈ f, r.card ≤ w) :
    (offers f L).length ≤ max 1 w := by
  unfold offers
  dsimp only
  split
  · exact le_max_left _ _
  · rename_i c found
    obtain ⟨r,hr,_,rfl⟩ := firstMiss_witness found
    exact (List.length_filterMap_le _ _).trans (InterfaceUnits.ordered_length r ▸
      (width r (Finset.mem_sdiff.mp hr).1).trans (le_max_right _ _))

theorem offered_names {f : Key} {L : Finset Nat} {p q : Row} (listed : (p,q) ∈ offers f L) :
    Obligation.names p ⊆ L ∧ Obligation.names q ⊆ vars f \ L := by
  have both : Obligation.names p ⊆ vars (localKey f L) ∧
      Obligation.names q ⊆ vars (localKey f (vars f \ L)) := by
    unfold offers at listed
    dsimp only at listed
    split at listed
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp listed)
      exact ⟨InterfaceUnits.marks_vars _,InterfaceUnits.marks_vars _⟩
    · obtain ⟨l,_,chosen⟩ := List.mem_filterMap.mp listed
      exact proposal_names (InterfaceUnits.marks_vars _) (InterfaceUnits.marks_vars _) chosen
  exact ⟨both.1.trans (local_vars _ _),both.2.trans (local_vars _ _)⟩

def checkPair (cap : Nat) (f : Key) (L : Finset Nat) (p q : Row) : Option (Key × Key) :=
  if CrossCovered f L p q then
    (Phase.check cap (localKey f L) p).bind fun g =>
      (Phase.check cap (localKey f (vars f \ L)) q).map fun h => (g,h)
  else none

theorem checkPair_found {cap : Nat} {f g h : Key} {L : Finset Nat} {p q : Row}
    (valid : checkPair cap f L p q = some (g,h)) : CrossCovered f L p q ∧
      Phase.check cap (localKey f L) p = some g ∧ Phase.check cap (localKey f (vars f \ L)) q = some h := by
  unfold checkPair at valid
  split at valid
  · rename_i cover
    cases x : Phase.check cap (localKey f L) p with
    | none => simp [x] at valid
    | some g' =>
      cases y : Phase.check cap (localKey f (vars f \ L)) q with
      | none => simp [x,y] at valid
      | some h' =>
        simp only [x,y,Option.bind_some,Option.map_some,Option.some.injEq,Prod.mk.injEq] at valid
        obtain ⟨rfl,rfl⟩ := valid
        exact ⟨cover,rfl,rfl⟩
  · contradiction

def trySplit (cap : Nat) (f : Key) (L : Finset Nat) : Option (Key × Key) :=
  (offers f L).findSome? fun (p,q) => checkPair cap f L p q

theorem trySplit_sound {cap : Nat} {f g h : Key} {L : Finset Nat} (found : trySplit cap f L = some (g,h)) :
    (Sat f ↔ Sat g ∧ Sat h) ∧ (vars g).card + (vars h).card + 2 ≤ (vars f).card := by
  obtain ⟨⟨p,q⟩,listed,valid⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨l,r⟩ := offered_names listed
  obtain ⟨covered,first,last⟩ := checkPair_found valid
  exact ⟨split_witness first last l r covered,split_decreases first last⟩

def choose (cap : Nat) (f : Key) : Option (Key × Key) :=
  (seeds f).findSome? fun (s,a,b) => trySplit cap f (cone f a b s)

theorem choose_sound {cap : Nat} {f g h : Key} (found : choose cap f = some (g,h)) :
    (Sat f ↔ Sat g ∧ Sat h) ∧ (vars g).card + (vars h).card + 2 ≤ (vars f).card := by
  obtain ⟨⟨s,a,b⟩,_,valid⟩ := List.exists_of_findSome?_eq_some found
  exact trySplit_sound valid

end CanonicalResidual.InterfaceRepairs

#print axioms CanonicalResidual.InterfaceRepairs.firstMiss_witness
#print axioms CanonicalResidual.InterfaceRepairs.offers_budget
#print axioms CanonicalResidual.InterfaceRepairs.choose_sound
