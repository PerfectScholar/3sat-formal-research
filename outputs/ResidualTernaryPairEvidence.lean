import ResidualParityDiscovery

/-! Distinct third coordinates corroborate a relative sign on a shared pair. -/
namespace CanonicalResidual.TernaryPairEvidence

open Cslib.Logic.PL
open ParityReach (Edge Mark)

abbrev Witness := Edge × Nat

def observation (a b c : Mark) : List Witness :=
  if (a.1 != b.1) && (a.1 != c.1) && (b.1 != c.1) then
    [((a.1,b.1,a.2 ^^ b.2),c.1)]
  else []

def rowWitnesses (r : Clause Nat) : List Witness :=
  if r.length == 3 then r.flatMap (fun a => r.flatMap (fun b => r.flatMap (observation a b))) else []

def witnesses (f : CNF Nat) : List Witness := f.flatMap rowWitnesses

def otherTail (w t : Witness) : Bool := (t.1 == w.1) && (t.2 != w.2)

def opposite (w t : Witness) : Bool :=
  (t.1.1 == w.1.1) && (t.1.2.1 == w.1.2.1) && (t.1.2.2 != w.1.2.2)

def agrees (ws : List Witness) (w : Witness) : Bool :=
  ws.any (otherTail w) && !(ws.any (opposite w))

def evidence (f : CNF Nat) : List Edge :=
  let ws := witnesses f
  (ws.filter (agrees ws)).map Prod.fst

theorem mem_observation (w : Witness) (a b c : Mark) : w ∈ observation a b c ↔
    a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧ w = ((a.1,b.1,a.2 ^^ b.2),c.1) := by
  have test : ((a.1 != b.1) && (a.1 != c.1) && (b.1 != c.1)) = true ↔
      a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 := by
    simp [Bool.and_eq_true,and_assoc]
  unfold observation
  split
  · rename_i yes
    simp [(test.mp yes).1,(test.mp yes).2.1,(test.mp yes).2.2]
  · rename_i no
    exact ⟨fun impossible => (List.not_mem_nil impossible).elim,fun h => (no (test.mpr ⟨h.1,h.2.1,h.2.2.1⟩)).elim⟩

theorem rowWitness_iff (r : Clause Nat) (w : Witness) : w ∈ rowWitnesses r ↔
    r.length = 3 ∧ ∃ a ∈ r, ∃ b ∈ r, ∃ c ∈ r,
      a.1 ≠ b.1 ∧ a.1 ≠ c.1 ∧ b.1 ≠ c.1 ∧ w = ((a.1,b.1,a.2 ^^ b.2),c.1) := by
  by_cases len : r.length = 3 <;> simp [rowWitnesses,len,List.mem_flatMap,mem_observation]

theorem witnesses_iff (f : CNF Nat) (w : Witness) : w ∈ witnesses f ↔
    ∃ r ∈ f, w ∈ rowWitnesses r :=
  List.mem_flatMap

theorem witnesses_pair_symm {f : CNF Nat} {u v t : Nat} {b : Bool}
    (used : ((u,v,b),t) ∈ witnesses f) : ((v,u,b),t) ∈ witnesses f := by
  obtain ⟨r,hr,hit⟩ := (witnesses_iff ..).mp used
  obtain ⟨len,a,ha,c,hc,d,hd,ac,ad,cd,same⟩ := (rowWitness_iff ..).mp hit
  obtain ⟨rfl,rfl,rfl,rfl⟩ := (show u = a.1 ∧ v = c.1 ∧ b = (a.2 ^^ c.2) ∧ t = d.1 by
    simpa only [Prod.mk.injEq,and_assoc] using same)
  exact (witnesses_iff ..).mpr ⟨r,hr,(rowWitness_iff ..).mpr
    ⟨len,c,hc,a,ha,d,hd,Ne.symm ac,cd,ad,by rw [Bool.xor_comm a.2 c.2]⟩⟩

theorem agrees_iff (ws : List Witness) (w : Witness) : agrees ws w = true ↔
    (∃ t ∈ ws, t.1 = w.1 ∧ t.2 ≠ w.2) ∧
    (∀ t ∈ ws, t.1.1 = w.1.1 → t.1.2.1 = w.1.2.1 → t.1.2.2 = w.1.2.2) := by
  have opp : (!(ws.any (opposite w))) = true ↔
      ∀ t ∈ ws, t.1.1 = w.1.1 → t.1.2.1 = w.1.2.1 → t.1.2.2 = w.1.2.2 := by
    constructor
    · intro no t ht first second
      by_contra diff
      have yes : ws.any (opposite w) = true :=
        List.any_eq_true.mpr ⟨t,ht,by simp [opposite,first,second,diff]⟩
      rw [yes] at no
      contradiction
    · intro every
      cases hit : ws.any (opposite w) with
      | false => rfl
      | true =>
        obtain ⟨t,ht,test⟩ := List.any_eq_true.mp hit
        have spec : (t.1.1 = w.1.1 ∧ t.1.2.1 = w.1.2.1) ∧ t.1.2.2 ≠ w.1.2.2 := by
          simpa [opposite,Bool.and_eq_true] using test
        exact (spec.2 (every t ht spec.1.1 spec.1.2)).elim
  rw [agrees,Bool.and_eq_true,opp]
  simp [List.any_eq_true,otherTail,Bool.and_eq_true]

theorem edge_iff (f : CNF Nat) (u v : Nat) (b : Bool) : (u,v,b) ∈ evidence f ↔
    (∃ s t : Nat, s ≠ t ∧ ((u,v,b),s) ∈ witnesses f ∧ ((u,v,b),t) ∈ witnesses f) ∧
    (∀ t : Nat, ((u,v,!b),t) ∉ witnesses f) := by
  constructor
  · intro hit
    obtain ⟨⟨e,s⟩,yes,rfl⟩ := List.mem_map.mp hit
    obtain ⟨used,check⟩ := List.mem_filter.mp yes
    obtain ⟨⟨other,t⟩,live,same,apart⟩ := ((agrees_iff ..).mp check).1
    change other = (u,v,b) at same
    subst other
    refine ⟨⟨s,t,Ne.symm apart,used,live⟩,?_⟩
    intro t bad
    have sign := ((agrees_iff ..).mp check).2 ((u,v,!b),t) bad rfl rfl
    cases b <;> contradiction
  · rintro ⟨⟨s,t,diff,one,two⟩,no⟩
    apply List.mem_map.mpr
    refine ⟨((u,v,b),s),List.mem_filter.mpr ⟨one,?_⟩,rfl⟩
    apply (agrees_iff ..).mpr
    refine ⟨⟨((u,v,b),t),two,rfl,Ne.symm diff⟩,?_⟩
    rintro ⟨⟨x,y,c⟩,w⟩ live first second
    change x = u at first
    change y = v at second
    subst x
    subst y
    cases b <;> cases c
    · rfl
    · exact (no w live).elim
    · exact (no w live).elim
    · rfl

theorem edge_unambiguous {f : CNF Nat} {u v : Nat} {b : Bool} (hit : (u,v,b) ∈ evidence f) :
    (u,v,!b) ∉ evidence f := by
  intro both
  obtain ⟨s,_,_,one,_⟩ := ((edge_iff ..).mp both).1
  exact ((edge_iff ..).mp hit).2 s one

def discover (f : CNF Nat) : Option (CNF Nat) :=
  let p := (f,evidence f)
  (ParityReach.anchor p).bind (ParityReach.offer p)

theorem discover_sound {f out : CNF Nat} (hit : discover f = some out) :
    out.Sublist f ∧ out.length < f.length ∧ (out.Satisfiable ↔ f.Satisfiable) := by
  let p := (f,evidence f)
  change (ParityReach.anchor p).bind (ParityReach.offer p) = some out at hit
  cases picked : ParityReach.anchor p with
  | none => simp [picked] at hit
  | some a =>
    rw [picked] at hit
    change ParityReach.offer p a = some out at hit
    have used : a ∈ p.1.flatten := List.mem_of_find?_eq_some picked
    obtain ⟨sub,sat⟩ := ParityReach.finish_sound hit
    exact ⟨sub,ParityReach.offer_shrinks used hit,sat⟩

end CanonicalResidual.TernaryPairEvidence

#print axioms CanonicalResidual.TernaryPairEvidence.edge_iff
#print axioms CanonicalResidual.TernaryPairEvidence.discover_sound
