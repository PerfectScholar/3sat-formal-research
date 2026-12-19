import ResidualNAEQuadraticBudgetClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.Dominance

open Budget (defect edgeMass preferred)
open Iteration (Feasible evalInteger)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest (edgeBit)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Table expand lookup)

set_option maxHeartbeats 1850000

def incident (v : Nat) (es : List Coupling) : List Coupling := es.filter (touches v)

def findAt (es : List Coupling) (v : Nat) : Option Coupling :=
  let near := incident v es
  let total := edgeMass near
  near.find? (fun r => decide (total ≤ 2*r.2.natAbs))

abbrev Choice := Nat × Coupling

def pick (es : List Coupling) : Option Choice :=
  (liveNames es).findSome? (fun v => (findAt es v).map (fun r => (v,r)))

def substitution (c : Choice) : Table := [(c.1,(other c.1 c.2,preferred c.2))]

def eliminate (e : Energy) (c : Choice) : Energy := Budget.transport (substitution c) e

def tick (e : Energy) : Energy := ((pick e.2).map (eliminate e)).getD e

theorem near_iff {v : Nat} {r : Coupling} :
    touches v r = true ↔ r.1.1 ≠ r.1.2 ∧ (r.1.1 = v ∨ r.1.2 = v) := by
  simp [touches]

theorem other_ne {v : Nat} {r : Coupling} (h : touches v r = true) : other v r ≠ v := by
  obtain ⟨off,hx | hy⟩ := near_iff.mp h
  · simpa [other,hx] using Ne.symm off
  · simpa [other,hy,off] using (show r.1.1 ≠ v by rwa [← hy])

theorem other_live {v : Nat} {r : Coupling} {es : List Coupling}
    (used : r ∈ es) : other v r ∈ liveNames es := by
  apply Iteration.live_hit.mpr
  refine ⟨r,used,?_⟩
  unfold other
  split <;> simp

theorem findAt_sound {es : List Coupling} {v : Nat} {r : Coupling} (h : findAt es v = some r) :
    r ∈ es ∧ touches v r = true ∧ edgeMass (incident v es) ≤ 2*r.2.natAbs := by
  have found : (incident v es).find? (fun q => decide (edgeMass (incident v es) ≤ 2*q.2.natAbs)) =
      some r := h
  obtain ⟨inside,near⟩ := List.mem_filter.mp (List.mem_of_find?_eq_some found)
  have verdict := List.find?_some found
  exact ⟨inside,near,of_decide_eq_true verdict⟩

theorem pick_sound {es : List Coupling} {v : Nat} {r : Coupling} (h : pick es = some (v,r)) :
    v ∈ liveNames es ∧ r ∈ es ∧ touches v r = true ∧ edgeMass (incident v es) ≤ 2*r.2.natAbs := by
  obtain ⟨before,x,after,shape,hit,_⟩ := List.findSome?_eq_some_iff.mp h
  have hx : x ∈ liveNames es := by rw [shape]; simp
  cases eq : findAt es x with
  | none => simp [eq] at hit
  | some q =>
    have same : x = v ∧ q = r := by simpa [eq] using hit
    rcases same with ⟨rfl,rfl⟩
    exact ⟨hx,findAt_sound eq⟩

private theorem defect_away (a : Nat → Bool) (v : Nat) (b : Bool) (r : Coupling)
    (miss : touches v r = false) : defect (Function.update a v b) r = defect a r := by
  by_cases loop : r.1.1 = r.1.2
  · simp [defect,loop]
  · have apart : r.1.1 ≠ v ∧ r.1.2 ≠ v := by
      have impossible (eq : r.1.1 = v ∨ r.1.2 = v) : False := by
        have hit := near_iff.mpr ⟨loop,eq⟩
        rw [miss] at hit
        contradiction
      exact ⟨fun eq => impossible (.inl eq),fun eq => impossible (.inr eq)⟩
    simp [defect,edgeBit,Function.update_of_ne,apart.1,apart.2]

private theorem defect_cap (a : Nat → Bool) (r : Coupling) : defect a r ≤ 2*r.2.natAbs := by
  unfold defect
  split <;> omega

private theorem chosen_parity (a : Nat → Bool) {v : Nat} {r : Coupling}
    (near : touches v r = true) (b : Bool) :
    edgeBit (Function.update a v b) r.1 = (b ^^ a (other v r)) := by
  obtain ⟨off,atV⟩ := near_iff.mp near
  rcases atV with hx | hy
  · have ne : r.1.2 ≠ v := hx ▸ Ne.symm off
    simp [edgeBit,other,hx,Function.update_of_ne ne]
  · have ne : r.1.1 ≠ v := hy ▸ off
    simp [edgeBit,other,ne,hy,Bool.xor_comm]

private theorem change_bound (a : Nat → Bool) (v : Nat) (b : Bool) (es : List Coupling) :
    (es.map (defect (Function.update a v b))).sum ≤
      (es.map (defect a)).sum + 2*edgeMass (incident v es) := by
  induction es with
  | nil => simp [incident,edgeMass]
  | cons r es ih =>
    cases near : touches v r
    · have read := defect_away a v b r near
      have rest : incident v (r::es) = incident v es := by simp [incident,near]
      simp only [List.map_cons,List.sum_cons,rest,read]
      omega
    · have charge := defect_cap (Function.update a v b) r
      have rest : incident v (r::es) = r::incident v es := by simp [incident,near]
      simp only [List.map_cons,List.sum_cons,rest]
      change _ ≤ _ + 2*(r.2.natAbs + edgeMass (incident v es))
      omega

private theorem incident_split {v : Nat} {r : Coupling} {es : List Coupling}
    (h : r ∈ es) (near : touches v r = true) :
    (incident v es).Perm (r :: incident v (es.erase r)) := by
  have split := (List.perm_cons_erase h).filter (touches v)
  simpa [incident,near] using split

theorem substitution_optimal (a : Nat → Bool) {es : List Coupling} {v : Nat} {r : Coupling}
    (used : r ∈ es) (near : touches v r = true)
    (strong : edgeMass (incident v es) ≤ 2*r.2.natAbs) :
    evalInteger es (Function.update a v (a (other v r) ^^ preferred r)) ≤ evalInteger es a := by
  let b := a (other v r) ^^ preferred r
  let af := Function.update a v b
  change evalInteger es af ≤ evalInteger es a
  by_cases same : a v = b
  · have eq : af = a := by
      funext u
      by_cases hu : u = v
      · subst u
        simp [af,same]
      · simp [af,Function.update_of_ne hu]
    rw [eq]
  · have ua : Function.update a v (a v) = a := by
      funext u
      by_cases hu : u = v
      · subst u
        simp
      · simp [Function.update_of_ne hu]
    have old := chosen_parity a near (a v)
    rw [ua] at old
    have new := chosen_parity a near b
    have okay : edgeBit af r.1 = preferred r := by
      change edgeBit (Function.update a v b) r.1 = _
      rw [new]
      change ((a (other v r) ^^ preferred r) ^^ a (other v r)) = preferred r
      cases a (other v r) <;> cases preferred r <;> rfl
    have fails : edgeBit a r.1 ≠ preferred r := by
      intro good
      apply same
      rw [old] at good
      change a v = (a (other v r) ^^ preferred r)
      calc
        a v = ((a v ^^ a (other v r)) ^^ a (other v r)) := by
          cases a v <;> cases a (other v r) <;> rfl
        _ = (a (other v r) ^^ preferred r) := by rw [good,Bool.xor_comm]
    have zero : defect af r = 0 := by simp [defect,okay]
    have full : defect a r = 2*r.2.natAbs := by simp [defect,(near_iff.mp near).1,fails]
    have charge : edgeMass (incident v es) = r.2.natAbs+edgeMass (incident v (es.erase r)) :=
      ((incident_split used near).map (fun p : Coupling => p.2.natAbs)).sum_eq
    have rest := change_bound a v b (es.erase r)
    have perm := List.perm_cons_erase used
    rw [Budget.score_decomposition,Budget.score_decomposition,
      (perm.map (defect af)).sum_eq,(perm.map (defect a)).sum_eq]
    simp only [List.map_cons,List.sum_cons,zero,full]
    change ((es.erase r).map (defect af)).sum ≤ _ at rest
    omega

theorem substitution_read (a : Nat → Bool) (v : Nat) (r : Coupling) :
    expand (substitution (v,r)) a = Function.update a v (a (other v r) ^^ preferred r) := by
  funext x
  by_cases hx : x = v
  · subst x
    simp [substitution,expand,lookup]
  · simp [substitution,expand,lookup,hx,Ne.symm hx]

theorem eliminate_exact {e : Energy} {v : Nat} {r : Coupling} (used : r ∈ e.2)
    (near : touches v r = true) (strong : edgeMass (incident v e.2) ≤ 2*r.2.natAbs) :
    Feasible (eliminate e (v,r)) ↔ Feasible e := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨expand (substitution (v,r)) a,(Budget.transport_exact _ _ _).mp ha⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,(Budget.transport_exact _ _ _).mpr ?_⟩
    rw [substitution_read,← Iteration.evalInteger_exact]
    rw [← Iteration.evalInteger_exact] at ha
    have le := substitution_optimal a used near strong
    exact le_trans (by exact_mod_cast le) ha

theorem tick_exact (e : Energy) : Feasible (tick e) ↔ Feasible e := by
  cases h : pick e.2 with
  | none => simp [tick,h]
  | some c =>
    obtain ⟨v,r⟩ := c
    obtain ⟨_,used,near,bound⟩ := pick_sound h
    simpa only [tick,h,Option.map_some,Option.getD_some] using eliminate_exact used near bound

#print axioms pick_sound
#print axioms substitution_optimal
#print axioms eliminate_exact
#print axioms tick_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.Dominance
