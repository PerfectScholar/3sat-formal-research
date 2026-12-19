import ResidualOrientedLinkMatching
import Mathlib.Combinatorics.Hall.Finite

/-! A signed variable confined to two rows can satisfy one endpoint of a clause graph edge. -/
namespace CanonicalResidual.PrivateLinkComponents

open Cslib.Logic.PL

set_option maxHeartbeats 1250000
set_option maxRecDepth 20000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

abbrev Ends (V E : Type) := E → Bool → V

def incidentEdges (endAt : Ends V E) (s : Finset V) : Finset E :=
  Finset.univ.filter fun e => endAt e false ∈ s ∨ endAt e true ∈ s

def Connected (endAt : Ends V E) : Prop :=
  ∀ s : Finset V, s.Nonempty → s ≠ Finset.univ →
    ∃ e b, endAt e b ∈ s ∧ endAt e (!b) ∉ s

omit [Fintype V] [DecidableEq E] in
theorem mem_incidentEdges {endAt : Ends V E} {s : Finset V} {e : E} :
    e ∈ incidentEdges endAt s ↔ ∃ b, endAt e b ∈ s := by
  simp [incidentEdges,Bool.exists_bool]

omit [Fintype V] [DecidableEq E] in
theorem incidentEdges_mono (endAt : Ends V E) {s t : Finset V} (inside : s ⊆ t) :
    incidentEdges endAt s ⊆ incidentEdges endAt t := by
  intro e used
  obtain ⟨b,h⟩ := mem_incidentEdges.mp used
  exact mem_incidentEdges.mpr ⟨b,inside h⟩

omit [DecidableEq E] in
theorem incidentEdges_univ (endAt : Ends V E) : incidentEdges endAt Finset.univ = Finset.univ := by
  simp [incidentEdges]

theorem enough_incident_of_proper {endAt : Ends V E} (conn : Connected endAt)
    {s : Finset V} (proper : s ≠ Finset.univ) : s.card ≤ (incidentEdges endAt s).card := by
  induction s using Finset.strongInduction with
  | H s ih =>
    by_cases empty : s = ∅
    · simp [empty]
    obtain ⟨e,b,inside,outside⟩ := conn s (Finset.nonempty_iff_ne_empty.mpr empty) proper
    let t := s.erase (endAt e b)
    have lt : t ⊂ s := Finset.erase_ssubset inside
    have properT : t ≠ Finset.univ := by
      intro eq
      exact proper (Finset.univ_subset_iff.mp (eq ▸ lt.subset))
    have no : e ∉ incidentEdges endAt t := by
      intro used
      obtain ⟨c,there⟩ := mem_incidentEdges.mp used
      cases b <;> cases c <;> simp only [t,Finset.mem_erase,Bool.not_false,Bool.not_true] at there outside
      · exact there.1 rfl
      · exact outside there.2
      · exact outside there.2
      · exact there.1 rfl
    have cap := ih t lt properT
    have sub : insert e (incidentEdges endAt t) ⊆ incidentEdges endAt s :=
      Finset.insert_subset (mem_incidentEdges.mpr ⟨b,inside⟩) (incidentEdges_mono endAt lt.subset)
    have size := Finset.card_le_card sub
    have count := Finset.card_erase_add_one inside
    rw [Finset.card_insert_of_notMem no] at size
    change t.card + 1 = s.card at count
    omega

def Cover (endAt : Ends V E) (s : Finset V) : Prop :=
  ∃ pick : {v : V // v ∈ s} → E, Function.Injective pick ∧
    ∀ i, ∃ b, endAt (pick i) b = i.val

theorem cover_exact {endAt : Ends V E} (conn : Connected endAt) (s : Finset V) :
    Cover endAt s ↔ s ≠ Finset.univ ∨ Fintype.card V ≤ Fintype.card E := by
  classical
  constructor
  · rintro ⟨pick,inj,_⟩
    by_cases all : s = Finset.univ
    · exact .inr (by simpa [Fintype.card_coe,all] using Fintype.card_le_of_injective pick inj)
    · exact .inl all
  · intro allowed
    let choices (i : {v : V // v ∈ s}) := incidentEdges endAt {i.val}
    have hall (t : Finset {v : V // v ∈ s}) : t.card ≤ (t.biUnion choices).card := by
      let forget : {v : V // v ∈ s} ↪ V := Function.Embedding.subtype _
      let u := t.map forget
      have same : t.biUnion choices = incidentEdges endAt u := by
        ext e
        simp only [Finset.mem_biUnion,choices,mem_incidentEdges,Finset.mem_singleton,u,Finset.mem_map]
        constructor
        · rintro ⟨i,hi,b,whereAt⟩
          exact ⟨b,i,hi,whereAt.symm⟩
        · rintro ⟨b,i,hi,whereAt⟩
          exact ⟨i,hi,b,whereAt.symm⟩
      have inc : u ⊆ s := by
        intro v used
        obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp used
        exact i.property
      rw [same,← Finset.card_map forget]
      change u.card ≤ (incidentEdges endAt u).card
      by_cases all : u = Finset.univ
      · have edgeCount := allowed.resolve_left (fun no => no (Finset.univ_subset_iff.mp (all ▸ inc)))
        simpa [all,incidentEdges_univ] using edgeCount
      · exact enough_incident_of_proper conn all
    obtain ⟨pick,inj,uses⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective choices).mp hall
    refine ⟨pick,inj,fun i => ?_⟩
    simpa only [choices,mem_incidentEdges,Finset.mem_singleton] using uses i

theorem connected_edge_floor {endAt : Ends V E} (conn : Connected endAt) :
    Fintype.card V ≤ Fintype.card E + 1 := by
  by_cases empty : IsEmpty V
  · let := empty
    simp
  · obtain ⟨v⟩ := not_isEmpty_iff.mp empty
    have proper : (Finset.univ.erase v : Finset V) ≠ Finset.univ := by
      intro h
      have no := Finset.notMem_erase v (Finset.univ : Finset V)
      rw [h] at no
      exact no (Finset.mem_univ v)
    have count : (Finset.univ.erase v : Finset V).card + 1 = Fintype.card V := by
      simpa using Finset.card_erase_add_one (Finset.mem_univ v)
    have covered := enough_incident_of_proper conn proper
    have subset := Finset.card_le_card (Finset.subset_univ (incidentEdges endAt (Finset.univ.erase v)))
    rw [Finset.card_univ] at subset
    omega

def Fits (endAt : Ends V E) (name : E ↪ Nat) (rows : V → Clause Nat) : Prop :=
  ∀ v e b, (name e,b) ∈ rows v ↔ endAt e b = v

noncomputable def exterior (name : E ↪ Nat) (r : Clause Nat) : Clause Nat :=
  open Classical in r.filter fun l => decide (l.1 ∉ Set.range name)

omit [DecidableEq E] in
theorem mem_exterior {name : E ↪ Nat} {r : Clause Nat} {l : Literal Nat} :
    l ∈ exterior name r ↔ l ∈ r ∧ l.1 ∉ Set.range name := by
  classical
  simp [exterior]

noncomputable def need (name : E ↪ Nat) (rows : V → Clause Nat) (a : Nat → Bool) : Finset V :=
  Finset.univ.filter fun v => (exterior name (rows v)).eval a = false

def Projects (name : E ↪ Nat) (rows : V → Clause Nat) (a : Nat → Bool) : Prop :=
  ∃ b : Nat → Bool, (∀ v, (rows v).eval b = true) ∧
    ∀ x, x ∉ Set.range name → b x = a x

theorem projection_is_cover {endAt : Ends V E} {name : E ↪ Nat} {rows : V → Clause Nat}
    (fits : Fits endAt name rows) (a : Nat → Bool) :
    Projects name rows a ↔ Cover endAt (need name rows a) := by
  classical
  constructor
  · rintro ⟨b,model,agrees⟩
    have hit (i : {v : V // v ∈ need name rows a}) :
        ∃ e : E, endAt e (b (name e)) = i.val := by
      obtain ⟨⟨x,s⟩,listed,on⟩ := (Clause.eval_eq_true_iff ..).mp (model i.val)
      have internal : x ∈ Set.range name := by
        by_contra off
        have needFalse := (Finset.mem_filter.mp i.property).2
        have yes := (Clause.eval_eq_true_iff a (exterior name (rows i.val))).mpr
          ⟨(x,s),mem_exterior.mpr ⟨listed,off⟩,(agrees x off).symm.trans on⟩
        rw [yes] at needFalse
        contradiction
      obtain ⟨e,rfl⟩ := internal
      exact ⟨e,on.symm ▸ (fits i.val e s).mp listed⟩
    let pick (i : {v : V // v ∈ need name rows a}) := Classical.choose (hit i)
    have point (i : {v : V // v ∈ need name rows a}) :
        endAt (pick i) (b (name (pick i))) = i.val := Classical.choose_spec (hit i)
    refine ⟨pick,?_,fun i => ⟨b (name (pick i)),point i⟩⟩
    intro i j same
    apply Subtype.ext
    exact (point i).symm.trans (same ▸ point j)
  · rintro ⟨pick,inj,used⟩
    let sign (e : E) : Bool := decide (∃ i, pick i = e ∧ endAt e true = i.val)
    let b := Function.extend name sign a
    have ext (x : Nat) (off : x ∉ Set.range name) : b x = a x :=
      Function.extend_apply' sign a x off
    have priv (e : E) : b (name e) = sign e := name.injective.extend_apply sign a e
    refine ⟨b,fun v => ?_,ext⟩
    by_cases required : v ∈ need name rows a
    · let i : {v : V // v ∈ need name rows a} := ⟨v,required⟩
      have endpoint : endAt (pick i) (sign (pick i)) = v := by
        by_cases pos : endAt (pick i) true = v
        · have yes : sign (pick i) = true := decide_eq_true ⟨i,rfl,pos⟩
          simpa [yes] using pos
        · have no : sign (pick i) = false := by
            apply decide_eq_false
            rintro ⟨j,eq,other⟩
            obtain rfl := inj eq
            exact pos other
          obtain ⟨s,whereAt⟩ := used i
          rcases s with _ | _
          · simpa [no] using whereAt
          · exact (pos whereAt).elim
      exact (Clause.eval_eq_true_iff ..).mpr
        ⟨(name (pick i),sign (pick i)),(fits ..).mpr endpoint,priv (pick i)⟩
    · have outside : (exterior name (rows v)).eval a = true := by
        cases h : (exterior name (rows v)).eval a
        · exact (required (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)).elim
        · rfl
      obtain ⟨l,listed,on⟩ := (Clause.eval_eq_true_iff ..).mp outside
      exact (Clause.eval_eq_true_iff ..).mpr
        ⟨l,(mem_exterior.mp listed).1,(ext l.1 (mem_exterior.mp listed).2).trans on⟩

theorem connected_boundary_exact {endAt : Ends V E} {name : E ↪ Nat} {rows : V → Clause Nat}
    (conn : Connected endAt) (fits : Fits endAt name rows) (a : Nat → Bool) :
    Projects name rows a ↔
      Fintype.card V ≤ Fintype.card E ∨ ∃ v, (exterior name (rows v)).eval a = true := by
  rw [projection_is_cover fits,cover_exact conn,or_comm]
  apply or_congr_right
  constructor
  · intro omitted
    by_contra! no
    apply omitted
    ext v
    have off : (exterior name (rows v)).eval a = false := Bool.eq_false_of_not_eq_true (no v)
    simp [need,off]
  · rintro ⟨v,yes⟩ all
    have no := (Finset.mem_filter.mp (all.symm ▸ Finset.mem_univ v)).2
    change (exterior name (rows v)).eval a = false at no
    rw [yes] at no
    contradiction

end CanonicalResidual.PrivateLinkComponents
