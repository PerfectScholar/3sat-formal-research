import ResidualColourPaletteBoundaryGateWitnessTripleEntry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessDefault

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open Support (Table Scope)
open WitnessSplit (Covered)

set_option maxRecDepth 6500
set_option maxHeartbeats 1650000

abbrev ChoiceRow := Clause Nat
abbrev Entry := ChoiceRow × Literal Nat
abbrev Base := Table × ChoiceRow
abbrev Work := (Base × CNF Nat) × ChoiceRow
abbrev Plan := ChoiceRow × List Entry

def thin (rs : CNF Nat) : CNF Nat := rs.filter fun r => decide (r.length ≤ 2)
def wide (rs : CNF Nat) : CNF Nat := rs.filter fun r => !(decide (r.length ≤ 2))

def blocker (q : Base × Literal Nat) : ChoiceRow :=
  q.1.2.filter fun p => !WitnessSeparator.compatibleWith ((q.1.1,q.2),p)

def choose (q : (Base × ChoiceRow) × ChoiceRow) : Literal Nat :=
  (q.2.find? fun p => blocker (q.1.1,p) == q.1.2).getD (0,false)

def picks (q : Work) : List Entry :=
  q.1.2.map fun r => (r,choose ((q.1.1,q.2),r))

def residual (e : Entry) : ChoiceRow := e.1.filter (· != e.2)

def valid (q : (Base × ChoiceRow) × Entry) : Bool :=
  q.2.1.contains q.2.2 && blocker (q.1.1,q.2.2) == q.1.2 && decide ((residual q.2).length ≤ 2)

def checked (q : (Base × ChoiceRow) × List Entry) : Bool :=
  (q.2.all fun e => valid (q.1,e)) && Witness.clique (q.1.1.1,q.2.map Prod.snd)

def trial (q : Work) : Option Plan :=
  let es := picks q
  if checked ((q.1.1,q.2),es) then some (q.2,es) else none

def discover (s : Scope) : Option Plan :=
  let base := (s.1,WitnessBinary.alphabet (thin s.2))
  let rs := wide s.2
  (rs.headD []).findSome? fun p => trial ((base,rs),blocker (base,p))

def offRow (q : ChoiceRow × ChoiceRow) : ChoiceRow := q.2.filter fun p => !q.1.contains p

def offRows (q : CNF Nat × ChoiceRow) : CNF Nat :=
  (thin q.1).map fun r => offRow (q.2,r)

def onRows (q : CNF Nat × List Entry) : CNF Nat :=
  thin q.1 ++ q.2.map residual

def Layout (s : Scope) (plan : Plan) : Prop :=
  plan.2.map Prod.fst = wide s.2 ∧
  (∀ e ∈ plan.2,e.2 ∈ e.1 ∧ blocker ((s.1,WitnessBinary.alphabet (thin s.2)),e.2) = plan.1 ∧
    (residual e).length ≤ 2) ∧
  Witness.clique (s.1,plan.2.map Prod.snd) = true

theorem thin_mem {rs : CNF Nat} {r : ChoiceRow} : r ∈ thin rs ↔ r ∈ rs ∧ r.length ≤ 2 := by
  simp [thin]

theorem wide_mem {rs : CNF Nat} {r : ChoiceRow} : r ∈ wide rs ↔ r ∈ rs ∧ ¬ r.length ≤ 2 := by
  simp [wide]

theorem blocker_mem {q : Base × Literal Nat} {p : Literal Nat} :
    p ∈ blocker q ↔ p ∈ q.1.2 ∧ WitnessSeparator.compatibleWith ((q.1.1,q.2),p) = false := by
  simp [blocker]

theorem off_row_mem {q : ChoiceRow × ChoiceRow} {p : Literal Nat} :
    p ∈ offRow q ↔ p ∈ q.2 ∧ p ∉ q.1 := by
  simp [offRow]

theorem residual_mem {e : Entry} {p : Literal Nat} :
    p ∈ residual e ↔ p ∈ e.1 ∧ p ≠ e.2 := by
  simp [residual]

theorem trial_layout {s : Scope} {b : ChoiceRow} {plan : Plan}
    (accepted : trial (((s.1,WitnessBinary.alphabet (thin s.2)),wide s.2),b) = some plan) :
    Layout s plan := by
  let base := (s.1,WitnessBinary.alphabet (thin s.2))
  let es := picks ((base,wide s.2),b)
  change (if checked ((base,b),es) then some (b,es) else none) = some plan at accepted
  split at accepted
  · rename_i gate
    cases accepted
    obtain ⟨each,together⟩ := Bool.and_eq_true_iff.mp gate
    refine ⟨?_,?_,together⟩
    · simp [es,picks,List.map_map,Function.comp_def]
    · intro e he
      have h := List.all_eq_true.mp each e he
      simpa only [valid,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq,decide_eq_true_eq,and_assoc] using h
  · cases accepted

theorem discover_layout {s : Scope} {plan : Plan} (got : discover s = some plan) : Layout s plan := by
  obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some got
  exact trial_layout hit

theorem off_width (rs : CNF Nat) (b : ChoiceRow) : ∀ r ∈ offRows (rs,b),r.length ≤ 2 := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  exact (List.length_filter_le ..).trans (thin_mem.mp hu).2

theorem on_width {s : Scope} {plan : Plan} (h : Layout s plan) :
    ∀ r ∈ onRows (s.2,plan.2),r.length ≤ 2 := by
  intro r hr
  rcases List.mem_append.mp hr with ht | he
  · exact (thin_mem.mp ht).2
  · change r ∈ plan.2.map residual at he
    obtain ⟨e,entryIn,rfl⟩ := (List.mem_map (f := residual)).mp he
    exact (h.2.1 e entryIn).2.2

private theorem cover_restrict {t : Table} {rs : CNF Nat} {ps : ChoiceRow}
    (pairs : Witness.clique (t,ps) = true) (covers : ∀ r ∈ rs,∃ p ∈ r,p ∈ ps) :
    Covered t rs := by
  let used := ps.filter fun p => rs.flatten.contains p
  have select {p : Literal Nat} : p ∈ used ↔ p ∈ ps ∧ p ∈ rs.flatten := by
    simp [used]
  refine ⟨used,fun _ hp => (select.mp hp).2,(Witness.clique_exact _).mpr ?_,?_⟩
  · intro p hp q hq
    exact (Witness.clique_exact _).mp pairs p (select.mp hp).1 q (select.mp hq).1
  · intro r hr
    obtain ⟨p,hp,listed⟩ := covers r hr
    exact ⟨p,hp,select.mpr ⟨listed,List.mem_flatten.mpr ⟨r,hr,hp⟩⟩⟩

private theorem from_on {s : Scope} {plan : Plan} (h : Layout s plan)
    (sat : Covered s.1 (onRows (s.2,plan.2))) : Covered s.1 s.2 := by
  obtain ⟨ps,_,pairs,covers⟩ := sat
  refine cover_restrict pairs ?_
  intro r hr
  by_cases narrow : r.length ≤ 2
  · exact covers r (List.mem_append_left _ (thin_mem.mpr ⟨hr,narrow⟩))
  · have found : r ∈ plan.2.map Prod.fst := h.1.symm ▸ (wide_mem.mpr ⟨hr,narrow⟩)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp found
    obtain ⟨p,hp,used⟩ := covers (residual e) (List.mem_append_right _ (List.mem_map_of_mem he))
    exact ⟨p,(residual_mem.mp hp).1,used⟩

private theorem from_off {s : Scope} {plan : Plan} (h : Layout s plan)
    (sat : Covered s.1 (offRows (s.2,plan.1))) : Covered s.1 s.2 := by
  obtain ⟨ps,source,pairs,covers⟩ := sat
  let ds := plan.2.map Prod.snd
  have cross {p q : Literal Nat} (hp : p ∈ ps) (hq : q ∈ ds) :
      WitnessSeparator.compatibleWith ((s.1,q),p) = true := by
    obtain ⟨r,hr,inRow⟩ := List.mem_flatten.mp (source hp)
    obtain ⟨before,old,rfl⟩ := List.mem_map.mp hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
    have ⟨pThin,pOff⟩ := off_row_mem.mp inRow
    have inBase : p ∈ WitnessBinary.alphabet (thin s.2) :=
      WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨before,old,pThin⟩)
    by_contra no
    have bad := Bool.eq_false_iff.mpr no
    apply pOff
    rw [← (h.2.1 e he).2.1]
    exact blocker_mem.mpr ⟨inBase,bad⟩
  have both : Witness.clique (s.1,ps ++ ds) = true := by
    apply (Witness.clique_exact _).mpr
    intro p hp q hq
    rcases List.mem_append.mp hp with a | a <;> rcases List.mem_append.mp hq with b | b
    · exact (Witness.clique_exact _).mp pairs p a q b
    · exact (Bool.and_eq_true_iff.mp (cross a b)).2
    · exact (Bool.and_eq_true_iff.mp (cross b a)).1
    · exact (Witness.clique_exact _).mp h.2.2 p a q b
  refine cover_restrict both ?_
  intro r hr
  by_cases narrow : r.length ≤ 2
  · obtain ⟨p,hp,used⟩ := covers (offRow (plan.1,r))
      (List.mem_map_of_mem (thin_mem.mpr ⟨hr,narrow⟩))
    exact ⟨p,(off_row_mem.mp hp).1,List.mem_append_left _ used⟩
  · have found : r ∈ plan.2.map Prod.fst := h.1.symm ▸ (wide_mem.mpr ⟨hr,narrow⟩)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp found
    exact ⟨e.2,(h.2.1 e he).1,List.mem_append_right _ (List.mem_map_of_mem he)⟩

theorem projection_exact {s : Scope} {plan : Plan} (h : Layout s plan) :
    Covered s.1 s.2 ↔ Covered s.1 (offRows (s.2,plan.1)) ∨ Covered s.1 (onRows (s.2,plan.2)) := by
  constructor
  · rintro ⟨ps,_,pairs,covers⟩
    by_cases hit : ∃ p ∈ ps,p ∈ WitnessBinary.alphabet (thin s.2) ∧ p ∈ plan.1
    · obtain ⟨p,hp,base,on⟩ := hit
      right
      refine cover_restrict pairs ?_
      intro r hr
      rcases List.mem_append.mp hr with ht | he
      · exact covers r (thin_mem.mp ht).1
      · change r ∈ plan.2.map residual at he
        obtain ⟨e,entryIn,rfl⟩ := (List.mem_map (f := residual)).mp he
        have listed : e.1 ∈ wide s.2 := h.1 ▸ List.mem_map_of_mem entryIn
        obtain ⟨q,hq,chosen⟩ := covers e.1 (wide_mem.mp listed).1
        refine ⟨q,residual_mem.mpr ⟨hq,?_⟩,chosen⟩
        intro same
        subst q
        have blocked : p ∈ blocker ((s.1,WitnessBinary.alphabet (thin s.2)),e.2) :=
          (h.2.1 e entryIn).2.1.symm ▸ on
        have good := (Witness.clique_exact _).mp pairs
        have fits : WitnessSeparator.compatibleWith ((s.1,e.2),p) = true :=
          Bool.and_eq_true_iff.mpr ⟨good _ chosen _ hp,good _ hp _ chosen⟩
        exact Bool.noConfusion (fits.symm.trans (blocker_mem.mp blocked).2)
    · left
      refine cover_restrict pairs ?_
      intro r hr
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
      obtain ⟨p,hp,chosen⟩ := covers u (thin_mem.mp hu).1
      refine ⟨p,off_row_mem.mpr ⟨hp,?_⟩,chosen⟩
      intro on
      exact hit ⟨p,chosen,WitnessBinary.alphabet_mem.mpr (List.mem_flatten.mpr ⟨u,hu,hp⟩),on⟩
  · exact fun h' => h'.elim (from_off h) (from_on h)

def binary (s : Scope) : Bool := !(GuardImplicationTable.build (WitnessBinary.formula s)).1

theorem binary_exact {s : Scope} (small : ∀ r ∈ s.2,r.length ≤ 2) :
    binary s = true ↔ Covered s.1 s.2 := by
  classical
  have fit : WitnessBinary.fits s.2 = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (small r hr)
  have conflict := (GuardImplicationTable.conflict_exact (WitnessBinary.formula_width fit)).trans
    (not_congr (WitnessBinary.formula_exact s))
  rw [binary,Bool.not_eq_true',Bool.eq_false_iff]
  exact (not_congr conflict).trans not_not

def resolve (q : Scope × Plan) : Bool :=
  binary (q.1.1,offRows (q.1.2,q.2.1)) || binary (q.1.1,onRows (q.1.2,q.2.2))

theorem resolve_exact {q : Scope × Plan} (h : Layout q.1 q.2) :
    resolve q = true ↔ Covered q.1.1 q.1.2 := by
  rw [resolve,Bool.or_eq_true,binary_exact (off_width q.1.2 q.2.1),binary_exact (on_width h)]
  exact (projection_exact h).symm

def solve (s : Scope) : Option Bool :=
  if WitnessBinary.fits s.2 then some (binary s)
  else (discover s).map fun plan => resolve (s,plan)

theorem solve_exact {s : Scope} {b : Bool} (hit : solve s = some b) :
    b = true ↔ Covered s.1 s.2 := by
  unfold solve at hit
  split at hit
  · rename_i fit
    cases hit
    exact binary_exact (fun r hr => of_decide_eq_true (List.all_eq_true.mp fit r hr))
  · obtain ⟨plan,hp,rfl⟩ := Option.map_eq_some_iff.mp hit
    exact resolve_exact (discover_layout hp)

theorem solve_complete_of_discover {s : Scope} {plan : Plan} (got : discover s = some plan) :
    ∃ b,solve s = some b ∧ (b = true ↔ Covered s.1 s.2) := by
  have existsB : ∃ b,solve s = some b := by
    unfold solve
    split
    · exact ⟨_,rfl⟩
    · exact ⟨resolve (s,plan),by rw [got]; rfl⟩
  obtain ⟨b,hb⟩ := existsB
  exact ⟨b,hb,solve_exact hb⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.WitnessDefault
