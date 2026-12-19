import ResidualBorrowedFrameRecognition

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open PeerMatrix (positive)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

def uses (name : Nat) (r : Key) : Bool := r.any fun l => l.1 == name

def incoming (f : CNF Nat) (h : Nat) : List Nat :=
  (((entrances f).filter (fun e => e.2 == h)).map Prod.fst).dedup

def touches (h : Nat) (e : Arc) : Bool := e.1 == h || e.2 == h

def other (h : Nat) (e : Arc) : Nat := if e.1 == h then e.2 else e.1

def outgoing (f : CNF Nat) (h : Nat) : List Nat :=
  (((negativeEdges f).filter (touches h)).map (other h)).dedup

def supportedAt (es : List Arc) (h : Nat) (r : Key) : Bool :=
  if uses h r then
    if isEntrance r then (ingress r).2 == h && !internal es (ingress r).1
    else isNegative r && touches h (endpoints r) && !internal es (other h (endpoints r))
  else true

def smallInput (f : CNF Nat) (h : Nat) : Bool := decide ((incoming f h).length ≤ 1)

def smallOutput (f : CNF Nat) (h : Nat) : Bool := decide ((outgoing f h).length ≤ 1)

def selected (f ms : CNF Nat) (h : Nat) : Bool :=
  (h != 3) && internal (entrances f) h && !(ms.any (uses h)) &&
    f.all (supportedAt (entrances f) h) && (smallInput f h || smallOutput f h)

def visible (f ms : CNF Nat) (h : Nat) : Prop := selected f ms h = false

def touched (f ms : CNF Nat) (r : Key) : Bool := r.any fun l => selected f ms l.1

def activeEnds (f ms : CNF Nat) (e : Arc) : Arc :=
  if selected f ms e.1 then e else (e.2,e.1)

/-- Drive each contraction from the side that may have several endpoints. -/
def projectRow (f ms : CNF Nat) (r : Key) : Option Key :=
  if touched f ms r then
    if isEntrance r then
      let e := ingress r
      if smallInput f e.2 then none
      else ((outgoing f e.2).head?).map (fun b => normalizedNegative (e.1,b))
    else
      let e := activeEnds f ms (endpoints r)
      if smallInput f e.1 then ((incoming f e.1).head?).map (fun a => normalizedNegative (a,e.2))
      else none
  else some r

def project (f ms : CNF Nat) : CNF Nat := (f.filterMap (projectRow f ms)).dedup

def liftModel (f ms : CNF Nat) (a : Nat → Bool) (h : Nat) : Bool :=
  if selected f ms h then (incoming f h).any a else a h

theorem visible_value {f ms : CNF Nat} {a : Nat → Bool} {h : Nat} (hv : visible f ms h) :
    liftModel f ms a h = a h := by
  unfold visible at hv
  simp [liftModel,hv]

private theorem select_flags {f ms : CNF Nat} {h : Nat} (taken : selected f ms h = true) :
    h ≠ 3 ∧ internal (entrances f) h = true ∧ (ms.any (uses h)) = false ∧
      f.all (supportedAt (entrances f) h) = true ∧ (smallInput f h || smallOutput f h) = true := by
  simp only [selected,Bool.and_eq_true_iff,bne_iff_ne,Bool.not_eq_true'] at taken
  obtain ⟨⟨⟨⟨pin,mark⟩,quiet⟩,fits⟩,degree⟩ := taken
  exact ⟨pin,mark,quiet,fits,degree⟩

private theorem not_selected {f ms : CNF Nat} {h : Nat} (no : internal (entrances f) h = false) :
    visible f ms h := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have contradiction := (select_flags yes).2.1
  rw [no] at contradiction
  exact Bool.false_ne_true contradiction

private theorem plain_when_untouched {f ms : CNF Nat} {r : Key} (h : touched f ms r = false) :
    RowOver (visible f ms) r := by
  intro l hl
  apply Bool.eq_false_iff.mpr
  intro caught
  have touch : touched f ms r = true := List.any_eq_true.mpr ⟨l,hl,caught⟩
  rw [h] at touch
  contradiction

theorem mixed_visible (f ms : CNF Nat) : FormulaOver (visible f ms) ms := by
  intro r hr l hl
  apply Bool.eq_false_iff.mpr
  intro yes
  have kept := (select_flags yes).2.2.1
  have acts : uses l.1 r = true := List.any_eq_true.mpr ⟨l,hl,by simp⟩
  have seen : ms.any (uses l.1) = true := List.any_eq_true.mpr ⟨r,hr,acts⟩
  rw [kept] at seen
  contradiction

theorem pin_visible (f ms : CNF Nat) : visible f ms (positive 3).1 := by
  apply Bool.eq_false_iff.mpr
  intro yes
  exact (select_flags yes).1 rfl

private theorem pair_lits {r : Key} (n : r.length = 2) :
    r = [(literals r).1,(literals r).2] := by
  rcases r with _ | ⟨a,_ | ⟨b,rest⟩⟩
  · simp at n
  · simp at n
  · cases rest with
    | nil => rfl
    | cons c cs => simp at n

private theorem entrance_width {r : Key} (he : isEntrance r = true) : r.length = 2 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp he).1

private theorem negative_width {r : Key} (he : isNegative r = true) : r.length = 2 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).1

private theorem use_pair {r : Key} (n : r.length = 2) (h : Nat) :
    uses h r = ((literals r).1.1 == h || (literals r).2.1 == h) := by
  conv_lhs => rw [pair_lits n]
  simp [uses]

private theorem has_entrance_names {r : Key} (hs : isEntrance r = true) (h : Nat) :
    uses h r = true ↔ h = (ingress r).1 ∨ h = (ingress r).2 := by
  rw [use_pair (entrance_width hs)]
  simp only [Bool.or_eq_true_iff,beq_iff_eq]
  rw [@eq_comm Nat (literals r).1.1 h,@eq_comm Nat (literals r).2.1 h]
  cases sign : (literals r).1.2
  · simp [ingress,sign]
  · simp [ingress,sign,or_comm]

private theorem has_negative_names {r : Key} (hs : isNegative r = true) (h : Nat) :
    uses h r = true ↔ h = (endpoints r).1 ∨ h = (endpoints r).2 := by
  rw [use_pair (negative_width hs)]
  simp only [Bool.or_eq_true_iff,beq_iff_eq,endpoints]
  rw [@eq_comm Nat (literals r).1.1 h,@eq_comm Nat (literals r).2.1 h]

private theorem selected_touch {f ms : CNF Nat} {r : Key} {h : Nat}
    (both : uses h r = true) (taken : selected f ms h = true) : touched f ms r = true := by
  obtain ⟨l,seen,eq⟩ := List.any_eq_true.mp both
  have name : l.1 = h := beq_iff_eq.mp eq
  exact List.any_eq_true.mpr ⟨l,seen,name ▸ taken⟩

private theorem touched_vertex {f ms : CNF Nat} {r : Key} (bad : touched f ms r = true) :
    ∃ h, uses h r = true ∧ selected f ms h = true := by
  obtain ⟨l,used,taken⟩ := List.any_eq_true.mp bad
  exact ⟨l.1,List.any_eq_true.mpr ⟨l,used,by simp⟩,taken⟩

private theorem entrance_at_selected {f ms : CNF Nat} {r : Key} {h : Nat} (hr : r ∈ f)
    (touch : uses h r = true) (chosen : selected f ms h = true) (sign : isEntrance r = true) :
    (ingress r).2 = h ∧ visible f ms (ingress r).1 := by
  have ok := List.all_eq_true.mp (select_flags chosen).2.2.2.1 r hr
  simp only [supportedAt,touch,sign,ite_true,Bool.and_eq_true_iff,beq_iff_eq] at ok
  exact ⟨ok.1,not_selected (false_of_not_true ok.2)⟩

private theorem negative_at_selected {f ms : CNF Nat} {r : Key} {h : Nat} (hr : r ∈ f)
    (touch : uses h r = true) (chosen : selected f ms h = true) (sign : isEntrance r = false) :
    isNegative r = true ∧ touches h (endpoints r) = true ∧ visible f ms (other h (endpoints r)) := by
  have ok := List.all_eq_true.mp (select_flags chosen).2.2.2.1 r hr
  simp only [supportedAt,touch,sign,ite_true,Bool.false_eq_true,ite_false,Bool.and_eq_true_iff] at ok
  exact ⟨ok.1.1,ok.1.2,not_selected (false_of_not_true ok.2)⟩

private theorem named_end {f ms : CNF Nat} {e : Arc} {h : Nat}
    (hit : touches h e = true) (chosen : selected f ms h = true)
    (quiet : visible f ms (other h e)) : activeEnds f ms e = (h,other h e) := by
  simp only [touches,Bool.or_eq_true_iff,beq_iff_eq] at hit
  by_cases front : e.1 = h
  · have on : selected f ms e.1 = true := front ▸ chosen
    rw [activeEnds,ite_eq_left on,other,ite_eq_left (beq_iff_eq.mpr front)]
    exact Prod.ext front rfl
  · have back : e.2 = h := hit.resolve_left front
    have off : selected f ms e.1 = false := by
      simpa [visible,other,front] using quiet
    simp [activeEnds,off,other,front,back]

theorem incoming_mem {f : CNF Nat} {a h : Nat} :
    a ∈ incoming f h ↔ ∃ r ∈ f, isEntrance r = true ∧ ingress r = (a,h) := by
  constructor
  · intro used
    obtain ⟨e,he,name⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨first,last⟩ := List.mem_filter.mp he
    obtain ⟨r,hr,sign,shape⟩ := entrances_mem.mp first
    have tail : e.2 = h := beq_iff_eq.mp last
    have eq : e = (a,h) := Prod.ext name tail
    exact ⟨r,hr,sign,shape.trans eq⟩
  · rintro ⟨r,hr,sign,eq⟩
    apply List.mem_dedup.mpr
    apply List.mem_map.mpr
    exact ⟨(a,h),List.mem_filter.mpr ⟨entrances_mem.mpr ⟨r,hr,sign,eq⟩,by simp⟩,rfl⟩

theorem outgoing_mem {f : CNF Nat} {b h : Nat} :
    b ∈ outgoing f h ↔ ∃ r ∈ f, isNegative r = true ∧ touches h (endpoints r) = true ∧
      other h (endpoints r) = b := by
  constructor
  · intro used
    obtain ⟨e,seen,last⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨first,second⟩ := List.mem_filter.mp seen
    obtain ⟨r,hr,sign,eq⟩ := negatives_mem.mp first
    exact ⟨r,hr,sign,eq ▸ second,eq ▸ last⟩
  · rintro ⟨r,hr,sign,hit,eq⟩
    apply List.mem_dedup.mpr
    apply List.mem_map.mpr
    exact ⟨endpoints r,List.mem_filter.mpr ⟨negatives_mem.mpr ⟨r,hr,sign,rfl⟩,hit⟩,eq⟩

private theorem exit_values {a : Nat → Bool} {e : Arc} {h : Nat} (used : touches h e = true) :
    a e.1 = false ∨ a e.2 = false ↔ a h = false ∨ a (other h e) = false := by
  simp only [touches,Bool.or_eq_true_iff,beq_iff_eq] at used
  by_cases front : e.1 = h
  · simp [other,front]
  · have back := used.resolve_left front
    simp [other,front,back,or_comm]

private theorem one_head {xs : List Nat} {x : Nat} (small : xs.length ≤ 1) (used : x ∈ xs) :
    xs.head? = some x := by
  rcases xs with _ | ⟨a,_ | ⟨b,rest⟩⟩
  · contradiction
  · have equal := List.mem_singleton.mp used
    exact congrArg some equal.symm
  · simp at small

private theorem distinct_signs {r : Key} (hn : isNegative r = true) : isEntrance r = false := by
  have both := Bool.and_eq_true_iff.mp hn
  have left := false_of_not_true (Bool.and_eq_true_iff.mp both.1).2
  have right := false_of_not_true both.2
  simp [isEntrance,left,right]


private theorem emit_pair {f ms : CNF Nat} {a h b : Nat} (picked : selected f ms h = true)
    (first : a ∈ incoming f h) (last : b ∈ outgoing f h) : normalizedNegative (a,b) ∈ project f ms := by
  apply List.mem_dedup.mpr
  apply List.mem_filterMap.mpr
  cases inlet : smallInput f h
  · have short : smallOutput f h = true :=
      (Bool.or_eq_true_iff.mp (select_flags picked).2.2.2.2).resolve_left (by simp [inlet])
    have head := one_head (of_decide_eq_true short) last
    obtain ⟨r,hr,ent,shape⟩ := incoming_mem.mp first
    have present := (has_entrance_names ent h).mpr (Or.inr (congrArg Prod.snd shape).symm)
    refine ⟨r,hr,?_⟩
    simp [projectRow,selected_touch present picked,ent,shape,inlet,head]
  · have head := one_head (of_decide_eq_true inlet) first
    obtain ⟨r,hr,neg,hit,name⟩ := outgoing_mem.mp last
    have present : uses h r = true := by
      apply (has_negative_names neg h).mpr
      have flags := Bool.or_eq_true_iff.mp hit
      exact flags.elim (fun h => Or.inl (beq_iff_eq.mp h).symm) (fun h => Or.inr (beq_iff_eq.mp h).symm)
    have sign := distinct_signs neg
    have quiet := (negative_at_selected hr present picked sign).2.2
    have ends := named_end hit picked quiet
    refine ⟨r,hr,?_⟩
    simp [projectRow,selected_touch present picked,sign,ends,name,inlet,head]

private theorem output_entry {f ms : CNF Nat} {r : Key} (hr : r ∈ f) (touch : touched f ms r = true)
    (sign : isEntrance r = true) :
    selected f ms (ingress r).2 = true ∧ visible f ms (ingress r).1 := by
  obtain ⟨h,has,picked⟩ := touched_vertex touch
  obtain ⟨same,clean⟩ := entrance_at_selected hr has picked sign
  exact ⟨same ▸ picked,clean⟩

private theorem output_exit {f ms : CNF Nat} {r : Key} (hr : r ∈ f) (touch : touched f ms r = true)
    (sign : isEntrance r = false) :
    ∃ h, isNegative r = true ∧ selected f ms h = true ∧
      touches h (endpoints r) = true ∧ visible f ms (other h (endpoints r)) ∧
      activeEnds f ms (endpoints r) = (h,other h (endpoints r)) := by
  obtain ⟨h,haveIt,picked⟩ := touched_vertex touch
  obtain ⟨negative,member,quiet⟩ := negative_at_selected hr haveIt picked sign
  exact ⟨h,negative,picked,member,quiet,named_end member picked quiet⟩

private theorem small_untouched {f ms : CNF Nat} {r : Key} (inF : r ∈ f)
    (taken : touched f ms r = true) : r.length = 2 := by
  cases sign : isEntrance r
  · obtain ⟨_,hn,_,_,_,_⟩ := output_exit inF taken sign
    exact negative_width hn
  · exact entrance_width sign

private theorem head_in {xs : List Nat} {x : Nat} (found : xs.head? = some x) : x ∈ xs := by
  cases xs with
  | nil => simp at found
  | cons h t => simp at found; subst x; exact List.mem_cons_self

private theorem incoming_truth {f : CNF Nat} {a : Nat → Bool} {x h : Nat}
    (model : f.eval a = true) (entry : x ∈ incoming f h) : a x = false ∨ a h = true := by
  obtain ⟨r,hr,sign,shape⟩ := incoming_mem.mp entry
  have prop := (entrance_eval sign a).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
  rwa [shape] at prop

private theorem outgoing_truth {f : CNF Nat} {a : Nat → Bool} {b h : Nat}
    (model : f.eval a = true) (exitRow : b ∈ outgoing f h) : a h = false ∨ a b = false := by
  obtain ⟨r,hr,sign,hit,name⟩ := outgoing_mem.mp exitRow
  have prop := (negative_eval sign a).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
  have tail := (exit_values (a := a) hit).mp prop
  rwa [name] at tail

private theorem compose {a : Nat → Bool} {x h y : Nat}
    (enter : a x = false ∨ a h = true) (exit : a h = false ∨ a y = false) :
    a x = false ∨ a y = false := by
  rcases enter with off | on
  · exact Or.inl off
  · exact Or.inr (exit.resolve_left (by rw [on]; decide))

theorem project_forward {f ms : CNF Nat} {a : Nat → Bool} (model : f.eval a = true) :
    (project f ms).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro out seen
  obtain ⟨r,hr,step⟩ := List.mem_filterMap.mp (List.mem_dedup.mp seen)
  cases touch : touched f ms r
  · have same : r = out := by simpa [projectRow,touch] using step
    exact same ▸ (CNF.eval_eq_true_iff ..).mp model r hr
  · cases sign : isEntrance r
    · obtain ⟨h,neg,_,hit,_,ends⟩ := output_exit hr touch sign
      let b := other h (endpoints r)
      cases mode : smallInput f h
      · simp [projectRow,touch,sign,ends,mode] at step
      · cases first : (incoming f h).head? with
        | none => simp [projectRow,touch,sign,ends,mode,first] at step
        | some x =>
          have dst : normalizedNegative (x,b) = out := by
            simpa [projectRow,touch,sign,ends,mode,first,b] using step
          have outRow : b ∈ outgoing f h := outgoing_mem.mpr ⟨r,hr,neg,hit,rfl⟩
          exact dst ▸ (edge_eval _ a).mpr (compose (incoming_truth model (head_in first)) (outgoing_truth model outRow))
    · let e := ingress r
      cases mode : smallInput f e.2
      · cases last : (outgoing f e.2).head? with
        | none => simp [projectRow,touch,sign,mode,last,e] at step
        | some y =>
          have dst : normalizedNegative (e.1,y) = out := by
            simpa [projectRow,touch,sign,mode,last,e] using step
          have inRow : e.1 ∈ incoming f e.2 := incoming_mem.mpr ⟨r,hr,sign,Prod.mk.eta.symm⟩
          exact dst ▸ (edge_eval _ a).mpr (compose (incoming_truth model inRow) (outgoing_truth model (head_in last)))
      · simp [projectRow,touch,sign,mode,e] at step

private theorem clause_transport {a b : Nat → Bool} {r : Key}
    (agreement : ∀ l ∈ r,a l.1 = b l.1) (old : r.eval a = true) : r.eval b = true := by
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp old
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agreement l hl).symm.trans yes⟩

theorem project_backward {f ms : CNF Nat} {a : Nat → Bool} (model : (project f ms).eval a = true) :
    f.eval (liftModel f ms a) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  have reduced := (CNF.eval_eq_true_iff ..).mp model
  cases touch : touched f ms r
  · have intact : r ∈ project f ms :=
      List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨r,hr,by simp [projectRow,touch]⟩)
    exact clause_transport (fun l hl => (visible_value (plain_when_untouched touch l hl)).symm) (reduced r intact)
  · cases sign : isEntrance r
    · obtain ⟨h,neg,picked,hit,quiet,_⟩ := output_exit hr touch sign
      apply (negative_eval neg _).mpr
      apply (exit_values hit).mpr
      rw [visible_value quiet]
      by_cases on : liftModel f ms a h = true
      · have presences : (incoming f h).any a = true := by simpa [liftModel,picked] using on
        obtain ⟨x,enterOn,yes⟩ := List.any_eq_true.mp presences
        have outRow : other h (endpoints r) ∈ outgoing f h := outgoing_mem.mpr ⟨r,hr,neg,hit,rfl⟩
        have eq := (edge_eval _ _).mp (reduced _ (emit_pair picked enterOn outRow))
        exact Or.inr (eq.resolve_left (by change a x ≠ false; rw [yes]; decide))
      · exact Or.inl (Bool.eq_false_iff.mpr on)
    · obtain ⟨picked,quiet⟩ := output_entry hr touch sign
      apply (entrance_eval sign _).mpr
      rw [visible_value quiet]
      by_cases yes : a (ingress r).1 = true
      · apply Or.inr
        simp only [liftModel,picked,ite_true]
        apply List.any_eq_true.mpr
        exact ⟨_,incoming_mem.mpr ⟨r,hr,sign,Prod.mk.eta.symm⟩,yes⟩
      · exact Or.inl (Bool.eq_false_iff.mpr yes)

theorem project_size (f ms : CNF Nat) : (project f ms).length ≤ f.length :=
  (List.dedup_sublist _).length_le.trans (List.length_filterMap_le _ _)

private theorem normalized_width (e : Arc) : (normalizedNegative e).length = 2 := by
  unfold normalizedNegative
  split <;> rfl

private theorem project_row_origin {f ms : CNF Nat} {r : Key} (seen : r ∈ project f ms) :
    r ∈ f ∨ r.length = 2 := by
  obtain ⟨old,hr,step⟩ := List.mem_filterMap.mp (List.mem_dedup.mp seen)
  cases touchedRow : touched f ms old
  · have eq : old = r := by simpa [projectRow,touchedRow] using step
    exact Or.inl (eq ▸ hr)
  · refine Or.inr ?_
    have outcome : ∃ e, normalizedNegative e = r := by
      unfold projectRow at step
      rw [ite_eq_left touchedRow] at step
      split at step
      · dsimp only at step
        split at step
        · contradiction
        · rcases found : (outgoing f (ingress old).2).head? with _ | b
          · simp [found] at step
          · exact ⟨_,by simpa [found] using step⟩
      · dsimp only at step
        split at step
        · rcases found : (incoming f (activeEnds f ms (endpoints old)).1).head? with _ | a
          · simp [found] at step
          · exact ⟨_,by simpa [found] using step⟩
        · contradiction
    obtain ⟨e,eq⟩ := outcome
    exact eq ▸ normalized_width e

theorem project_width {f ms : CNF Nat} {bound : Nat} (two : 2 ≤ bound) :
    (∀ r ∈ project f ms,r.length ≤ bound) ↔ ∀ r ∈ f,r.length ≤ bound := by
  constructor
  · intro reduced r hr
    cases use : touched f ms r
    · apply reduced
      exact List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨r,hr,by simp [projectRow,use]⟩)
    · rw [small_untouched hr use]
      exact two
  · intro source r hr
    rcases project_row_origin hr with inside | size
    · exact source r inside
    · exact size ▸ two

theorem project_models {f ms : CNF Nat} (thin : Binary f) : ModelsOver (visible f ms) f (project f ms) :=
  ⟨thin,(project_width le_rfl).mpr thin,
    fun a h => ⟨a,project_forward h,fun _ _ => rfl⟩,
    fun a h => ⟨liftModel f ms a,project_backward h,fun _ hv => visible_value hv⟩⟩

theorem project_after_exact {f ms : CNF Nat} (thin : Binary f) (omitted : List Key) :
    AfterBoth f ms omitted ↔ After (project (retained omitted f) ms) ms omitted := by
  have narrow : Binary (retained omitted f) := fun r hr => thin r (retained_mem.mp hr).1
  exact after_agrees_on_boundary (project_models narrow) (pin_visible _ _) (mixed_visible _ _) omitted

#print axioms project_forward
#print axioms project_backward
#print axioms project_size
#print axioms project_width
#print axioms project_models
#print axioms project_after_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars
