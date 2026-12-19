import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsDiscovery
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotPadding

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure

open SignedSharing (Form Triple Source rowHolds)

def coalesce (ports : Ends) (x : Nat) : Nat :=
  if x = max ports.1 ports.2 then min ports.1 ports.2 else x

theorem coalesce_le (ports : Ends) (x : Nat) : coalesce ports x ≤ x := by
  by_cases h : x = max ports.1 ports.2
  · rw [coalesce,ite_eq_left h,h]
    exact (min_le_left _ _).trans (le_max_left _ _)
  · rw [coalesce,ite_eq_right h]

theorem coalesce_ports (ports : Ends) : coalesce ports ports.1 = coalesce ports ports.2 := by
  rcases Nat.le_total ports.1 ports.2 with left | right
  · by_cases same : ports.1 = ports.2
    · rw [same]
    · simp [coalesce,min_eq_left left,max_eq_right left,same]
  · by_cases same : ports.2 = ports.1
    · rw [same]
    · simp [coalesce,min_eq_right right,max_eq_left right,same]

theorem coalesce_agrees {ports : Ends} {a : Nat → Bool} (eq : a ports.1 = a ports.2) (x : Nat) :
    a (coalesce ports x) = a x := by
  by_cases same : x = max ports.1 ports.2
  · rw [coalesce,ite_eq_left same,same]
    rcases Nat.le_total ports.1 ports.2 with left | right
    · simpa [min_eq_left left,max_eq_right left] using eq
    · simpa [min_eq_right right,max_eq_left right] using eq.symm
  · rw [coalesce,ite_eq_right same]

def quotient (q : Query) (ports : Ends) : Query :=
  (q.1.map (Pivot.rename (coalesce ports)),coalesce ports q.2.1,coalesce ports q.2.2)

theorem quotient_exact (q : Query) (ports : Ends) :
    Pinned (quotient q ports) ↔ ∃ a,Source q.1 a ∧ a q.2.1 = true ∧ a q.2.2 = false ∧
      a ports.1 = a ports.2 := by
  constructor
  · rintro ⟨a,works,lo,hi⟩
    refine ⟨a ∘ coalesce ports,fun r hr => ?_,lo,hi,congrArg a (coalesce_ports _)⟩
    exact works _ (List.mem_map_of_mem hr)
  · rintro ⟨a,works,lo,hi,same⟩
    refine ⟨a,fun r hr => ?_,?_,?_⟩
    · obtain ⟨r,old,rfl⟩ := List.mem_map.mp hr
      simpa only [Pivot.rename,rowHolds,Prod.fst,Prod.snd,coalesce_agrees same] using works r old
    · change a (coalesce ports q.2.1) = true
      rwa [coalesce_agrees same]
    · change a (coalesce ports q.2.2) = false
      rwa [coalesce_agrees same]

def summarized (q : Query) (ports : Ends) (inside : Names) (answer : Bool) : Query :=
  let reduced : Query := (exterior q.1 inside,q.2)
  if answer then reduced else quotient reduced ports

theorem summarized_exact (q : Query) (ports : Ends) (inside : Names) (answer : Bool) :
    Pinned (summarized q ports inside answer) ↔ Pinned (replaced q ports inside answer) := by
  cases answer
  · change Pinned (quotient (exterior q.1 inside,q.2) ports) ↔ Pinned (replaced q ports inside false)
    rw [quotient_exact]
    constructor
    · rintro ⟨a,small,lo,hi,eq⟩
      refine ⟨a,fun r hr => ?_,lo,hi⟩
      rcases List.mem_append.mp hr with old | consequence
      · exact small r old
      · have single : r = (ports.1,ports.2,ports.2) := by simpa [summary] using consequence
        subst r
        exact .inl eq
    · rintro ⟨a,model,lo,hi⟩
      have restriction : Source (exterior q.1 inside) a := fun r hr => model r (List.mem_append_left _ hr)
      have point := model (ports.1,ports.2,ports.2) (List.mem_append_right _ (by simp [summary]))
      exact ⟨a,restriction,lo,hi,point.elim id id⟩
  · simp [summarized,replaced,summary]

theorem summarized_pinned {q : Query} {ports : Ends} {inside : Names} {answer : Bool}
    (safe : checkRegion q ports inside = true) (res : Branch.solve (body q.1 inside,ports) = some answer) :
    Pinned (summarized q ports inside answer) ↔ Pinned q := by
  obtain ⟨l,r,s,t,closed⟩ := (checkRegion_exact ..).mp safe
  exact (summarized_exact ..).trans (replace_pinned l r s t closed res)

theorem exterior_sublist (f : Form) (inside : Names) : (exterior f inside).Sublist f :=
  List.filter_sublist

theorem exterior_shrinks {f : Form} {inside : Names} (hit : body f inside ≠ []) :
    (exterior f inside).length < f.length := by
  obtain ⟨r,live⟩ := List.exists_mem_of_ne_nil _ hit
  obtain ⟨source,seen⟩ := List.mem_filter.mp live
  unfold exterior
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨r,source,by simp [seen]⟩

theorem summarized_length {q : Query} {ports : Ends} {inside : Names} {answer : Bool}
    (hit : body q.1 inside ≠ []) : (summarized q ports inside answer).1.length < q.1.length := by
  have hr := exterior_shrinks hit
  cases answer <;> simpa only [summarized,quotient,Bool.false_eq_true,ite_false,ite_true,List.length_map] using hr

def tautology (r : Triple) : Bool := r.1 == r.2.1 || r.1 == r.2.2

def cleaned (f : Form) : Form := f.filter fun r => !tautology r

theorem cleaned_sublist (f : Form) : (cleaned f).Sublist f := List.filter_sublist

theorem cleaned_source (f : Form) (a : Nat → Bool) : Source (cleaned f) a ↔ Source f a := by
  constructor
  · intro sub r live
    cases valid : tautology r
    · exact sub r (List.mem_filter.mpr ⟨live,by simp [valid]⟩)
    · have casesRow : r.1 = r.2.1 ∨ r.1 = r.2.2 := by
        simpa only [tautology,Bool.or_eq_true,beq_iff_eq] using valid
      exact casesRow.imp (congrArg a) (congrArg a)
  · intro all r hr
    exact all r ((cleaned_sublist f).subset hr)

theorem cleaned_pinned (q : Query) : Pinned (cleaned q.1,q.2) ↔ Pinned q := by
  constructor <;> rintro ⟨a,works,lo,hi⟩
  · exact ⟨a,(cleaned_source ..).mp works,lo,hi⟩
  · exact ⟨a,(cleaned_source ..).mpr works,lo,hi⟩

def equalityRow (r : Triple) : Bool := r.2.1 == r.2.2

def withoutRow (f : Form) (r : Triple) : Form := f.filter fun t => t != r

theorem withoutRow_sublist (f : Form) (r : Triple) : (withoutRow f r).Sublist f := List.filter_sublist

theorem withoutRow_pulls {f : Form} {r : Triple} {a : Nat → Bool} (live : r ∈ f)
    (unit : equalityRow r = true) :
    Source f a ↔ Source (withoutRow f r) a ∧ a r.1 = a r.2.1 := by
  have twins : r.2.1 = r.2.2 := beq_iff_eq.mp unit
  have condition : rowHolds r a ↔ a r.1 = a r.2.1 := by rw [rowHolds,← twins,or_self]
  constructor
  · intro all
    exact ⟨fun s hs => all s ((withoutRow_sublist f r).subset hs),(condition.mp (all r live))⟩
  · rintro ⟨kept,eq⟩ s hs
    by_cases same : s = r
    · subst s
      exact condition.mpr eq
    · exact kept s (List.mem_filter.mpr ⟨hs,bne_iff_ne.mpr same⟩)

def cleanStep (q : Query) : Option Query :=
  let f := cleaned q.1
  match f.find? equalityRow with
  | some r => some (quotient (withoutRow f r,q.2) (r.1,r.2.1))
  | none => if f.length < q.1.length then some (f,q.2) else none

theorem cleanStep_pinned {q out : Query} (result : cleanStep q = some out) : Pinned out ↔ Pinned q := by
  cases found : (cleaned q.1).find? equalityRow with
  | none =>
    by_cases shorter : (cleaned q.1).length < q.1.length
    · have eq : (cleaned q.1,q.2) = out := by simpa [cleanStep,found,shorter] using result
      rw [← eq,cleaned_pinned]
    · simp [cleanStep,found,shorter] at result
  | some r =>
    have eq : quotient (withoutRow (cleaned q.1) r,q.2) (r.1,r.2.1) = out := by
      simpa [cleanStep,found] using result
    have live := List.mem_of_find?_eq_some found
    have unit := List.find?_some (p := equalityRow) found
    rw [← eq,quotient_exact,← cleaned_pinned q]
    constructor
    · rintro ⟨a,localModel,lo,hi,join⟩
      exact ⟨a,(withoutRow_pulls live unit).mpr ⟨localModel,join⟩,lo,hi⟩
    · rintro ⟨a,model,lo,hi⟩
      obtain ⟨localModel,join⟩ := (withoutRow_pulls live unit).mp model
      exact ⟨a,localModel,lo,hi,join⟩

theorem cleanStep_shrinks {q out : Query} (result : cleanStep q = some out) :
    out.1.length < q.1.length := by
  cases found : (cleaned q.1).find? equalityRow with
  | none =>
    by_cases shorter : (cleaned q.1).length < q.1.length
    · have eq : (cleaned q.1,q.2) = out := by simpa [cleanStep,found,shorter] using result
      exact eq ▸ shorter
    · simp [cleanStep,found,shorter] at result
  | some r =>
    have eq : quotient (withoutRow (cleaned q.1) r,q.2) (r.1,r.2.1) = out := by
      simpa [cleanStep,found] using result
    have live := List.mem_of_find?_eq_some found
    have strict : (withoutRow (cleaned q.1) r).length < (cleaned q.1).length := by
      unfold withoutRow
      exact List.length_filter_lt_length_iff_exists.mpr ⟨r,live,by simp⟩
    rw [← eq]
    change ((withoutRow (cleaned q.1) r).map _).length < q.1.length
    rw [List.length_map]
    exact strict.trans_le (cleaned_sublist q.1).length_le

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure
