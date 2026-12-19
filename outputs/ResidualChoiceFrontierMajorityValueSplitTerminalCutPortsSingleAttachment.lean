import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBundleNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.SingleAttachment

open SignedSharing (Form Triple Source rowHolds)

/-- Recolor a private region when both of its boundary positions already agree. -/
theorem paint_source {f : Form} {p : Ends} {c : Names} {a : Nat → Bool}
    (closed : Closed f p c) (same : a p.1 = a p.2) (kept : Source (exterior f c) a) :
    Source f (fun x => if x ∈ c then a p.1 else a x) := by
  let b := fun x => if x ∈ c then a p.1 else a x
  intro r hr
  cases hit : touches c r
  · have outside : ∀ x ∈ Pivot.rowNames r, x ∉ c := by
      intro x hx member
      have := (touches_exact ..).mpr ⟨x,hx,member⟩
      simp [hit] at this
    exact (row_congr (fun x hx => by simp [outside x hx])).mpr
      (kept r (List.mem_filter.mpr ⟨hr,by simp [hit]⟩))
  · have flat : ∀ x ∈ Pivot.rowNames r, b x = a p.1 := by
      intro x hx
      rcases closed r (List.mem_filter.mpr ⟨hr,hit⟩) x hx with privateName | left | right
      · simp [b,privateName]
      · simp [b,left]
      · simp [b,right,same]
    exact (row_congr flat).mpr (.inl rfl)

theorem exterior_exact {q : Query} {anchor : Nat} {c : Names}
    (closed : Closed q.1 (anchor,anchor) c) (lo : q.2.1 ∉ c) (hi : q.2.2 ∉ c) :
    Pinned (exterior q.1 c,q.2) ↔ Pinned q := by
  constructor
  · rintro ⟨a,model,yes,no⟩
    exact ⟨_,paint_source closed rfl model,by simpa [lo] using yes,by simpa [hi] using no⟩
  · rintro ⟨a,model,yes,no⟩
    exact ⟨a,fun r hr => model r (List.mem_filter.mp hr).1,yes,no⟩

theorem exterior_append (f : Form) (u v : Names) :
    exterior f (u ++ v) = exterior (exterior f u) v := by
  unfold exterior
  rw [List.filter_filter]
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_comm]
  simp only [Bool.not_eq_true',Bool.and_eq_true,Bool.eq_false_iff,ne_eq,touches_exact]
  constructor
  · intro outside
    exact ⟨fun ⟨x,hx,live⟩ => outside ⟨x,hx,List.mem_append_left _ live⟩,
      fun ⟨x,hx,live⟩ => outside ⟨x,hx,List.mem_append_right _ live⟩⟩
  · rintro ⟨outsideU,outsideV⟩ ⟨x,hx,live⟩
    exact (List.mem_append.mp live).elim (fun u => outsideU ⟨x,hx,u⟩) (fun v => outsideV ⟨x,hx,v⟩)

def removable (q : Query) : Names :=
  (Closure.keys q).flatMap fun x => Bundle.gathered q (x,x)

theorem removable_exact {q : Query} {v : Nat} :
    v ∈ removable q ↔ ∃ x ∈ Closure.keys q, v ∈ Bundle.gathered q (x,x) :=
  List.mem_flatMap

theorem gathered_removable {q : Query} {x : Nat} {c : Names}
    (key : x ∈ Closure.keys q) (part : c ∈ Bundle.withinPins q (x,x)) :
    c ⊆ removable q :=
  fun _ h => removable_exact.mpr ⟨x,key,Bundle.gathered_covers part h⟩

private theorem flatten_exterior_pinned (q : Query) (xs : List (Nat × Names))
    (known : ∀ xc ∈ xs, Closed q.1 (xc.1,xc.1) xc.2 ∧ q.2.1 ∉ xc.2 ∧ q.2.2 ∉ xc.2) :
    Pinned (exterior q.1 (xs.flatMap Prod.snd),q.2) ↔ Pinned q := by
  induction xs generalizing q with
  | nil =>
    have h : exterior q.1 [] = q.1 := by
      simp [exterior,touches]
    rw [List.flatMap_nil,h]
  | cons xc xs ih =>
    rw [List.flatMap_cons,exterior_append]
    obtain ⟨stop,lo,hi⟩ := known xc List.mem_cons_self
    let smaller : Query := (exterior q.1 xc.2,q.2)
    have still (z : Nat × Names) (hz : z ∈ xs) :
        Closed smaller.1 (z.1,z.1) z.2 ∧ smaller.2.1 ∉ z.2 ∧ smaller.2.2 ∉ z.2 := by
      obtain ⟨good,first,last⟩ := known z (List.mem_cons_of_mem _ hz)
      refine ⟨fun r hr => good r ?_,first,last⟩
      obtain ⟨kept,touch⟩ := List.mem_filter.mp hr
      exact List.mem_filter.mpr ⟨(List.mem_filter.mp kept).1,touch⟩
    exact (ih smaller still).trans (exterior_exact stop lo hi)

theorem remove_pinned (q : Query) : Pinned (exterior q.1 (removable q),q.2) ↔ Pinned q := by
  let xs := (Closure.keys q).map (fun x => (x,Bundle.gathered q (x,x)))
  have each (xc : Nat × Names) (active : xc ∈ xs) :
      Closed q.1 (xc.1,xc.1) xc.2 ∧ q.2.1 ∉ xc.2 ∧ q.2.2 ∉ xc.2 := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp active
    obtain ⟨_,_,lo,hi,closed⟩ := (checkRegion_exact ..).mp (Bundle.gathered_check q (x,x))
    exact ⟨closed,lo,hi⟩
  simpa only [xs,List.flatMap_map,Function.comp_def,removable] using flatten_exterior_pinned q xs each

/-- Delete all one-attachment components and syntactically true rows. -/
def reduce (q : Query) : Query := (Closure.cleaned (exterior q.1 (removable q)),q.2)

theorem reduce_pinned (q : Query) : Pinned (reduce q) ↔ Pinned q :=
  (Closure.cleaned_pinned _).trans (remove_pinned q)

theorem row_absent {q : Query} {r : Triple}
    (drop : Closure.tautology r = true ∨ ∃ x ∈ Pivot.rowNames r, x ∈ removable q) :
    r ∉ (reduce q).1 := by
  intro hr
  obtain ⟨kept,nontrivial⟩ := List.mem_filter.mp hr
  rcases drop with triv | ⟨x,hx,del⟩
  · simp [triv] at nontrivial
  · have hit := (touches_exact ..).mpr ⟨x,hx,del⟩
    have outside := (List.mem_filter.mp kept).2
    simp [hit] at outside

theorem reduce_sublist (q : Query) : (reduce q).1.Sublist q.1 :=
  (Closure.cleaned_sublist _).trans (Closure.exterior_sublist ..)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.SingleAttachment
