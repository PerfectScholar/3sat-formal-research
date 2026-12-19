import ResidualThreePortNative

/-! A rejected phase can be paired with a phase already excluded by the retained context. -/
namespace CanonicalResidual.ThreePortRelative

open Cslib.Logic.PL
open ThreePortEdges (Ports Phase Axis Edge Table names pins view axes edges flip lower blocked denial)
open GuardedCoreProjection (Projects)

def needed (bad ignored : Table) : Table := bad.filter fun p => !ignored.contains p

def covered (need forbidden : Table) : Bool := need.all fun p => axes.any fun d => forbidden.contains (flip d p)

def useEdge (need forbidden : Table) (q : Edge) : Bool :=
  blocked forbidden q && (need.contains q.1 || need.contains (flip q.2 q.1))

def summary (e : Ports) (need forbidden : Table) : CNF Nat :=
  (edges.filter (useEdge need forbidden)).map (denial e)

def summarize (e : Ports) (bad ignored : Table) : Option (CNF Nat) :=
  let need := needed bad ignored
  let forbidden := bad ++ ignored
  if covered need forbidden then some (summary e need forbidden) else none

theorem cover_iff (need forbidden : Table) : covered need forbidden = true ↔
    ∀ p ∈ need, ∃ d, flip d p ∈ forbidden := by
  simp only [covered,List.all_eq_true,List.any_eq_true,List.contains_iff_mem]
  constructor
  · intro h p hp
    obtain ⟨d,_,near⟩ := h p hp
    exact ⟨d,near⟩
  · intro h p hp
    obtain ⟨d,near⟩ := h p hp
    exact ⟨d,ThreePortEdges.axes_complete d,near⟩

theorem covered_mono_context {bad known more : Table} (sub : known ⊆ more)
    (before : covered (needed bad known) (bad ++ known) = true) :
    covered (needed bad more) (bad ++ more) = true := by
  apply (cover_iff ..).mpr
  intro p hp
  obtain ⟨badP,on⟩ := List.mem_filter.mp hp
  have absent : p ∉ more := by simpa using on
  have was : p ∈ needed bad known := List.mem_filter.mpr ⟨badP,by simp [show p ∉ known from fun h => absent (sub h)]⟩
  obtain ⟨d,near⟩ := (cover_iff ..).mp before p was
  exact ⟨d,List.mem_append.mpr ((List.mem_append.mp near).imp_right (fun h => sub h))⟩

theorem summary_shape (e : Ports) (need forbidden : Table) : (summary e need forbidden).length ≤ 12 ∧
    ∀ r ∈ summary e need forbidden, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ names e := by
  refine ⟨by rw [summary,List.length_map,← ThreePortEdges.edge_count]; exact List.length_filter_le ..,?_⟩
  intro r hr
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hr
  obtain ⟨p,d⟩ := q
  cases d with
  | none => simp [denial,names]
  | some b => cases b <;> simp [denial,names]

theorem summary_exact {e : Ports} {bad ignored : Table}
    (ok : covered (needed bad ignored) (bad ++ ignored) = true) {a : Nat → Bool} (live : view e a ∉ ignored) :
    (summary e (needed bad ignored) (bad ++ ignored)).eval a = true ↔ view e a ∉ bad := by
  constructor
  · intro pass h
    let p := view e a
    have need : p ∈ needed bad ignored := List.mem_filter.mpr ⟨h,by simp [p,live]⟩
    obtain ⟨d,neighbor⟩ := (cover_iff ..).mp ok p need
    have rejected : p ∈ bad ++ ignored := List.mem_append.mpr (.inl h)
    let q : Edge := (lower d p,d)
    have hits : p = q.1 ∨ p = flip q.2 q.1 := by
      rcases ThreePortEdges.edge_ends p d with ⟨left,_⟩ | ⟨_,right⟩
      · exact .inl left.symm
      · exact .inr right.symm
    have used : q ∈ edges.filter (useEdge (needed bad ignored) (bad ++ ignored)) := by
      apply List.mem_filter.mpr
      refine ⟨ThreePortEdges.edge_at ..,?_⟩
      rcases ThreePortEdges.edge_ends p d with ⟨left,right⟩ | ⟨left,right⟩ <;>
        simp only [useEdge,blocked,q] <;> rw [right,left] <;> simp [rejected,neighbor,need]
    have good := (CNF.eval_eq_true_iff ..).mp pass _ (List.mem_map_of_mem used)
    rw [(ThreePortEdges.denial_false e q a).mpr hits] at good
    contradiction
  · intro clear
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    have ends := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp hq).2).1
    apply Bool.eq_true_of_ne_false
    intro no
    have member : view e a ∈ bad ++ ignored := ((ThreePortEdges.denial_false e q a).mp no).elim
      (fun eq => eq.symm ▸ List.contains_iff_mem.mp ends.1) (fun eq => eq.symm ▸ List.contains_iff_mem.mp ends.2)
    exact (List.mem_append.mp member).elim clear live

theorem summarize_exact {e : Ports} {bad ignored : Table} {s : CNF Nat}
    (found : summarize e bad ignored = some s) {a : Nat → Bool} (live : view e a ∉ ignored) :
    s.eval a = true ↔ view e a ∉ bad := by
  by_cases ok : covered (needed bad ignored) (bad ++ ignored) = true
  · simp [summarize,ok] at found
    rw [← found]
    exact summary_exact ok live
  · simp [summarize,ok] at found

theorem summarize_shape {e : Ports} {bad ignored : Table} {s : CNF Nat}
    (found : summarize e bad ignored = some s) : s.length ≤ 12 ∧
      ∀ r ∈ s, r.length ≤ 2 ∧ ∀ l ∈ r, l.1 ∈ names e := by
  by_cases ok : covered (needed bad ignored) (bad ++ ignored) = true
  · simp [summarize,ok] at found
    rw [← found]
    exact summary_shape ..
  · simp [summarize,ok] at found

theorem no_obligations {e : Ports} {bad ignored : Table} (sub : bad ⊆ ignored) :
    summarize e bad ignored = some [] := by
  have nil : needed bad ignored = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p hp
    have h := List.mem_filter.mp hp
    simp [sub h.1] at h
  simp [summarize,nil,covered,summary,useEdge]

theorem failure_no_relative_binary {e : Ports} {bad ignored : Table} (unique : (names e).Nodup)
    (failed : summarize e bad ignored = none) (g : CNF Nat) (width : ∀ r ∈ g, r.length ≤ 2) :
    ¬ ∀ a, view e a ∉ ignored → (Projects g (names e) a ↔ view e a ∉ bad) := by
  classical
  intro represents
  have failure : ¬ ∀ p ∈ needed bad ignored, ∃ d, flip d p ∈ bad ++ ignored := by
    intro all
    have passed := (cover_iff ..).mpr all
    simp [summarize,passed] at failed
  push Not at failure
  obtain ⟨p,requires,neighbors⟩ := failure
  obtain ⟨badP,notIgnored⟩ := List.mem_filter.mp requires
  have necessary : p ∉ ignored := by simpa using notIgnored
  let a (d : Axis) : Nat → Bool := CNF.applyAssignList (pins e (flip d p)) (fun _ => false)
  have sees (d : Axis) : view e (a d) = flip d p := ThreePortEdges.view_applyPins unique ..
  have model (d : Axis) : Projects g (names e) (a d) := by
    have no : view e (a d) ∉ bad ++ ignored := sees d ▸ neighbors d
    exact (represents _ (fun h => no (List.mem_append.mpr (.inr h)))).mpr (fun h => no (List.mem_append.mpr (.inl h)))
  let majority := BoundaryStates.majority
  let m := fun v => majority (a none v) (a (some false) v) (a (some true) v)
  have readout : view e m = (majority (view e (a none)).1 (view e (a (some false))).1 (view e (a (some true))).1,
      majority (view e (a none)).2.1 (view e (a (some false))).2.1 (view e (a (some true))).2.1,
      majority (view e (a none)).2.2 (view e (a (some false))).2.2 (view e (a (some true))).2.2) := rfl
  have projected : view e m = p := by
    rw [readout,sees none,sees (some false),sees (some true)]
    exact ThreePortEdges.view_majority p
  have mm : Projects g (names e) m :=
    BinaryCoreSummary.projected_majority g (names e) width _ _ _ (model _) (model _) (model _)
  exact (represents m (projected.symm ▸ necessary)).mp mm (projected.symm ▸ badP)

end CanonicalResidual.ThreePortRelative
