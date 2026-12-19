import ResidualColourIntervalTile

namespace CanonicalResidual.ColourApexFold.IntervalTile

open LargeGirthPadding (fragment place)
open TwoPortProjection (Phase interior interior_member exterior exterior_member)

def closing (g : Graph) (start : Nat) (p : Ports) : Option Edge :=
  if full g start then p.1.bind fun a => p.2.map (a,·) else none

theorem closing_some {g : Graph} {start : Nat} {p : Ports} {e : Edge} (used : closing g start p = some e) :
    full g start = true ∧ p.1 = some e.1 ∧ p.2 = some e.2 := by
  unfold closing at used
  split at used
  · rename_i yes
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> simp at used
    subst e
    exact ⟨yes,rfl,rfl⟩
  · contradiction

def output (g : Graph) (start : Nat) (p : Ports) : Graph :=
  let outside := exterior g (region g start)
  PairQuotient.normalize ((closing g start p).elim outside (PairQuotient.addEdge outside))

private def endColours (paint : Nat → Fin 3) (p : Ports) : Fin 3 × Fin 3 :=
  match p with
  | (some a,some b) => (paint a,paint b)
  | (some a,none) => (paint a,paint a+1)
  | (none,some b) => (paint b+1,paint b)
  | (none,none) => (0,1)

private theorem agrees_first (paint : Nat → Fin 3) {p : Ports} {a : Nat} (first : p.1 = some a) :
    (endColours paint p).1 = paint a := by
  rcases p with ⟨x,y⟩
  change x = some a at first
  subst x
  cases y <;> rfl

private theorem agrees_last (paint : Nat → Fin 3) {p : Ports} {b : Nat} (last : p.2 = some b) :
    (endColours paint p).2 = paint b := by
  rcases p with ⟨x,y⟩
  change y = some b at last
  subst y
  cases x <;> rfl

private theorem colour_ne_successor (a : Fin 3) : a ≠ a+1 := by fin_cases a <;> decide

private theorem tile_fit {g : Graph} {start : Nat} {p : Ports} {paint : Nat → Fin 3}
    (requires : ∀ e,closing g start p = some e → paint e.1 ≠ paint e.2) :
    ∃ localPaint : Nat → Fin 3,Proper (interior fragment (0,22) (codes g start)) localPaint ∧
      localPaint 0 = (endColours paint p).1 ∧ localPaint 22 = (endColours paint p).2 := by
  apply (TwoPortProjection.phase_orbit fragment (0,22) (codes g start)
    (endColours paint p).1 (endColours paint p).2).mp
  by_cases same : (endColours paint p).1 = (endColours paint p).2
  · have absent : full g start ≠ true := by
      intro complete
      rcases p with ⟨a,b⟩
      cases a with
      | none =>
        cases b with
        | none => exact (by decide : (0 : Fin 3) ≠ 1) same
        | some v => exact (colour_ne_successor (paint v)) same.symm
      | some u =>
        cases b with
        | none => exact (colour_ne_successor (paint u)) same
        | some v =>
          exact requires (u,v) (by simp [closing,complete]) same
    have missing : ∃ j,0 < j ∧ j < 22 ∧ j ∉ codes g start := by
      by_contra no
      apply absent
      apply full_iff_codes.mpr
      intro j positive small
      by_contra missing
      exact no ⟨j,positive,small,missing⟩
    obtain ⟨j,positive,small,notLive⟩ := missing
    simpa only [same,decide_true] using LargeGirthTilePhases.same_if_missing positive small notLive
  · simpa only [same,decide_false] using LargeGirthTilePhases.different_for_every_trace (codes g start)

theorem glue_models {g : Graph} {start : Nat} {p : Ports} (valid : Valid g start p)
    (paint : Nat → Fin 3) (fit : Proper (exterior g (region g start)) paint)
    (requires : ∀ e,closing g start p = some e → paint e.1 ≠ paint e.2) :
    ∃ f : Nat → Fin 3,Proper g f ∧ ∀ x ∈ (exterior g (region g start)).1,f x = paint x := by
  obtain ⟨localPaint,localFit,first,last⟩ := tile_fit requires
  let f (x : Nat) := if x ∈ region g start then localPaint (code start p x) else paint x
  have internal {x : Nat} (used : x ∈ ends p ++ region g start) : f x = localPaint (code start p x) := by
    rcases List.mem_append.mp used with atEnd | inside
    · have hi := valid.below x atEnd
      have absent : x ∉ region g start := fun hx => (Nat.not_le_of_gt hi) (mem_region.mp hx).2.1
      have which : p.1 = some x ∨ p.2 = some x := by simpa [ends,eq_comm] using atEnd
      rw [show f x = paint x from ite_eq_right absent]
      rcases which with h | h
      · exact (agrees_first paint h).symm.trans (first.symm.trans (congrArg localPaint (code_first h).symm))
      · exact (agrees_last paint h).symm.trans (last.symm.trans (congrArg localPaint (code_last valid.unique h).symm))
    · exact ite_eq_left inside
  have internalEdge {x y : Nat} (hx : x ∈ region g start) (hy : y ∈ g.1) (edge : adjacent g x y = true) : f x ≠ f y := by
    have xAll : x ∈ ends p ++ region g start := List.mem_append_right _ hx
    have yAll : y ∈ ends p ++ region g start := List.mem_append.mpr (valid.enclosed x hx y hy edge)
    have a := code_mem_local valid xAll
    have b := code_mem_local valid yAll
    have h := (matched_link valid xAll yAll (.inl hx)).symm.trans edge
    rw [internal xAll,internal yAll]
    exact localFit _ a _ b ((induced_adjacent (g := fragment) a b).trans h)
  refine ⟨f,?_,fun _ used => ite_eq_right (exterior_member.mp used).2⟩
  intro x hx y hy edge
  by_cases xIn : x ∈ region g start
  · exact internalEdge xIn hy edge
  by_cases yIn : y ∈ region g start
  · exact (internalEdge yIn hx ((adjacent_symm g _ _).trans edge)).symm
  have a : x ∈ (exterior g (region g start)).1 := exterior_member.mpr ⟨hx,xIn⟩
  have b : y ∈ (exterior g (region g start)).1 := exterior_member.mpr ⟨hy,yIn⟩
  simpa only [f,ite_eq_right xIn,ite_eq_right yIn] using
    fit x a y b ((induced_adjacent (g := g) a b).trans edge)

private theorem private_on_edge {r : List Nat} {x y : Nat}
    (hx : x ∈ (interior fragment (0,22) r).1) (hy : y ∈ (interior fragment (0,22) r).1)
    (edge : adjacent fragment x y = true) : x ∈ r ∨ y ∈ r := by
  by_contra none
  have terminal {a : Nat} (used : a ∈ (interior fragment (0,22) r).1) (outside : a ∉ r) :
      a = 0 ∨ a = 22 := by
    rcases interior_member.mp used with left | right | internal
    · exact .inl left
    · exact .inr right
    · exact (outside internal).elim
  have first := terminal hx (fun h => none (.inl h))
  have last := terminal hy (fun h => none (.inr h))
  rcases first with rfl | rfl <;> rcases last with rfl | rfl
  · exact (by decide +kernel : adjacent fragment 0 0 ≠ true) edge
  · exact (by decide +kernel : adjacent fragment 0 22 ≠ true) edge
  · exact (by decide +kernel : adjacent fragment 22 0 ≠ true) edge
  · exact (by decide +kernel : adjacent fragment 22 22 ≠ true) edge

theorem original_respects_closing {g : Graph} {start : Nat} {p : Ports} (valid : Valid g start p)
    {paint : Nat → Fin 3} (fit : Proper g paint) {e : Edge} (used : closing g start p = some e) :
    paint e.1 ≠ paint e.2 := by
  intro same
  obtain ⟨complete,first,last⟩ := closing_some used
  let point := place e start
  let localGraph := interior fragment (0,22) (codes g start)
  have point_private (x : Nat) (hx : x ∈ codes g start) : point x ∈ region g start := by
    obtain ⟨small,positive,placed⟩ := mem_codes.mp hx
    have bound := List.mem_range.mp small
    simpa only [point,place,ite_eq_right (by omega : x ≠ 0),ite_eq_right (by omega : x ≠ 22)] using placed
  have point_live {x : Nat} (hx : x ∈ localGraph.1) : point x ∈ ends p ++ region g start := by
    rcases interior_member.mp hx with root | root | inner
    · subst x
      exact List.mem_append_left _ (by simp [point,place,ends,first])
    · subst x
      exact List.mem_append_left _ (by simp [point,place,ends,last])
    · exact List.mem_append_right _ (point_private x inner)
  have decodes {x : Nat} (hx : x ∈ localGraph.1) : code start p (point x) = x := by
    rcases interior_member.mp hx with root | root | inner
    · subst x
      exact code_first first
    · subst x
      exact code_last valid.unique last
    · obtain ⟨small,positive,_⟩ := mem_codes.mp inner
      have bound := List.mem_range.mp small
      rw [code_private valid (point_private x inner)]
      simp only [point,place,ite_eq_right (by omega : x ≠ 0),ite_eq_right (by omega : x ≠ 22)]
      omega
  have localFit : Proper localGraph (fun x => paint (point x)) := by
    intro x hx y hy edge
    have a := point_live hx
    have b := point_live hy
    have h := (induced_adjacent (g := fragment) hx hy).symm.trans edge
    have privateLink := (private_on_edge hx hy h).imp (point_private x) (point_private y)
    have agrees := matched_link valid a b privateLink
    rw [decodes hx,decodes hy] at agrees
    have present {v : Nat} (used : v ∈ ends p ++ region g start) : v ∈ g.1 :=
      (List.mem_append.mp used).elim (valid.real v) (fun inner => (mem_region.mp inner).1)
    exact fit (point x) (present a) (point y) (present b) (agrees.trans h)
  have phase := (TwoPortProjection.phase_orbit fragment (0,22) (codes g start) (paint e.1) (paint e.2)).mpr
    ⟨_,localFit,rfl,rfl⟩
  have normalized : Phase fragment (0,22) (codes g start) true := by simpa only [same,decide_true] using phase
  obtain ⟨j,positive,small,missing⟩ := LargeGirthTilePhases.same_requires_missing normalized
  exact missing (full_iff_codes.mp complete j positive small)

theorem output_exact {g : Graph} {start : Nat} {p : Ports} (valid : Valid g start p) :
    Colourable (output g start p) 3 ↔ Colourable g 3 := by
  unfold output
  rw [PairQuotient.normalize_exact]
  cases put : closing g start p with
  | none =>
    change Colourable (exterior g (region g start)) 3 ↔ Colourable g 3
    constructor
    · rintro ⟨paint,fit⟩
      obtain ⟨f,good,_⟩ := glue_models valid paint fit (by simp [put])
      exact ⟨f,good⟩
    · rintro ⟨paint,fit⟩
      exact ⟨paint,TwoPortProjection.restrict_exterior fit⟩
  | some e =>
    obtain ⟨_,first,last⟩ := closing_some put
    have endA : e.1 ∈ ends p := by simp [ends,first]
    have endB : e.2 ∈ ends p := by simp [ends,last]
    have ha : e.1 ∈ (exterior g (region g start)).1 := exterior_member.mpr
      ⟨valid.real _ endA,fun h => (Nat.not_le_of_gt (valid.below _ endA)) (mem_region.mp h).2.1⟩
    have hb : e.2 ∈ (exterior g (region g start)).1 := exterior_member.mpr
      ⟨valid.real _ endB,fun h => (Nat.not_le_of_gt (valid.below _ endB)) (mem_region.mp h).2.1⟩
    change Colourable (PairQuotient.addEdge (exterior g (region g start)) e) 3 ↔ Colourable g 3
    rw [PairQuotient.add_exact ha hb 3]
    constructor
    · rintro ⟨paint,fit,required⟩
      obtain ⟨f,good,_⟩ := glue_models valid paint fit (fun e' eq => by
        have same := Option.some.inj (put.symm.trans eq)
        subst e'
        exact required)
      exact ⟨f,good⟩
    · rintro ⟨paint,fit⟩
      exact ⟨paint,TwoPortProjection.restrict_exterior fit,original_respects_closing valid fit put⟩

theorem output_names (g : Graph) (start : Nat) (p : Ports) :
    (output g start p).1 = g.1.filter (fun x => !(region g start).contains x) := by
  unfold output
  cases closing g start p <;> rfl

theorem output_strict {g : Graph} {start : Nat} {p : Ports} (valid : Valid g start p) :
    (output g start p).1.length < g.1.length := by
  obtain ⟨x,used⟩ : ∃ x : Nat,x ∈ region g start := by
    cases h : region g start with
    | nil => exact (valid.live h).elim
    | cons x xs => exact ⟨x,List.mem_cons_self⟩
  rw [output_names]
  exact List.length_filter_lt_length_iff_exists.mpr ⟨x,(mem_region.mp used).1,by simpa using used⟩

end CanonicalResidual.ColourApexFold.IntervalTile
