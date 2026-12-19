import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsSchedule

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure

open SignedSharing (Form Triple)

def carrier (r : Region) : Names := r.1.1 :: r.1.2 :: r.2

def Separated (r s : Region) : Prop :=
  ∀ x ∈ carrier r, x ∉ carrier s

theorem separated_symm {r s : Region} (h : Separated r s) : Separated s r :=
  fun x hs hr => h x hr hs

def transfer (p : Ends) (answer : Bool) (x : Nat) : Nat :=
  if answer then x else coalesce p x

private theorem transfer_cases (p : Ends) (answer : Bool) (x : Nat) :
    transfer p answer x = x ∨
      ((x = p.1 ∨ x = p.2) ∧
      (transfer p answer x = p.1 ∨ transfer p answer x = p.2)) := by
  cases answer
  · by_cases h : x = max p.1 p.2
    · rcases Nat.le_total p.1 p.2 with order | order
      · exact .inr ⟨.inr (h.trans (max_eq_right order)),.inl (by simp [transfer,coalesce,h,min_eq_left order])⟩
      · exact .inr ⟨.inl (h.trans (max_eq_left order)),.inr (by simp [transfer,coalesce,h,min_eq_right order])⟩
    · exact .inl (by simp [transfer,coalesce,h])
  · exact .inl rfl

private theorem port_mem (r : Region) {x : Nat} (h : x = r.1.1 ∨ x = r.1.2) : x ∈ carrier r := by
  rcases h with rfl | rfl <;> simp [carrier]

private theorem inside_mem {r : Region} {x : Nat} (h : x ∈ r.2) : x ∈ carrier r :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)

theorem transfer_fixes_separated {r s : Region} (h : Separated r s) (answer : Bool)
    {x : Nat} (hs : x ∈ carrier s) : transfer r.1 answer x = x := by
  rcases transfer_cases r.1 answer x with same | ⟨p,_⟩
  · exact same
  · exact (h x (port_mem r p) hs).elim

private theorem transfer_interior {r s : Region} (h : Separated r s) (b : Bool) (x : Nat) :
    transfer r.1 b x ∈ s.2 ↔ x ∈ s.2 := by
  constructor
  · intro hit
    rcases transfer_cases r.1 b x with eq | ⟨_,p⟩
    · rwa [eq] at hit
    · exact (h _ (port_mem r p) (inside_mem hit)).elim
  · intro hit
    rw [transfer_fixes_separated h b (inside_mem hit)]
    exact hit

theorem transfer_commutes {r s : Region} (h : Separated r s) (a b : Bool) (x : Nat) :
    transfer r.1 a (transfer s.1 b x) = transfer s.1 b (transfer r.1 a x) := by
  rcases transfer_cases r.1 a x with eq | ⟨old,new⟩
  · rcases transfer_cases s.1 b x with eq2 | ⟨_,new2⟩
    · simp only [eq,eq2]
    · rw [eq,transfer_fixes_separated h a (port_mem s new2)]
  · rw [transfer_fixes_separated (separated_symm h) b (port_mem r old),
        transfer_fixes_separated (separated_symm h) b (port_mem r new)]

private theorem touches_transfer {r s : Region} (h : Separated r s) (b : Bool) (t : Triple) :
    touches s.2 (Pivot.rename (transfer r.1 b) t) = touches s.2 t := by
  apply Bool.eq_iff_iff.mpr
  rw [touches_exact,touches_exact]
  change (∃ x ∈ (Pivot.rowNames t).map (transfer r.1 b),x ∈ s.2) ↔ _
  constructor
  · rintro ⟨x,visible,inside⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp visible
    exact ⟨v,hv,(transfer_interior h b v).mp inside⟩
  · rintro ⟨x,visible,inside⟩
    exact ⟨transfer r.1 b x,List.mem_map_of_mem visible,(transfer_interior h b x).mpr inside⟩

theorem summarized_as_map (q : Query) (r : Region) (answer : Bool) :
    summarized q r.1 r.2 answer =
      ((exterior q.1 r.2).map (Pivot.rename (transfer r.1 answer)),
        transfer r.1 answer q.2.1, transfer r.1 answer q.2.2) := by
  cases answer
  · rfl
  · have ident : Pivot.rename (transfer r.1 true) = id := by
      funext x
      rcases x with ⟨a,b,c⟩
      rfl
    simp [summarized,transfer,ident]

theorem separated_body_same {q : Query} {r s : Region} (h : Separated r s)
    (safe : Closed q.1 s.1 s.2) (answer : Bool) :
    body (summarized q r.1 r.2 answer).1 s.2 = body q.1 s.2 := by
  have avoid (t : Triple) (hit : t ∈ body q.1 s.2) : touches r.2 t = false := by
    apply Bool.eq_false_iff.mpr
    intro touched
    obtain ⟨x,visible,inside⟩ := (touches_exact ..).mp touched
    have belong : x ∈ carrier s := by
      rcases safe t hit x visible with ins | p | p
      · exact inside_mem ins
      · exact port_mem s (.inl p)
      · exact port_mem s (.inr p)
    exact h x (inside_mem inside) belong
  have sameRow (t : Triple) (hit : t ∈ body q.1 s.2) : Pivot.rename (transfer r.1 answer) t = t := by
    have same (x : Nat) (inRow : x ∈ Pivot.rowNames t) : transfer r.1 answer x = x := by
      apply transfer_fixes_separated h answer
      rcases safe t hit x inRow with ins | p | p
      · exact inside_mem ins
      · exact port_mem s (.inl p)
      · exact port_mem s (.inr p)
    have hx := same t.1 (by simp [Pivot.rowNames])
    have hy := same t.2.1 (by simp [Pivot.rowNames])
    have hz := same t.2.2 (by simp [Pivot.rowNames])
    simp only [Pivot.rename,hx,hy,hz,Prod.mk.eta]
  have filters : (exterior q.1 r.2).filter (touches s.2) = body q.1 s.2 := by
    simp only [exterior,body,List.filter_filter]
    apply List.filter_congr
    intro t live
    cases ht : touches s.2 t
    · simp
    · have off := avoid t (List.mem_filter.mpr ⟨live,ht⟩)
      simp [off]
  rw [summarized_as_map]
  change ((exterior q.1 r.2).map (Pivot.rename (transfer r.1 answer))).filter (touches s.2) = _
  rw [List.filter_map]
  have commuteFilter :
      (exterior q.1 r.2).filter (touches s.2 ∘ Pivot.rename (transfer r.1 answer)) =
        (exterior q.1 r.2).filter (touches s.2) :=
    List.filter_congr (fun t _ => touches_transfer h answer t)
  rw [commuteFilter,filters]
  calc
    _ = (body q.1 s.2).map id := List.map_congr_left (fun t live => sameRow t live)
    _ = _ := by simp

theorem separated_check_same {q : Query} {r s : Region} (h : Separated r s)
    (accepted : checkRegion q s.1 s.2 = true) (answer : Bool) :
    checkRegion (summarized q r.1 r.2 answer) s.1 s.2 = true := by
  obtain ⟨a,b,u,v,safe⟩ := (checkRegion_exact ..).mp accepted
  have oldBody := separated_body_same h safe answer
  apply (checkRegion_exact ..).mpr
  refine ⟨a,b,?_,?_,?_⟩
  · rw [summarized_as_map]
    exact fun inside => u ((transfer_interior h answer q.2.1).mp inside)
  · rw [summarized_as_map]
    exact fun inside => v ((transfer_interior h answer q.2.2).mp inside)
  · intro t live
    exact safe t (oldBody ▸ live)

theorem separated_reuses_result {q : Query} {r s : Region} (h : Separated r s)
    (accepted : checkRegion q s.1 s.2 = true) (first : Bool) {second : Bool}
    (known : Branch.solve (body q.1 s.2,s.1) = some second) :
    Branch.solve (body (summarized q r.1 r.2 first).1 s.2,s.1) = some second := by
  have safe := (checkRegion_exact ..).mp accepted
  rwa [separated_body_same h safe.2.2.2.2 first]

theorem separated_summaries_commute (q : Query) {r s : Region} (h : Separated r s) (a b : Bool) :
    summarized (summarized q r.1 r.2 a) s.1 s.2 b =
      summarized (summarized q s.1 s.2 b) r.1 r.2 a := by
  have rows (q : Query) {r s : Region} (h : Separated r s) (a b : Bool) :
      (summarized (summarized q r.1 r.2 a) s.1 s.2 b).1 =
        ((exterior q.1 r.2).filter (fun t => !touches s.2 t)).map
          (fun t => Pivot.rename (transfer s.1 b) (Pivot.rename (transfer r.1 a) t)) := by
    rw [summarized_as_map (summarized q r.1 r.2 a) s b,summarized_as_map q r a]
    simp only [exterior,List.filter_map,List.map_map,Function.comp_def,touches_transfer h]
  apply Prod.ext
  · rw [rows q h a b,rows q (separated_symm h) b a]
    have filters :
        (exterior q.1 r.2).filter (fun t => !touches s.2 t) =
          (exterior q.1 s.2).filter (fun t => !touches r.2 t) := by
      simp only [exterior,List.filter_filter,Bool.and_comm]
    rw [filters]
    apply List.map_congr_left
    intro x _
    rcases x with ⟨i,j,k⟩
    simp only [Pivot.rename,transfer_commutes h]
  · rw [summarized_as_map (summarized q r.1 r.2 a) s b,
        summarized_as_map (summarized q s.1 s.2 b) r a,
        summarized_as_map q r a,summarized_as_map q s b]
    simp only [transfer_commutes h]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Closure
