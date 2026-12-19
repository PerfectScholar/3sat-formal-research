import ResidualChoiceFrontierMajorityMissingPrefix

/-! Recognize coordinatewise majority on explicit tables of unrestricted arity. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Wide

theorem stored_eval (t : Table) (a : Assignment) :
    eval t a = true ↔ t.1.map a ∈ RowProjection.rows t :=
  ⟨RowProjection.rows_include,fun h => List.contains_iff_mem.mpr (RowProjection.mem_rows.mp h).1⟩

theorem stored_length {t : Table} {w : Word} (h : w ∈ RowProjection.rows t) : w.length = t.1.length := by
  have align := (RowProjection.mem_rows.mp h).2
  have len : (RowProjection.draw t.1 w t.1).length = t.1.length := List.length_map _
  rwa [align] at len

theorem pair_models {t : Table} {a : Assignment} (yes : eval t a = true) : Holds (pairs t) a := by
  intro u hu
  obtain ⟨sub,_,ns,rfl⟩ := pair_properties hu
  exact (RowProjection.project_exact sub a).mpr ⟨a,fun _ _ => rfl,yes⟩

def query (t : Table) (w : Word) : Network := pins t.1 w ++ pairs t

theorem query_exact {t : Table} {w : Word} (small : w.length ≤ t.1.length) (a : Assignment) :
    Holds (query t w) a ↔ (t.1.map a).take w.length = w ∧ Holds (pairs t) a := by
  constructor
  · intro h
    exact ⟨(pins_exact small a).mp (fun q hq => h q (List.mem_append_left _ hq)),
      fun q hq => h q (List.mem_append_right _ hq)⟩
  · rintro ⟨matched,models⟩ q hq
    rcases List.mem_append.mp hq with inPins | inPairs
    · exact (pins_exact small a).mpr matched q inPins
    · exact models q inPairs

theorem query_closed {op : Operations} {t : Table} {w : Word} (h : ∀ q ∈ pairs t,TableClosedBy op q) :
    ∀ q ∈ query t w,TableClosedBy op q := by
  intro q hq
  exact (List.mem_append.mp hq).elim (pins_closed op q) (h q)

theorem missing_query_exact (t : Table) :
    (∃ w ∈ missing (RowProjection.rows t) t.1.length,Sat (query t w)) ↔
      ∃ a,Holds (pairs t) a ∧ eval t a = false := by
  constructor
  · rintro ⟨w,listed,a,model⟩
    have ⟨same,allowed⟩ := (query_exact (missing_length_le listed) a).mp model
    refine ⟨a,allowed,Bool.eq_false_iff.mpr (fun accepts => ?_)⟩
    exact missing_absent listed ⟨_,(stored_eval t a).mp accepts,same⟩
  · rintro ⟨a,allowed,denied⟩
    have absent : t.1.map a ∉ RowProjection.rows t := fun h => by
      have yes := (stored_eval t a).mpr h
      rw [denied] at yes
      contradiction
    obtain ⟨w,h,agrees⟩ := missing_covers (fun r hr => (stored_length hr).trans (List.length_map _).symm) absent
    have listed : w ∈ missing (RowProjection.rows t) t.1.length := by simpa using h
    exact ⟨w,listed,a,(query_exact (missing_length_le listed) a).mpr ⟨agrees,allowed⟩⟩

def satisfiableBySweep (ts : Network) : Bool := BlockSummary.check (sweep ts) [] []

def noExtra (t : Table) : Bool :=
  let base := pairs t
  (missing (RowProjection.rows t) t.1.length).all fun w =>
    !satisfiableBySweep (pins t.1 w ++ base)

theorem noExtra_exact {op : Operations} {t : Table} (h : ∀ q ∈ pairs t,TableClosedBy op q) :
    noExtra t = true ↔ ∀ a,Holds (pairs t) a ↔ eval t a = true := by
  have localExact (w : Word) : satisfiableBySweep (query t w) = true ↔ Sat (query t w) :=
    finish_exact_by (query_closed (w := w) h)
  have summary :
      noExtra t = true ↔ ¬ ∃ w ∈ missing (RowProjection.rows t) t.1.length,Sat (query t w) := by
    change (List.all _ fun w => !satisfiableBySweep (query t w)) = true ↔ _
    simp only [List.all_eq_true]
    constructor
    · intro safe
      rintro ⟨w,hw,sat⟩
      have yes := (localExact w).mpr sat
      have no := safe w hw
      simp [yes] at no
    · intro safe w hw
      have no := Bool.eq_false_iff.mpr (fun yes => safe ⟨w,hw,(localExact w).mp yes⟩)
      simp [no]
  rw [summary,missing_query_exact]
  constructor
  · intro safe a
    refine ⟨fun yes => ?_,pair_models⟩
    exact Bool.eq_true_of_not_eq_false (fun no => safe ⟨a,yes,no⟩)
  · intro exactOn
    rintro ⟨a,yes,no⟩
    have h := (exactOn a).mp yes
    rw [no] at h
    contradiction

def pairNetwork (ts : Network) : Network := ts.flatMap pairs

theorem pairNetwork_rank (ts : Network) : ∀ q ∈ pairNetwork ts,q.1.length ≤ 2 := by
  intro q hq
  obtain ⟨t,_,hq'⟩ := List.mem_flatMap.mp hq
  exact (pair_properties hq').2.1

def recognizes (ts : Network) : Bool := Ordered.recognizes (pairNetwork ts) && ts.all noExtra

theorem recognizes_exact (ts : Network) :
    recognizes ts = true ↔ ∃ op : Operations,∀ t ∈ ts,TableClosedBy op t := by
  simp only [recognizes,Bool.and_eq_true_iff,List.all_eq_true,Ordered.recognizes_exact (pairNetwork_rank ts)]
  constructor
  · rintro ⟨⟨op,closed⟩,checked⟩
    refine ⟨op,fun t ht => ?_⟩
    have localPairs (q : Table) (used : q ∈ pairs t) : TableClosedBy op q :=
      closed q (List.mem_flatMap.mpr ⟨t,ht,used⟩)
    have same := (noExtra_exact localPairs).mp (checked t ht)
    intro a b c ha hb hc
    exact (same _).mp (holds_closed_by localPairs a b c ((same a).mpr ha)
      ((same b).mpr hb) ((same c).mpr hc))
  · rintro ⟨op,closed⟩
    refine ⟨⟨op,?_⟩,?_⟩
    · intro q hq
      obtain ⟨t,ht,hq'⟩ := List.mem_flatMap.mp hq
      exact pairs_closed_by (closed t ht) hq'
    · intro t ht
      exact (noExtra_exact (fun q hq => pairs_closed_by (closed t ht) hq)).mpr
        (pairs_exact_by (closed t ht))

def decideWide (ts : Network) : Option Bool :=
  if recognizes ts then some (satisfiableBySweep ts) else none

theorem decideWide_total (ts : Network) :
    (∃ b,decideWide ts = some b) ↔ ∃ op : Operations,∀ t ∈ ts,TableClosedBy op t := by
  rw [← recognizes_exact]
  cases h : recognizes ts <;> simp [decideWide,h]

theorem decideWide_exact {ts : Network} {b : Bool} (hit : decideWide ts = some b) :
    b = true ↔ Sat ts := by
  have accepted := (recognizes_exact ts).mpr ((decideWide_total ts).mp ⟨b,hit⟩)
  have eq : satisfiableBySweep ts = b := by simpa [decideWide,accepted] using hit
  obtain ⟨op,closed⟩ := (recognizes_exact ts).mp accepted
  rw [← eq]
  exact finish_exact_by closed

theorem decideWide_eq_binary {ts : Network} (rank : ∀ t ∈ ts,t.1.length ≤ 2) :
    decideWide ts = Ordered.decideOrdered ts := by
  have guard : recognizes ts = Ordered.recognizes ts :=
    Bool.eq_iff_iff.mpr ((recognizes_exact ts).trans (Ordered.recognizes_exact rank).symm)
  have small : (ts.all fun t => decide (t.1.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun t ht => decide_eq_true (rank t ht))
  simp [decideWide,Ordered.decideOrdered,satisfiableBySweep,guard,small]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.Wide
