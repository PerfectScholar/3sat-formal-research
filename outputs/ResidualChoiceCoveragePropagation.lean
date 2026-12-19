import ResidualChoiceSupportCoverage

/-! Remove an option when fixing it leaves some row without a compatible covering option. -/
namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.Propagation

open ConflictTransversal ConflictTransversal.ClassRelaxation MaximumRepair

abbrev Entry := Mark × List Nat
abbrev Board := List Entry

def table (q : Input) (ts : Targets OptionLabel) : Board := ts.map (fun t => (t,support q t))

def coexist (a b : Mark) : Bool :=
  (a == b) || ((a.1 != b.1) && (a.2.2 != b.2.2))

def hasPartner (bs : Board) (a : Entry) (r : Nat) : Bool :=
  bs.any (fun b => b.2.contains r && coexist a.1 b.1)

def survives (n : Nat) (bs : Board) (a : Entry) : Bool := (List.range n).all (hasPartner bs a)

def step (n : Nat) (bs : Board) : Board := bs.filter (survives n bs)

def reduce (n : Nat) (bs : Board) : Board := (step n)^[bs.length] bs

def live (q : Input) : Board := reduce q.1.1.length (table q (marked q))

def mandatory (n : Nat) (bs : Board) : List Nat :=
  (List.range n).filter (fun r => !bs.any (fun b => (b.1.1 != r) && b.2.contains r))

def restricted (n : Nat) (bs : Board) (ts : Targets OptionLabel) : Bool :=
  ts.all (bs.map Prod.fst).contains && (mandatory n bs).all (ts.map Prod.fst).contains

def admissible (q : Input) (ts : Targets OptionLabel) : Bool :=
  verifyMaximum q ts && restricted q.1.1.length (live q) ts

def reducedCertificate (q : Input) (ts : Targets OptionLabel) : Bool :=
  admissible q ts && (coverage q ts == q.1.1.length)

theorem coexist_exact (a b : Mark) :
    coexist a b = true ↔ a = b ∨ (a.1 ≠ b.1 ∧ a.2.2 ≠ b.2.2) := by
  simp [coexist,Bool.or_eq_true,Bool.and_eq_true]

def Full (n : Nat) (solution : Board) : Prop :=
  ∀ r ∈ List.range n, ∃ e ∈ solution, r ∈ e.2

def Compatible (solution : Board) : Prop :=
  ∀ a ∈ solution, ∀ b ∈ solution, coexist a.1 b.1 = true

private theorem step_keeps {n : Nat} {solution bs : Board} (cover : Full n solution)
    (coherent : Compatible solution) (included : solution ⊆ bs) : solution ⊆ step n bs := by
  intro a ha
  apply List.mem_filter.mpr
  refine ⟨included ha,List.all_eq_true.mpr ?_⟩
  intro r listed
  obtain ⟨b,hb,hit⟩ := cover r listed
  apply List.any_eq_true.mpr
  exact ⟨b,included hb,by
    simpa only [Bool.and_eq_true] using And.intro (List.contains_iff_mem.mpr hit) (coherent a ha b hb)⟩


theorem step_mono (n : Nat) {a b : Board} (sub : a ⊆ b) : step n a ⊆ step n b := by
  intro e used
  obtain ⟨active,good⟩ := List.mem_filter.mp used
  refine List.mem_filter.mpr ⟨sub active,List.all_eq_true.mpr ?_⟩
  intro r listed
  obtain ⟨other,seen,check⟩ := List.any_eq_true.mp (List.all_eq_true.mp good r listed)
  exact List.any_eq_true.mpr ⟨other,sub seen,check⟩
theorem iterate_sublist (n : Nat) (bs : Board) (k : Nat) : List.Sublist ((step n)^[k] bs) bs := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact List.filter_sublist.trans ih

private theorem fixed_at {n fuel : Nat} {bs : Board} (enough : bs.length ≤ fuel) :
    step n ((step n)^[fuel] bs) = (step n)^[fuel] bs := by
  induction fuel generalizing bs with
  | zero =>
    have empty : bs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [step,empty]
  | succ fuel ih =>
    by_cases fixed : step n bs = bs
    · simpa [Function.iterate_fixed fixed] using fixed
    · have drop : (step n bs).length < bs.length := Nat.lt_of_not_ge (fun h =>
        fixed (List.filter_sublist.eq_of_length_le h))
      rw [Function.iterate_succ_apply]
      exact ih (by omega)

theorem reduce_fixed (n : Nat) (bs : Board) : step n (reduce n bs) = reduce n bs :=
  fixed_at (Nat.le_refl bs.length)


theorem reduce_greatest (n : Nat) {stable bs : Board} (inside : stable ⊆ bs)
    (fixed : step n stable = stable) : stable ⊆ reduce n bs := by
  have retains (k : Nat) : stable ⊆ (step n)^[k] bs := by
    induction k with
    | zero => exact inside
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact fixed ▸ step_mono n ih
  exact retains bs.length

private theorem full_fixed {n : Nat} {solution : Board} (cover : Full n solution)
    (coherent : Compatible solution) : step n solution = solution := by
  apply List.filter_eq_self.mpr
  intro a here
  exact (List.mem_filter.mp (step_keeps cover coherent (fun _ h => h) here)).2
private theorem table_marks (q : Input) (ts : Targets OptionLabel) :
    (table q ts).map Prod.fst = ts := by simp [table,Function.comp_def]

theorem table_compatible {q : Input} {ts : Targets OptionLabel}
    (verified : verifyTargets q ts = true) : Compatible (table q ts) := by
  obtain ⟨distinctRows,distinctColors,_⟩ := verifyTargets_exact.mp verified
  intro a ha b hb
  have atA : a.1 ∈ ts := table_marks q ts ▸ List.mem_map_of_mem ha
  have atB : b.1 ∈ ts := table_marks q ts ▸ List.mem_map_of_mem hb
  apply (coexist_exact _ _).mpr
  by_cases same : a.1 = b.1
  · exact Or.inl same
  · exact Or.inr ⟨fun h => same (List.inj_on_of_nodup_map distinctRows atA atB h),
      fun h => same (List.inj_on_of_nodup_map distinctColors atA atB h)⟩

theorem table_full {q : Input} {ts : Targets OptionLabel}
    (cover : List.range q.1.1.length ⊆ occurrences q ts) : Full q.1.1.length (table q ts) := by
  intro r hr
  obtain ⟨t,ht,used⟩ := List.mem_flatMap.mp (cover hr)
  exact ⟨(t,support q t),List.mem_map_of_mem ht,used⟩

theorem mandatory_is_matched {n : Nat} {solution bs : Board}
    (cover : Full n solution) (included : solution ⊆ bs) :
    mandatory n bs ⊆ solution.map (fun e => e.1.1) := by
  intro r used
  obtain ⟨inRange,flag⟩ := List.mem_filter.mp used
  have off : bs.any (fun b => (b.1.1 != r) && b.2.contains r) = false := by
    simpa only [Bool.not_eq_true'] using flag
  obtain ⟨b,hb,hit⟩ := cover r inRange
  refine List.mem_map.mpr ⟨b,hb,?_⟩
  by_contra other
  have check : ((b.1.1 != r) && b.2.contains r) = true := by
    simpa only [Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] using And.intro other hit
  have atOther : bs.any (fun b => (b.1.1 != r) && b.2.contains r) = true :=
    List.any_eq_true.mpr ⟨b,included hb,check⟩
  exact Bool.false_ne_true (off.symm.trans atOther)

theorem table_kept {q : Input} (shape : Shape q) {ts : Targets OptionLabel}
    (yes : Coverage.certifies q ts = true) :
    table q ts ⊆ live q := by
  have facts : verifyMaximum q ts = true ∧ coverage q ts = q.1.1.length := by
    simpa only [Coverage.certifies,Bool.and_eq_true,beq_iff_eq] using yes
  have wellFormed := verified_targets facts.1
  have cover := table_full ((localCheck_iff_range_subset q ts).mp ((coverage_exact shape wellFormed).mpr facts.2))
  have included : table q ts ⊆ table q (marked q) := by
    intro e he
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
    exact List.mem_map_of_mem ((verifyTargets_exact.mp wellFormed).2.2 t ht)
  exact reduce_greatest _ included (full_fixed cover (table_compatible wellFormed))

theorem restricted_keeps_certificates {q : Input} (shape : Shape q) {ts : Targets OptionLabel}
    (yes : Coverage.certifies q ts = true) :
    restricted q.1.1.length (live q) ts = true := by
  have facts : verifyMaximum q ts = true ∧ coverage q ts = q.1.1.length := by
    simpa only [Coverage.certifies,Bool.and_eq_true,beq_iff_eq] using yes
  have cover := table_full ((localCheck_iff_range_subset q ts).mp
    ((coverage_exact shape (verified_targets facts.1)).mpr facts.2))
  have still := table_kept shape yes
  have allKept : ts ⊆ (live q).map Prod.fst := by
    intro t ht
    exact List.mem_map.mpr ⟨(t,support q t),still (List.mem_map_of_mem ht),rfl⟩
  have forced : mandatory q.1.1.length (live q) ⊆ ts.map Prod.fst := by
    simpa only [table,List.map_map,Function.comp_def] using mandatory_is_matched cover still
  simp only [restricted,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem]
  exact ⟨fun _ h => allKept h,fun _ h => forced h⟩

theorem reducedCertificate_same {q : Input} (shape : Shape q) (ts : Targets OptionLabel) :
    reducedCertificate q ts = Coverage.certifies q ts := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · simp only [reducedCertificate,admissible,Coverage.certifies,Bool.and_eq_true]
    exact fun h => ⟨h.1.1,h.2⟩
  · intro yes
    have keeps := restricted_keeps_certificates shape yes
    simp only [reducedCertificate,admissible,Coverage.certifies,Bool.and_eq_true] at yes ⊢
    exact ⟨⟨yes.1,keeps⟩,yes.2⟩

theorem reducedCertificate_iff_exists {q : Input} (shape : Shape q) :
    HasTransversal q.1 ↔ ∃ ts, reducedCertificate q ts = true := by
  simpa only [reducedCertificate_same shape] using (Coverage.certifies_iff_exists shape)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.Coverage.Propagation
