import ResidualChoiceFrontierRowEliminateNative

/-! Eliminate a three-valued name with local clauses, one incident factor per excluded value. -/
namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.LocalWitness

open SemanticScope (overwrite bucket outside mem_bucket mem_outside)
open BlockSummary (agrees)

abbrev Triple := Table × Table × Table

def triples (ts : Network) : List Triple :=
  ts.flatMap fun a => ts.flatMap fun b => ts.map fun c => (a,b,c)

theorem mem_triples {ts : Network} {q : Triple} :
    q ∈ triples ts ↔ q.1 ∈ ts ∧ q.2.1 ∈ ts ∧ q.2.2 ∈ ts := by
  obtain ⟨a,b,c⟩ := q
  simp [triples,List.mem_flatMap,List.mem_map]
  aesop

theorem triples_count (ts : Network) : (triples ts).length = ts.length^3 := by
  have count (n : Nat) (xs : Network) : (xs.map (fun _ => n)).sum = xs.length*n := by simp
  simp only [triples,List.length_flatMap,List.length_map,count]
  simp [pow_succ,Nat.mul_assoc]

def picked (q : Triple) : Network := [q.1,q.2.1,q.2.2]

def visible (v : Nat) (q : Triple) : List Nat :=
  (names (picked q)).filter (· != v)

theorem mem_visible {v u : Nat} {q : Triple} :
    u ∈ visible v q ↔ u ∈ names (picked q) ∧ u ≠ v := by
  simp [visible]

def test (v : Nat) (q : Triple) (a : Assignment) : Bool :=
  eval q.1 (overwrite a v none) ||
    (eval q.2.1 (overwrite a v (some false)) || eval q.2.2 (overwrite a v (some true)))

private theorem test_congr {v : Nat} {q : Triple} {a b : Assignment}
    (same : agrees (visible v q) a b) : test v q a = test v q b := by
  have eq (t : Table) (ht : t ∈ picked q) (x : Value) :
      eval t (overwrite a v x) = eval t (overwrite b v x) := by
    apply eval_congr
    intro u hu
    by_cases self : u = v
    · simp [overwrite,self]
    · have slot := mem_visible.mpr ⟨mem_names.mpr ⟨t,ht,hu⟩,self⟩
      simpa [overwrite,self] using same u slot
  unfold test
  rw [eq q.1 (by simp [picked]),eq q.2.1 (by simp [picked]),eq q.2.2 (by simp [picked])]

def localTable (carry v : Nat) (q : Triple) : Table :=
  let ns := visible v q
  (ns,(samples carry ns).filter fun w => test v q (read ns w))

theorem localTable_exact {carry v : Nat} {q : Triple} (fits : (visible v q).length ≤ carry) (a : Assignment) :
    eval (localTable carry v q) a = test v q a := by
  have same : test v q (read (visible v q) ((visible v q).map a)) = test v q a :=
    test_congr (fun _ hv => read_map hv)
  apply Bool.eq_iff_iff.mpr
  change ((samples carry (visible v q)).filter (fun w => test v q (read (visible v q) w))).contains
    ((visible v q).map a) = true ↔ _
  rw [List.contains_iff_mem,List.mem_filter,same]
  exact and_iff_right (samples_include fits a)

theorem all_tests_iff (v : Nat) (ts : Network) (a : Assignment) :
    (∀ q ∈ triples ts,test v q a = true) ↔ ∃ x : Value,Holds ts (overwrite a v x) := by
  constructor
  · intro all
    by_contra no
    have excluded (x : Value) : ∃ t ∈ ts,eval t (overwrite a v x) = false := by
      by_contra noneFound
      apply no
      refine ⟨x,?_⟩
      intro t ht
      cases check : eval t (overwrite a v x)
      · exact (noneFound ⟨t,ht,check⟩).elim
      · rfl
    obtain ⟨u,hu,one⟩ := excluded none
    obtain ⟨w,hw,two⟩ := excluded (some false)
    obtain ⟨z,hz,three⟩ := excluded (some true)
    have tested := all (u,w,z) (mem_triples.mpr ⟨hu,hw,hz⟩)
    simp [test,one,two,three] at tested
  · rintro ⟨x,sat⟩ q hq
    obtain ⟨hu,hw,hz⟩ := mem_triples.mp hq
    cases x with
    | none => simp [test,sat q.1 hu]
    | some b =>
      cases b
      · simp [test,sat q.2.1 hw]
      · simp [test,sat q.2.2 hz]

def emitted (carry v : Nat) (ts : Network) : Network :=
  (triples (bucket ts v)).map (localTable carry v)

theorem emitted_exact {carry v : Nat} {ts : Network}
    (small : ∀ q ∈ triples (bucket ts v),(visible v q).length ≤ carry) (a : Assignment) :
    Holds (emitted carry v ts) a ↔ ∃ x : Value,Holds (bucket ts v) (overwrite a v x) := by
  rw [← all_tests_iff]
  constructor
  · intro valid q hq
    exact (localTable_exact (small q hq) a).symm.trans (valid _ (List.mem_map_of_mem hq))
  · intro valid t ht
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ht
    exact (localTable_exact (small q hq) a).trans (valid q hq)

def fits (carry v : Nat) (qs : List Triple) : Bool :=
  qs.all fun q => decide ((visible v q).length ≤ carry)

def tryAt (carry : Nat) (ts : Network) (v : Nat) : Option Network :=
  let focus := bucket ts v
  if !focus.isEmpty && fits carry v (triples focus) then
    some ((emitted carry v ts ++ outside ts v).dedup)
  else none

theorem tryAt_info {carry : Nat} {ts out : Network} {v : Nat} (hit : tryAt carry ts v = some out) :
    (bucket ts v).isEmpty = false ∧
      (∀ q ∈ triples (bucket ts v),(visible v q).length ≤ carry) ∧
      out = (emitted carry v ts ++ outside ts v).dedup := by
  change (if ! (bucket ts v).isEmpty && fits carry v (triples (bucket ts v)) then
    some ((emitted carry v ts ++ outside ts v).dedup) else none) = some out at hit
  split at hit
  · rename_i yes
    have ⟨part,counts⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨by simpa using part,fun q h => of_decide_eq_true (List.all_eq_true.mp counts q h),
      (Option.some.inj hit).symm⟩
  · contradiction

theorem tryAt_exact {carry : Nat} {ts out : Network} {v : Nat} (hit : tryAt carry ts v = some out) :
    Sat out ↔ Sat ts := by
  obtain ⟨_,small,rfl⟩ := tryAt_info hit
  constructor
  · rintro ⟨a,valid⟩
    obtain ⟨x,inside⟩ := (emitted_exact small a).mp
      (fun t ht => valid t (List.mem_dedup.mpr (List.mem_append_left _ ht)))
    refine ⟨overwrite a v x,?_⟩
    intro t ht
    by_cases used : v ∈ t.1
    · exact inside t (mem_bucket.mpr ⟨ht,used⟩)
    · have before := valid t (List.mem_dedup.mpr (List.mem_append_right _ (mem_outside.mpr ⟨ht,used⟩)))
      exact (eval_congr (fun u hu => by
        have different : u ≠ v := fun eq => used (eq ▸ hu)
        simp [overwrite,different])).trans before
  · rintro ⟨a,valid⟩
    have unchanged : overwrite a v (a v) = a := by
      funext u
      by_cases self : u = v <;> simp [overwrite,self]
    have tested := (emitted_exact small a).mpr
      ⟨a v,fun t ht => unchanged.symm ▸ valid t (mem_bucket.mp ht).1⟩
    refine ⟨a,?_⟩
    intro t ht
    rcases List.mem_append.mp (List.mem_dedup.mp ht) with generated | unchangedTable
    · exact tested t generated
    · exact valid t (mem_outside.mp unchangedTable).1

theorem names_from_triple {ts : Network} {v : Nat} {q : Triple}
    (inside : q ∈ triples (bucket ts v)) : names (picked q) ⊆ names ts := by
  obtain ⟨a,b,c⟩ := mem_triples.mp inside
  intro u hu
  obtain ⟨t,atT,field⟩ := mem_names.mp hu
  have chosen : t ∈ bucket ts v := by
    simp only [picked,List.mem_cons,List.not_mem_nil,or_false] at atT
    rcases atT with rfl | rfl | rfl <;> assumption
  exact mem_names.mpr ⟨t,(mem_bucket.mp chosen).1,field⟩

theorem tryAt_names {carry : Nat} {ts out : Network} {v : Nat} (hit : tryAt carry ts v = some out) :
    names out ⊆ names ts ∧ v ∉ names out ∧ (names out).length < (names ts).length := by
  obtain ⟨part,_,rfl⟩ := tryAt_info hit
  let result := (emitted carry v ts ++ outside ts v).dedup
  have gone (u : Nat) (hu : u ∈ names result) : u ∈ names ts ∧ u ≠ v := by
    obtain ⟨t,ht,field⟩ := mem_names.mp hu
    rcases List.mem_append.mp (List.mem_dedup.mp ht) with generated | unchanged
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp generated
      obtain ⟨seen,other⟩ := mem_visible.mp field
      exact ⟨names_from_triple hq seen,other⟩
    · have outsideT := mem_outside.mp unchanged
      exact ⟨mem_names.mpr ⟨t,outsideT.1,field⟩,fun eq => outsideT.2 (eq ▸ field)⟩
  obtain ⟨t,member⟩ := List.isEmpty_eq_false_iff_exists_mem.mp part
  have once : v ∈ names ts := mem_names.mpr ⟨t,(mem_bucket.mp member).1,(mem_bucket.mp member).2⟩
  have absent : v ∉ names result := fun h => (gone _ h).2 rfl
  have extra : v :: names result ⊆ names ts := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | later
    · exact once
    · exact (gone u later).1
  have larger := (List.nodup_cons.mpr ⟨absent,List.nodup_dedup _⟩).length_le_of_subset extra
  exact ⟨fun _ h => (gone _ h).1,absent,by simpa using larger⟩

theorem visible_of_rank {r v : Nat} {ts : Network} {q : Triple}
    (rank : ∀ t ∈ ts,t.1.length ≤ r+1) (used : q ∈ triples (bucket ts v)) :
    (visible v q).length ≤ 3*r := by
  obtain ⟨a,b,c⟩ := mem_triples.mp used
  let keep (t : Table) := t.1.filter (· != v)
  have short (t : Table) (seen : t ∈ bucket ts v) : (keep t).length ≤ r := by
    have within := rank t (mem_bucket.mp seen).1
    have less : (keep t).length < t.1.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨v,(mem_bucket.mp seen).2,by simp⟩
    omega
  have subset : visible v q ⊆ keep q.1 ++ keep q.2.1 ++ keep q.2.2 := by
    intro w hw
    obtain ⟨t,selected,inTable⟩ := mem_names.mp (mem_visible.mp hw).1
    have other := (mem_visible.mp hw).2
    have kept : w ∈ keep t := List.mem_filter.mpr ⟨inTable,by simp [other]⟩
    simp only [picked,List.mem_cons,List.not_mem_nil,or_false] at selected
    rcases selected with rfl | rfl | rfl
    · exact List.mem_append_left _ (List.mem_append_left _ kept)
    · exact List.mem_append_left _ (List.mem_append_right _ kept)
    · exact List.mem_append_right _ kept
  have unique : (visible v q).Nodup := (List.nodup_dedup _).filter _
  have sum := unique.length_le_of_subset subset
  simp only [List.length_append] at sum
  have first := short q.1 a
  have second := short q.2.1 b
  have third := short q.2.2 c
  omega

theorem step_exists_of_rank {r v : Nat} {ts : Network}
    (rank : ∀ t ∈ ts,t.1.length ≤ r+1) (used : v ∈ names ts) :
    ∃ out,tryAt (3*r) ts v = some out := by
  obtain ⟨t,ht,seen⟩ := mem_names.mp used
  have present : (bucket ts v).isEmpty = false :=
    List.isEmpty_eq_false_iff_exists_mem.mpr ⟨t,mem_bucket.mpr ⟨ht,seen⟩⟩
  have bound : fits (3*r) v (triples (bucket ts v)) = true :=
    List.all_eq_true.mpr fun _ h => decide_eq_true (visible_of_rank rank h)
  exact ⟨(emitted (3*r) v ts ++ outside ts v).dedup,by simp [tryAt,present,bound]⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.LocalWitness
