import ResidualPhaseK33WidthBarrier

namespace CanonicalResidual.ProjectionWidth.K33Parity

open Cslib.Logic.PL
open ProductZone (Entry)
open ProductPlan (Table)

private abbrev Line := Clause Nat × Option (Nat × Nat × Nat)

private def permits (e : Entry) (f earlier : CNF Nat) (step : Line) : Bool :=
  match step.2 with
  | none => decide (step.1 ∈ f)
  | some (i,j,v) =>
    if v ∈ e.1 then
      match earlier[i]?, earlier[j]? with
      | some p,some q => ProductPlan.subsetCheck p ((v,false)::step.1) &&
          ProductPlan.subsetCheck q ((v,true)::step.1)
      | _,_ => false
    else false

private def check (e : Entry) (f : CNF Nat) (earlier : CNF Nat) : List Line → Bool
  | [] => true
  | step::rest => decide (step.1.length ≤ 5) && permits e f earlier step &&
      check e f (earlier ++ [step.1]) rest

private theorem permitted_derivation {e : Entry} {f earlier : CNF Nat} {u : List Key} {ts : Table}
    {step : Line} (valid : permits e f earlier step = true) (live : (e,step.1) ∈ u)
    (source : ∀ r ∈ f, ((e,r),some true) ∈ ts)
    (previous : ∀ r ∈ earlier, ProductAlphabet.Derives u ts (e,r)) :
    ProductAlphabet.Derives u ts (e,step.1) := by
  rcases step with ⟨r,link⟩
  cases link with
  | none =>
    have hr : r ∈ f := of_decide_eq_true valid
    apply ProductAlphabet.Derives.initial
    exact List.mem_filter.mpr ⟨live,List.any_eq_true.mpr ⟨_,source r hr,by
      simp [ProductPlan.coversYes,(ProductPlan.subsetCheck_exact _ _).mpr (fun _ h => h)]⟩⟩
  | some h =>
    rcases h with ⟨i,j,v⟩
    by_cases pivot : v ∈ e.1
    · simp only [permits,pivot,ite_true] at valid
      cases hp : earlier[i]? with
      | none => simp [hp] at valid
      | some p =>
        cases hq : earlier[j]? with
        | none => simp [hp,hq] at valid
        | some q =>
          simp only [hp,hq] at valid
          obtain ⟨lo,hi⟩ := Bool.and_eq_true_iff.mp valid
          exact ProductAlphabet.Derives.resolve (p₀ := (e,p)) (p₁ := (e,q)) live pivot
            (by simp [ProductResolution.subsumes,lo]) (by simp [ProductResolution.subsumes,hi])
            (previous p (List.mem_of_getElem? hp)) (previous q (List.mem_of_getElem? hq))
    · simp [permits,pivot] at valid

private theorem replay {e : Entry} {f earlier : CNF Nat} {u : List Key} {ts : Table} {lines : List Line}
    (passes : check e f earlier lines = true) (available : ∀ s ∈ lines, (e,s.1) ∈ u)
    (source : ∀ r ∈ f, ((e,r),some true) ∈ ts)
    (previous : ∀ r ∈ earlier, ProductAlphabet.Derives u ts (e,r)) :
    ∀ s ∈ lines, s.1.length ≤ 5 ∧ ProductAlphabet.Derives u ts (e,s.1) := by
  induction lines generalizing earlier with
  | nil => simp
  | cons step rest ih =>
    obtain ⟨checked,passRest⟩ := Bool.and_eq_true_iff.mp passes
    obtain ⟨width,allowed⟩ := Bool.and_eq_true_iff.mp checked
    have next := permitted_derivation allowed (available step List.mem_cons_self) source previous
    intro s hs
    rcases List.mem_cons.mp hs with rfl | later
    · exact ⟨of_decide_eq_true width,next⟩
    · apply ih passRest (fun t ht => available t (List.mem_cons_of_mem _ ht)) _ s later
      intro r hr
      rcases List.mem_append.mp hr with earlier | last
      · exact previous r earlier
      · cases List.mem_singleton.mp last
        exact next

private def certificate : List Line :=
  [
    ([(6,false),(7,false),(8,false)],none),
    ([(2,false),(5,false),(8,false)],none),
    ([(0,false),(1,false),(2,true)],none),
    ([(0,true),(3,false),(6,true)],none),
    ([(1,false),(2,true),(3,false),(6,true)],some (2,3,0)),
    ([(3,false),(4,false),(5,false)],none),
    ([(1,true),(4,true),(7,false)],none),
    ([(1,true),(3,false),(5,false),(7,false)],some (5,6,4)),
    ([(2,true),(3,false),(5,false),(6,true),(7,false)],some (4,7,1)),
    ([(1,false),(4,false),(7,false)],none),
    ([(3,true),(4,true),(5,false)],none),
    ([(1,false),(3,true),(5,false),(7,false)],some (9,10,4)),
    ([(0,false),(3,true),(6,true)],none),
    ([(0,true),(1,true),(2,true)],none),
    ([(1,true),(2,true),(3,true),(6,true)],some (12,13,0)),
    ([(2,true),(3,true),(5,false),(6,true),(7,false)],some (11,14,1)),
    ([(2,true),(5,false),(6,true),(7,false)],some (8,15,3)),
    ([(5,false),(6,true),(7,false),(8,false)],some (1,16,2)),
    ([(3,false),(4,true),(5,true)],none),
    ([(1,false),(3,false),(5,true),(7,false)],some (9,18,4)),
    ([(0,false),(1,true),(2,false)],none),
    ([(1,true),(2,false),(3,false),(6,true)],some (20,3,0)),
    ([(2,false),(3,false),(5,true),(6,true),(7,false)],some (19,21,1)),
    ([(0,true),(1,false),(2,false)],none),
    ([(1,false),(2,false),(3,true),(6,true)],some (12,23,0)),
    ([(3,true),(4,false),(5,true)],none),
    ([(1,true),(3,true),(5,true),(7,false)],some (25,6,4)),
    ([(2,false),(3,true),(5,true),(6,true),(7,false)],some (24,26,1)),
    ([(2,false),(5,true),(6,true),(7,false)],some (22,27,3)),
    ([(2,true),(5,true),(8,false)],none),
    ([(5,true),(6,true),(7,false),(8,false)],some (28,29,2)),
    ([(6,true),(7,false),(8,false)],some (17,30,5)),
    ([(7,false),(8,false)],some (0,31,6)),
    ([(1,false),(4,true),(7,true)],none),
    ([(1,false),(3,false),(5,false),(7,true)],some (5,33,4)),
    ([(0,false),(3,false),(6,false)],none),
    ([(1,true),(2,true),(3,false),(6,false)],some (35,13,0)),
    ([(2,true),(3,false),(5,false),(6,false),(7,true)],some (34,36,1)),
    ([(0,true),(3,true),(6,false)],none),
    ([(1,false),(2,true),(3,true),(6,false)],some (2,38,0)),
    ([(1,true),(4,false),(7,true)],none),
    ([(1,true),(3,true),(5,false),(7,true)],some (40,10,4)),
    ([(2,true),(3,true),(5,false),(6,false),(7,true)],some (39,41,1)),
    ([(2,true),(5,false),(6,false),(7,true)],some (37,42,3)),
    ([(5,false),(6,false),(7,true),(8,false)],some (1,43,2)),
    ([(1,false),(2,false),(3,false),(6,false)],some (35,23,0)),
    ([(1,true),(3,false),(5,true),(7,true)],some (40,18,4)),
    ([(2,false),(3,false),(5,true),(6,false),(7,true)],some (45,46,1)),
    ([(1,false),(3,true),(5,true),(7,true)],some (25,33,4)),
    ([(1,true),(2,false),(3,true),(6,false)],some (20,38,0)),
    ([(2,false),(3,true),(5,true),(6,false),(7,true)],some (48,49,1)),
    ([(2,false),(5,true),(6,false),(7,true)],some (47,50,3)),
    ([(5,true),(6,false),(7,true),(8,false)],some (51,29,2)),
    ([(6,false),(7,true),(8,false)],some (44,52,5)),
    ([(6,true),(7,true),(8,false)],none),
    ([(7,true),(8,false)],some (53,54,6)),
    ([(8,false)],some (32,55,7)),
    ([(2,false),(3,false),(5,false),(6,false),(7,false)],some (45,7,1)),
    ([(2,false),(3,true),(5,false),(6,false),(7,false)],some (11,49,1)),
    ([(2,false),(5,false),(6,false),(7,false)],some (57,58,3)),
    ([(2,true),(5,false),(8,true)],none),
    ([(5,false),(6,false),(7,false),(8,true)],some (59,60,2)),
    ([(2,false),(5,true),(8,true)],none),
    ([(2,true),(3,false),(5,true),(6,false),(7,false)],some (19,36,1)),
    ([(2,true),(3,true),(5,true),(6,false),(7,false)],some (39,26,1)),
    ([(2,true),(5,true),(6,false),(7,false)],some (63,64,3)),
    ([(5,true),(6,false),(7,false),(8,true)],some (62,65,2)),
    ([(6,false),(7,false),(8,true)],some (61,66,5)),
    ([(6,true),(7,false),(8,true)],none),
    ([(7,false),(8,true)],some (67,68,6)),
    ([(6,false),(7,true),(8,true)],none),
    ([(2,false),(3,false),(5,false),(6,true),(7,true)],some (34,21,1)),
    ([(2,false),(3,true),(5,false),(6,true),(7,true)],some (24,41,1)),
    ([(2,false),(5,false),(6,true),(7,true)],some (71,72,3)),
    ([(5,false),(6,true),(7,true),(8,true)],some (73,60,2)),
    ([(2,true),(3,false),(5,true),(6,true),(7,true)],some (4,46,1)),
    ([(2,true),(3,true),(5,true),(6,true),(7,true)],some (48,14,1)),
    ([(2,true),(5,true),(6,true),(7,true)],some (75,76,3)),
    ([(5,true),(6,true),(7,true),(8,true)],some (62,77,2)),
    ([(6,true),(7,true),(8,true)],some (74,78,5)),
    ([(7,true),(8,true)],some (70,79,6)),
    ([(8,true)],some (69,80,7)),
    ([],some (56,81,8))
  ]

private def pool : List Key := certificate.map (fun step => (root.1,step.1))

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem width_five_suffices :
    ∃ u : List Key, (∀ q ∈ u, q.2.length ≤ 5) ∧ ProductAlphabet.Derives u evidence root := by
  have source (r : Clause Nat) (used : r ∈ cnf) : ((root.1,r),some true) ∈ evidence :=
    ProductSeeds.basis_fact (ProductAlphabet.mem_entries.mpr ⟨root,List.mem_cons_self,rfl⟩) used
  have checked : check root.1 cnf [] certificate = true := by decide +kernel
  have results := replay checked (u := pool) (fun _ h => List.mem_map_of_mem h) source (by simp)
  refine ⟨pool,?_,?_⟩
  · intro q hq
    obtain ⟨step,used,rfl⟩ := List.mem_map.mp hq
    exact (results step used).1
  · have hit : (([] : Clause Nat),some (56,81,8)) ∈ certificate := by decide +kernel
    exact (results _ hit).2

theorem width_bound_is_sharp :
    cnf.length = 24 ∧
      (∀ u : List Key, (∀ q ∈ u, q.2.length ≤ 4) → ¬ ProductAlphabet.Derives u evidence root) ∧
      (∃ u : List Key, (∀ q ∈ u, q.2.length ≤ 5) ∧ ProductAlphabet.Derives u evidence root) :=
  ⟨by decide +kernel,no_width_four_derivation,width_five_suffices⟩

end CanonicalResidual.ProjectionWidth.K33Parity

#print axioms CanonicalResidual.ProjectionWidth.K33Parity.width_five_suffices
#print axioms CanonicalResidual.ProjectionWidth.K33Parity.width_bound_is_sharp
