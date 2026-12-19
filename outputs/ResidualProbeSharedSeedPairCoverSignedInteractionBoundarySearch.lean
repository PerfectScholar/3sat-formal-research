import ResidualProbeSharedSeedPairCoverSignedInteractionBoundary

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary

open ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup)
open Function

abbrev Setup := (List Term × (Nat × Nat)) × Edges
abbrev Job := (Nat × Nat) × ((List Term × List Term) × Pins.Plan)

def prepare (rows : List Term) (p : Nat × Nat) : Setup :=
  ((rows,p),aliases ((Pins.freeRows rows (ports p)).map Prod.fst))

def away (p : Nat × Nat) (x : Nat) : Bool := !(ports p).contains x

def inRegion (c : Setup) (key : Nat) (v : Nat) : Bool :=
  away c.1.2 v && lookup c.2 v == key

def labels (c : Setup) : List Nat :=
  (((names c.1.1).filter (away c.1.2)).map (lookup c.2)).dedup

def pick (cap : Nat) (p : Nat × Nat) (part : List Term × List Term) : Option Job :=
  (Pins.locate cap (Pins.freeRows part.1 (ports p))).map fun plan => (p,part,plan)

def offer (cap : Nat) (c : Setup) (key : Nat) : Option Job :=
  pick cap c.1.2 (blocks c.1.1 (inRegion c key))

def seek (cap : Nat) (c : Setup) : Option Job := (labels c).findSome? (offer cap c)

def pairs (xs : List Nat) : Edges :=
  xs.flatMap fun u => (xs.filter fun v => u < v).map fun v => (u,v)

def findJob (cap : Nat) (rows : List Term) : Option Job :=
  (pairs (names rows)).findSome? fun p => seek cap (prepare rows p)

def output (cap : Nat) (job : Job) : List Term :=
  summary cap job.2.1.1 job.1 job.2.2 :: job.2.1.2

def step (cap : Nat) (rows : List Term) : List Term := (findJob cap rows).elim rows (output cap)

theorem mem_names {rows : List Term} {v : Nat} :
    v ∈ names rows ↔ ∃ r ∈ rows, v = r.1.1 ∨ v = r.1.2 := by
  simp only [names,vertices_iff,List.mem_map]
  constructor
  · rintro ⟨_,⟨r,hr,rfl⟩,atEnd⟩
    exact ⟨r,hr,atEnd⟩
  · rintro ⟨r,hr,atEnd⟩
    exact ⟨r.1,⟨r,hr,rfl⟩,atEnd⟩

private theorem names_nodup (rows : List Term) : (names rows).Nodup := List.nodup_dedup _

theorem pairs_mem {xs : List Nat} {p : Nat × Nat} :
    p ∈ pairs xs ↔ p.1 ∈ xs ∧ p.2 ∈ xs ∧ p.1 < p.2 := by
  unfold pairs
  constructor
  · intro found
    obtain ⟨u,hu,there⟩ := List.mem_flatMap.mp found
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp there
    have valid := List.mem_filter.mp hv
    exact ⟨hu,valid.1,of_decide_eq_true valid.2⟩
  · rintro ⟨left,right,ordered⟩
    exact List.mem_flatMap.mpr ⟨p.1,left,List.mem_map.mpr ⟨p.2,by simp [right,ordered],by cases p; rfl⟩⟩

theorem region_outside_ports (rows : List Term) (p : Nat × Nat) (key : Nat) :
    ∀ v ∈ ports p, inRegion (prepare rows p) key v = false := by
  intro v bound
  simp [inRegion,prepare,away,bound]

theorem region_closed (rows : List Term) (p : Nat × Nat) (key : Nat) :
    ∀ r ∈ (blocks rows (inRegion (prepare rows p) key)).1,
      (inRegion (prepare rows p) key r.1.1 = true ∨ r.1.1 ∈ ports p) ∧
      (inRegion (prepare rows p) key r.1.2 = true ∨ r.1.2 ∈ ports p) := by
  let inside := inRegion (prepare rows p) key
  intro r seen
  change (inside r.1.1 = true ∨ r.1.1 ∈ ports p) ∧ (inside r.1.2 = true ∨ r.1.2 ∈ ports p)
  obtain ⟨used,owned⟩ := List.mem_filter.mp seen
  change (inside r.1.1 || inside r.1.2) = true at owned
  have hit : inside r.1.1 = true ∨ inside r.1.2 = true := by simpa using owned
  by_cases lp : r.1.1 ∈ ports p
  · exact ⟨.inr lp,.inl (hit.resolve_left (by simp [inside,region_outside_ports rows p key _ lp]))⟩
  by_cases rp : r.1.2 ∈ ports p
  · exact ⟨.inl (hit.resolve_right (by simp [inside,region_outside_ports rows p key _ rp])),.inr rp⟩
  have old : r ∈ Pins.freeRows rows (ports p) := Pins.free_rows_mem.mpr ⟨used,lp,rp⟩
  have labelEq : lookup (prepare rows p).2 r.1.1 = lookup (prepare rows p).2 r.1.2 :=
    Components.edge_labels (List.mem_map_of_mem (f := Prod.fst) old)
  have both : inside r.1.1 = inside r.1.2 := by
    change (away p r.1.1 && (lookup (prepare rows p).2 r.1.1 == key)) =
      (away p r.1.2 && (lookup (prepare rows p).2 r.1.2 == key))
    simp [away,lp,rp,labelEq]
  rw [← both,or_self] at hit
  exact ⟨.inl hit,.inl (both ▸ hit)⟩

theorem found_shape {cap : Nat} {rows : List Term} {job : Job}
    (found : findJob cap rows = some job) :
    ∃ p ∈ pairs (names rows), ∃ key,
      let inside := inRegion (prepare rows p) key
      let part := blocks rows inside
      ∃ anchor ∈ names rows, inside anchor = true ∧
        ∃ plan, job = (p,part,plan) ∧ Pins.locate cap (Pins.freeRows part.1 (ports p)) = some plan := by
  obtain ⟨p,present,attempt⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨key,keySeen,located⟩ := List.exists_of_findSome?_eq_some attempt
  have inMap : key ∈ (((names rows).filter (away p)).map (lookup (prepare rows p).2)) :=
    List.mem_dedup.mp keySeen
  obtain ⟨anchor,withAway,keyEq⟩ := List.mem_map.mp inMap
  obtain ⟨live,awayHere⟩ := List.mem_filter.mp withAway
  have belongs : inRegion (prepare rows p) key anchor = true := by
    change (away p anchor && (lookup (prepare rows p).2 anchor == key)) = true
    simp [awayHere,keyEq]
  obtain ⟨plan,works,result⟩ := Option.map_eq_some_iff.mp located
  exact ⟨p,present,key,anchor,live,belongs,plan,result.symm,works⟩

theorem step_exact (cap : Nat) (rows : List Term) (k : Nat) :
    within (step cap rows) k ↔ within rows k := by
  cases h : findJob cap rows with
  | none => simp [step,h]
  | some job =>
    obtain ⟨p,_,key,_,_,_,plan,rfl,ready⟩ := found_shape h
    simpa only [step,h,Option.elim_some,output] using
      summary_exact (region_outside_ports rows p key) (region_closed rows p key) ready k

private theorem name_subset {rows : List Term} {p : Nat × Nat} {inside : Nat → Bool} {s : Term}
    (endpoints : s.1 = p) (valid : p ∈ pairs (names rows)) :
    names (s :: (blocks rows inside).2) ⊆ names rows := by
  intro v seen
  obtain ⟨r,hr,when⟩ := mem_names.mp seen
  rcases List.mem_cons.mp hr with rfl | carried
  · have live := pairs_mem.mp valid
    rcases when with eq | eq
    · rw [eq,endpoints]; exact live.1
    · rw [eq,endpoints]; exact live.2.1
  · exact mem_names.mpr ⟨r,(List.mem_filter.mp carried).1,when⟩

private theorem anchor_gone {rows : List Term} {p : Nat × Nat} {inside : Nat → Bool} {s : Term}
    {anchor : Nat} (endpoints : s.1 = p)
    (portOut : ∀ x ∈ ports p, inside x = false) (was : inside anchor = true) :
    anchor ∉ names (s :: (blocks rows inside).2) := by
  intro seen
  obtain ⟨r,hr,here⟩ := mem_names.mp seen
  rcases List.mem_cons.mp hr with rfl | carried
  · have port : anchor ∈ ports p := by
      rw [endpoints] at here
      simpa [ports] using here
    rw [portOut anchor port] at was
    contradiction
  · have no : inside r.1.1 = false ∧ inside r.1.2 = false := by
      simpa [owns] using (List.mem_filter.mp carried).2
    rcases here with rfl | rfl
    · rw [no.1] at was; contradiction
    · rw [no.2] at was; contradiction

theorem found_bounds {cap : Nat} {rows : List Term} {job : Job}
    (found : findJob cap rows = some job) :
    (output cap job).length ≤ rows.length ∧
      (names (output cap job)).length < (names rows).length ∧
      Bridge.totalWeight (output cap job) ≤ Bridge.totalWeight rows ∧
      ∀ n, Bridge.NamesBounded rows n → Bridge.NamesBounded (output cap job) n := by
  obtain ⟨p,valid,key,anchor,anchorLive,belongs,plan,rfl,ready⟩ := found_shape found
  let inner := inRegion (prepare rows p) key
  let part := blocks rows inner
  let fresh := summary cap part.1 p plan
  have subset := name_subset (inside := inner) (s := fresh) rfl valid
  have gone := anchor_gone (rows := rows) (s := fresh) rfl (region_outside_ports rows p key) belongs
  have short : (names (fresh :: part.2)).length < (names rows).length := by
    have proper : (names (fresh :: part.2)).toFinset ⊂ (names rows).toFinset := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
      · intro x hx
        exact List.mem_toFinset.mpr (subset (List.mem_toFinset.mp hx))
      · intro eq
        exact gone (List.mem_toFinset.mp (eq ▸ List.mem_toFinset.mpr anchorLive))
    simpa only [List.toFinset_card_of_nodup (names_nodup _)] using Finset.card_lt_card proper
  obtain ⟨r,rUsed,whereItIs⟩ := mem_names.mp anchorLive
  have removed : owns inner r = true := by
    change inner anchor = true at belongs
    rcases whereItIs with rfl | rfl <;> simp [owns,belongs]
  have fewer : part.2.length < rows.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨r,rUsed,by simp [removed]⟩
  change (fresh :: part.2).length ≤ _ ∧ _ ∧ _ ∧ _
  refine ⟨by simp only [List.length_cons]; omega,short,?_,?_⟩
  · have sums : Bridge.totalWeight part.1 + Bridge.totalWeight part.2 = Bridge.totalWeight rows :=
      Bridge.sums_split rows (owns inner) Bridge.termMax
    have bill := summary_weight ready
    change Bridge.termMax fresh + Bridge.totalWeight part.2 ≤ Bridge.totalWeight rows
    exact (Nat.add_le_add_right bill _).trans_eq sums
  · intro n original row hr
    have bound (v : Nat) (live : v ∈ names rows) : v ≤ n := by
      obtain ⟨s,hs,atEnd⟩ := mem_names.mp live
      rcases atEnd with rfl | rfl
      · exact (original s hs).1
      · exact (original s hs).2
    exact ⟨bound _ (subset (mem_names.mpr ⟨row,hr,.inl rfl⟩)),
      bound _ (subset (mem_names.mpr ⟨row,hr,.inr rfl⟩))⟩

theorem step_bounds (cap : Nat) (rows : List Term) :
    (step cap rows).length ≤ rows.length ∧ Bridge.totalWeight (step cap rows) ≤ Bridge.totalWeight rows ∧
      ∀ n, Bridge.NamesBounded rows n → Bridge.NamesBounded (step cap rows) n := by
  cases h : findJob cap rows with
  | none => simp [step,h]
  | some job =>
    have bound := found_bounds h
    simpa [step,h] using And.intro bound.1 bound.2.2

theorem step_names_drop {cap : Nat} {rows : List Term} {j : Job}
    (found : findJob cap rows = some j) : (names (step cap rows)).length < (names rows).length := by
  simpa [step,found] using (found_bounds found).2.1

def run (cap : Nat) (rows : List Term) : List Term := (step cap)^[(names rows).length] rows

theorem iterate_bounds (cap : Nat) (rows : List Term) (i : Nat) :
    ((step cap)^[i] rows).length ≤ rows.length ∧
      Bridge.totalWeight ((step cap)^[i] rows) ≤ Bridge.totalWeight rows ∧
      Bridge.NamesBounded ((step cap)^[i] rows) (Bridge.nameBound rows) := by
  induction i with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,Bridge.names_bounded rows⟩
  | succ i ih =>
    rw [iterate_succ_apply']
    have b := step_bounds cap ((step cap)^[i] rows)
    exact ⟨b.1.trans ih.1,b.2.1.trans ih.2.1,b.2.2 _ ih.2.2⟩

theorem run_exact (cap : Nat) (rows : List Term) (k : Nat) :
    within (run cap rows) k ↔ within rows k := by
  unfold run
  generalize (names rows).length = fuel
  induction fuel with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',step_exact,ih]

private theorem exhausted (cap : Nat) (fuel : Nat) (rows : List Term) (enough : (names rows).length ≤ fuel) :
    findJob cap ((step cap)^[fuel] rows) = none := by
  induction fuel generalizing rows with
  | zero =>
    change findJob cap rows = none
    cases h : findJob cap rows with
    | none => rfl
    | some job => have lower := step_names_drop h; omega
  | succ i ih =>
    cases h : findJob cap rows with
    | none =>
      have fixed : step cap rows = rows := by simp [step,h]
      rw [iterate_fixed fixed,h]
    | some job =>
      rw [iterate_succ_apply]
      exact ih _ (by have lower := step_names_drop h; omega)

theorem run_fixed (cap : Nat) (rows : List Term) : findJob cap (run cap rows) = none :=
  exhausted cap (names rows).length rows (Nat.le_refl _)

def preprocess (cap : Nat) (rows : List Term) : List Term := run cap (Factor.splitNeutral (merge rows))

theorem preprocess_exact (cap : Nat) (rows : List Term) (k : Nat) :
    within (preprocess cap rows) k ↔ within rows k := by
  rw [preprocess,run_exact]
  simp only [within,Factor.split_neutral_exact,merge_preserves_score]

def attempt (cap : Nat) (q : Query) : Option Bool :=
  Factor.solve cap (preprocess cap q.1,q.2)

theorem attempt_exact {cap : Nat} {q : Query} {b : Bool} (found : attempt cap q = some b) :
    b = true ↔ within q.1 q.2 :=
  (Factor.solve_exact found).trans (preprocess_exact cap _ _)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.Boundary
