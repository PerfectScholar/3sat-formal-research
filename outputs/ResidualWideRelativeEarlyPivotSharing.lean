import ResidualWideRelativeColourSharedCandidate

namespace CanonicalResidual.WideRelativeCompletion.SharedPivot

open Cslib.Logic.PL Cslib.Complexity
open Entry.Exterior (Batch Report)
open AffineAbsorption (State)
open SameScopeTrim (Names Table)

def incident (base : CNF Nat) (n : Nat) : CNF Nat := base.filter (fun r => r.any (fun l => l.1 == n))

def affectedNames (base : CNF Nat) (n : Nat) : Names := n :: (incident base n).vars

def scopeClear (affected : Names) (r : Report) : Bool := r.1.all fun k => !affected.contains k

def stablePositive (r : Report) : Table := (r.1,(r.2.1.filter r.2.2.contains).map Entry.word)

abbrev ConditionedScope := CNF Nat × Names
abbrev EarlyContext := Names × ConditionedScope × ConditionedScope

def earlyContext (base : CNF Nat) (n : Nat) : EarlyContext :=
  (affectedNames base n,(Condition.condition base [(n,false)],[n]),(Condition.condition base [(n,true)],[n]))

def earlyOffer (context : EarlyContext) (r : Report) : Option State × Option State :=
  if scopeClear context.1 r then
    let s := candidate (stablePositive r)
    (some s,some s)
  else
    (Entry.compileReport (Condition.trimmed context.2.1.1 context.2.1.2 r),
      Entry.compileReport (Condition.trimmed context.2.2.1 context.2.2.2 r))

/-- Assemble the two branches using an early scope check for observed-color batches. -/
def forPivotEarly (batch : Batch) (n : Nat) : Option Pair :=
  let offers := batch.2.map (earlyOffer (earlyContext batch.1 n))
  joined (finishOffers (batch.1.restrictList [(n,false)]) (offers.map Prod.fst),
    finishOffers (batch.1.restrictList [(n,true)]) (offers.map Prod.snd))

def pickEarly (batch : Batch) : Option Pair := (names batch).findSome? (forPivotEarly batch)

def decideEarly (k : Nat) (batch : Batch) : Option Bool :=
  ((Entry.assemble batch).bind (solveBranch k)).orElse fun _ => (pickEarly batch).bind (fromPair k)

def viabilityVisits (rs : List Report) : Nat := (rs.map fun r => 2 * r.2.1.length).sum

def earlyViabilityVisits (affected : Names) (rs : List Report) : Nat := viabilityVisits (rs.filter fun r => !scopeClear affected r)

def avoidedViabilityVisits (affected : Names) (rs : List Report) : Nat := viabilityVisits (rs.filter (scopeClear affected))

theorem viability_visits_partition (affected : Names) (rs : List Report) :
    earlyViabilityVisits affected rs + avoidedViabilityVisits affected rs = viabilityVisits rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    cases h : scopeClear affected r <;> simp [earlyViabilityVisits,avoidedViabilityVisits,viabilityVisits,h] at ih ⊢ <;> omega

theorem avoided_visits_lower (affected : Names) (rs : List Report)
    (present : ∀ r ∈ rs, r.2.1 ≠ []) : 2 * (rs.filter (scopeClear affected)).length ≤ avoidedViabilityVisits affected rs := by
  induction rs with
  | nil => simp [avoidedViabilityVisits,viabilityVisits]
  | cons r rs ih =>
    have tail := ih (fun q h => present q (List.mem_cons_of_mem _ h))
    have bound : 0 < r.2.1.length := List.length_pos_iff.mpr (present r List.mem_cons_self)
    cases h : scopeClear affected r <;> simp [avoidedViabilityVisits,viabilityVisits,h] at tail ⊢ <;> omega

end CanonicalResidual.WideRelativeCompletion.SharedPivot

namespace CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open ColourApexFold (Graph adjacent)
open AffineAbsorption (State)
open Entry.Exterior (Batch Ready Report)
open SharedPivot (incident affectedNames scopeClear phase pivotReport stablePositive earlyContext earlyOffer forPivotEarly)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

set_option maxHeartbeats 1400000

theorem scope_clear_iff {code : Nat ↪ Nat} {g : Graph} {batch : Batch} {r : Report}
    (ready : Ready batch) (reports : ReportsAt code g batch) (hr : r ∈ batch.2)
    {v x : Nat} {b : Names} (shape : DataAt code r.2.2 v b) (i : Color) :
    scopeClear (affectedNames batch.1 (pivotKey code x i)) r = true ↔ v ≠ x ∧ adjacent g v x = false := by
  let n := pivotKey code x i
  have loc (c : Color) : code (key v c) ∈ r.1 := (report_scope ready hr shape).symm ▸
    List.mem_map_of_mem ((shape.1 _).mpr (in_scope v c))
  have iffClear : scopeClear (affectedNames batch.1 n) r = true ↔ ∀ k ∈ r.1,k ∉ affectedNames batch.1 n := by
    simp [scopeClear,List.all_eq_true]
  rw [iffClear]
  constructor
  · intro avoid
    have away : v ≠ x := by
      intro eq
      subst v
      exact avoid _ (loc i) List.mem_cons_self
    refine ⟨away,Bool.eq_false_iff.mpr (fun edge => ?_)⟩
    have join (e : Edge) (he : e ∈ g.2) (hn : (n,false) ∈ Clause.relabel code (forbid e i))
        (hv : (code (key v i),false) ∈ Clause.relabel code (forbid e i)) : False := by
      have seen : Clause.relabel code (forbid e i) ∈ batch.1 := reports.frame.symm ▸ List.mem_map_of_mem (outside_used he i)
      have inInc : Clause.relabel code (forbid e i) ∈ incident batch.1 n :=
        List.mem_filter.mpr ⟨seen,List.any_eq_true.mpr ⟨(n,false),hn,by simp⟩⟩
      exact avoid _ (loc i) (List.mem_cons_of_mem _ (CNF.mem_vars.mpr ⟨_,inInc,false,hv⟩))
    rcases (adjacent_iff ..).mp edge with h | h
    · exact join (v,x) h (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    · exact join (x,v) h List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  · rintro ⟨away,distant⟩ z hz bad
    rw [report_scope ready hr shape] at hz
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    obtain ⟨c,rfl⟩ := scope_mem.mp ((shape.1 _).mp hu)
    rcases List.mem_cons.mp bad with same | edge
    · exact away (key_eq.mp (code.injective same)).1
    obtain ⟨row,hr,bval,lit⟩ := CNF.mem_vars.mp edge
    obtain ⟨seen,has⟩ := List.mem_filter.mp hr
    obtain ⟨l,hl,bit⟩ := List.any_eq_true.mp has
    have named : l.1 = n := beq_iff_eq.mp bit
    rw [reports.frame] at seen
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp seen
    obtain ⟨e,he,d,rfl⟩ := outside_data used
    have endpoint {l : Literal Nat} (h : l ∈ Clause.relabel code (forbid e d)) :
        l.1 = code (key e.1 d) ∨ l.1 = code (key e.2 d) := by
      change l ∈ [(code (key e.1 d),false),(code (key e.2 d),false)] at h
      rcases List.mem_pair.mp h with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    rcases endpoint lit with zv | zv <;> rcases endpoint hl with xn | xn
    · exact away ((key_eq.mp (code.injective zv)).1.trans (key_eq.mp (code.injective (named.symm.trans xn))).1.symm)
    · have oriented : (v,x) ∈ g.2 := by simpa only [(key_eq.mp (code.injective zv)).1,
          (key_eq.mp (code.injective (named.symm.trans xn))).1] using he
      exact Bool.false_ne_true (distant.symm.trans ((adjacent_iff ..).mpr (.inl oriented)))
    · have flipped : (x,v) ∈ g.2 := by simpa only [(key_eq.mp (code.injective zv)).1,
          (key_eq.mp (code.injective (named.symm.trans xn))).1] using he
      exact Bool.false_ne_true (distant.symm.trans ((adjacent_iff ..).mpr (.inr flipped)))
    · exact away ((key_eq.mp (code.injective zv)).1.trans (key_eq.mp (code.injective (named.symm.trans xn))).1.symm)

private theorem early_offer_exact {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (assembled : (Entry.assemble batch).isSome = true)
    {x : Nat} (hx : x ∈ g.1) (i : Color) {r : Report} (hr : r ∈ batch.2) :
    let n := pivotKey code x i
    earlyOffer (earlyContext batch.1 n) r =
      (Entry.compileReport (pivotReport batch n false r),Entry.compileReport (pivotReport batch n true r)) := by
  dsimp only
  let n := pivotKey code x i
  by_cases clear : scopeClear (affectedNames batch.1 n) r = true
  · obtain ⟨v,_,b,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
    obtain ⟨_,_,_,pivot⟩ := reports.covers x hx
    obtain ⟨away,distant⟩ := (scope_clear_iff ready reports hr shape i).mp clear
    have compiled (value : Bool) : Entry.compileReport (pivotReport batch n value r) = some (candidate (stablePositive r)) := by
      let t := pivotReport batch n value r
      have onTable := pivot_undisturbed_positive_order good ready reports hr shape pivot.1 i value away (Or.inr distant)
      have present : t ∈ (phase batch n value).2 := by
        rw [SharedPivot.pivot_reports_are_mapped ready]
        exact List.mem_map_of_mem hr
      obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp (SharedPivot.assemble_phase_total ready assembled n value)
      have compiledAll := (assemble_parts found).1
      obtain ⟨q,wrote⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp compiledAll _ (List.mem_map_of_mem present))
      have basis := (WideRelativeCompletion.compile_fits wrote).1
      have same : (Entry.requestOf t).1 = stablePositive r :=
        Prod.ext onTable.1 (congrArg (List.map Entry.word) onTable.2)
      rw [same] at basis
      exact wrote.trans (congrArg some basis)
    have yes : scopeClear (affectedNames batch.1 (pivotKey code x i)) r = true := clear
    simp only [earlyOffer,earlyContext,yes,ite_true]
    exact Prod.ext (compiled false).symm (compiled true).symm
  · have no : ¬ scopeClear (affectedNames batch.1 (pivotKey code x i)) r = true := clear
    simp only [earlyOffer,earlyContext,no,Bool.false_eq_true,ite_false,pivotReport]

theorem for_pivot_early_exact {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) (assembled : (Entry.assemble batch).isSome = true)
    {x : Nat} (hx : x ∈ g.1) (i : Color) : forPivotEarly batch (pivotKey code x i) = SharedPivot.forPivot batch (pivotKey code x i) := by
  let n := pivotKey code x i
  have pairEq : batch.2.map (earlyOffer (earlyContext batch.1 n)) = batch.2.map (fun r =>
      (Entry.compileReport (pivotReport batch n false r),Entry.compileReport (pivotReport batch n true r))) :=
    List.map_congr_left (fun r hr => early_offer_exact good ready reports assembled hx i hr)
  change forPivotEarly batch n = SharedPivot.forPivot batch n
  unfold forPivotEarly
  rw [pairEq]
  simp only [List.map_map,Function.comp_def]
  unfold SharedPivot.forPivot Entry.assemble SharedPivot.finishOffers SharedPivot.joined
  have exterior (b : Bool) : (phase batch n b).1 = batch.1.restrictList [(n,b)] := by
    rw [SharedPivot.phase_to_restriction ready]
    rfl
  rw [exterior false,exterior true,SharedPivot.pivot_reports_are_mapped ready n false,SharedPivot.pivot_reports_are_mapped ready n true]
  simp only [List.map_map,Function.comp_def]

theorem early_geometry_matches_requests {code : Nat ↪ Nat} {g : Graph} {batch : Batch}
    (good : Frame g) (ready : Ready batch) (reports : ReportsAt code g batch) {x : Nat} (hx : x ∈ g.1) (i : Color) :
    let n := pivotKey code x i
    (batch.2.filter (scopeClear (affectedNames batch.1 n))).length =
      SharedPivot.sharedCandidateCount (SharedPivot.pairRequests (phase batch n false,phase batch n true)) := by
  dsimp only
  obtain ⟨_,_,_,root⟩ := reports.covers x hx
  rw [phase_requests_list ready]
  simp only [SharedPivot.sharedCandidateCount,List.filter_map,List.length_map,Function.comp_def]
  apply congrArg List.length
  apply List.filter_congr
  intro r hr
  obtain ⟨_,_,_,site⟩ := reports.every _ (List.mem_map_of_mem hr)
  apply Bool.eq_iff_iff.mpr
  exact (scope_clear_iff ready reports hr site i).trans
    (phase_requests_same_positive_iff good ready reports hr site root.1 i).symm

private theorem find_some_agrees {α β : Type} (xs : List α) {f g : α → Option β}
    (eq : ∀ x ∈ xs, f x = g x) : xs.findSome? f = xs.findSome? g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [List.findSome?_cons,List.findSome?_cons,eq x List.mem_cons_self,ih (fun z hz => eq z (List.mem_cons_of_mem _ hz))]

namespace CNFInput

theorem observed_early_pivot_exact (f : CNF Nat) {n : Nat} (used : n ∈ SharedPivot.names (observedRaw f)) :
    forPivotEarly (observedRaw f) n = SharedPivot.forPivot (observedRaw f) n := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  have ready := (LocalRank.Tables.collect_spec hit).1
  have reports := raw_collected_reports good hit
  obtain ⟨x,hx,i,rfl⟩ := pivot_names_are_vertices good ready reports used
  exact for_pivot_early_exact good ready reports (Option.isSome_iff_exists.mpr (colour_assemble_total good ready reports)) hx i

theorem observed_pick_early_exact (f : CNF Nat) : SharedPivot.pickEarly (observedRaw f) = SharedPivot.pick (observedRaw f) := by
  unfold SharedPivot.pickEarly SharedPivot.pick
  exact find_some_agrees _ (fun _ used => observed_early_pivot_exact f used)

theorem observed_decide_early_exact (f : CNF Nat) (k : Nat) :
    SharedPivot.decideEarly k (observedRaw f) = SharedPivot.decide k (observedRaw f) := by
  rw [SharedPivot.decideEarly,SharedPivot.decide,observed_pick_early_exact]

theorem observed_uses_viability_passes (f : CNF Nat) {n : Nat} (used : n ∈ SharedPivot.names (observedRaw f)) :
    ((observedRaw f).2.all fun r => r.1.contains n) = false := by
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  have ready := (LocalRank.Tables.collect_spec hit).1
  have reports := raw_collected_reports good hit
  obtain ⟨x,hx,i,rfl⟩ := pivot_names_are_vertices good ready reports used
  obtain ⟨v,hv,_,_,_,_,_,_,_,edge,_,_⟩ := good.neighbors x hx
  have away : x ≠ v := by
    intro eq
    subst v
    rcases (adjacent_iff ..).mp edge with a | a <;> exact good.loopless _ a rfl
  obtain ⟨p,hp,b,site⟩ := reports.covers v hv
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp hp
  have shape : DataAt visibleNames r.2.2 v b := eq.symm ▸ site
  apply Bool.eq_false_iff.mpr
  intro all
  have h := List.contains_iff_mem.mp (List.all_eq_true.mp all r hr)
  rw [report_scope ready hr shape] at h
  obtain ⟨n,hn,tagged⟩ := List.mem_map.mp h
  obtain ⟨c,rfl⟩ := scope_mem.mp ((shape.1 _).mp hn)
  exact away (key_eq.mp (visibleNames.injective tagged)).1.symm

theorem observed_early_avoids_unbounded_visits (f : CNF Nat) {n : Nat} (used : n ∈ SharedPivot.names (observedRaw f)) :
    let batch := observedRaw f
    let affected := affectedNames batch.1 n
    let skipped := SharedPivot.avoidedViabilityVisits affected batch.2
    f.numVars ≤ 3 * skipped + 6 ∧
      SharedPivot.earlyViabilityVisits affected batch.2 + skipped = SharedPivot.viabilityVisits batch.2 := by
  dsimp only
  let batch := observedRaw f
  have hit := observed_raw_hit f
  rw [compiled_attack_hit] at hit
  have good := attack_graph_frame f
  have ready := (LocalRank.Tables.collect_spec hit).1
  have reports := raw_collected_reports good hit
  have count := (observed_candidate_sharing_unbounded f used).2.1
  obtain ⟨x,hx,i,rfl⟩ := pivot_names_are_vertices good ready reports used
  rw [← early_geometry_matches_requests good ready reports hx i] at count
  have nonempty (r : Report) (hr : r ∈ batch.2) : r.2.1 ≠ [] := by
    obtain ⟨_,_,_,shape⟩ := reports.every _ (List.mem_map_of_mem hr)
    have one := (ready.2 r hr).2 (data_at_row shape 0)
    exact fun h => List.not_mem_nil (h ▸ one)
  have visits := SharedPivot.avoided_visits_lower (affectedNames batch.1 (pivotKey visibleNames x i)) batch.2 nonempty
  refine ⟨?_,SharedPivot.viability_visits_partition _ _⟩
  change f.numVars ≤ 6 * ((batch.2.filter (scopeClear (affectedNames batch.1 (pivotKey visibleNames x i)))).length + 1) at count
  change f.numVars ≤ 3 * SharedPivot.avoidedViabilityVisits (affectedNames batch.1 (pivotKey visibleNames x i)) batch.2 + 6
  omega

end CNFInput

end CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour
