import ResidualScopeGuardWitnessPropagationSignals

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials

open Cslib.Logic.PL Cslib.Complexity
open Envelope (Good head exterior heads lowerRules liveRules)
open Signals (Trace pin trace denials)

set_option maxHeartbeats 1200000

abbrev Cell := Clause Nat × Trace
abbrev Trial := List Cell
abbrev Catalog := List Trial

def condition (b : Board) (pins : Clause Nat) : Board := pins.foldl pin b

def cell (b : Board) (pins : Clause Nat) : Cell := (pins,trace (condition b pins))

def baseTrial (b : Board) : Trial := [cell b []]

def singleTrial (b : Board) (x : Nat) : Trial := [cell b [(x,false)],cell b [(x,true)]]

def pairTrial (b : Board) (x y : Nat) : Trial :=
  [cell b [(x,false),(y,false)],cell b [(x,false),(y,true)],
    cell b [(x,true),(y,false)],cell b [(x,true),(y,true)]]

def listTrials (p : Board × List Nat) : Catalog :=
  baseTrial p.1 :: ((p.2.map (singleTrial p.1)) ++
    (p.2.flatMap fun x => (p.2.filter fun y => decide (x < y)).map (pairTrial p.1 x)))

def catalog (b : Board) : Catalog := listTrials (b,(exterior b).distinctVars)

def exteriorTrue (r : Propagation.Record) (c : Cell) : Bool := r.1.any c.1.contains

def exteriorFalse (r : Propagation.Record) (c : Cell) : Bool := r.1.all (fun l => c.1.contains l.negate)

def classify (r : Propagation.Record) (c : Cell) : Option Bool :=
  if exteriorTrue r c || r.2.eval c.2.2.contains then some true
  else if exteriorFalse r c && !r.2.eval c.2.1.contains then some false
  else none

def complete (r : Propagation.Record) (t : Trial) : Bool := t.all (fun c => (classify r c).isSome)

def blockers (r : Propagation.Record) (t : Trial) : CNF Nat :=
  (t.filter fun c => classify r c == some false).map (fun c => c.1.map Std.Sat.Literal.negate)

def findTrial (p : Catalog × Propagation.Record) : Option Trial := p.1.find? (complete p.2)

def summarize (p : Catalog × Propagation.Record) : Option (CNF Nat) := (findTrial p).map (blockers p.2)

def summaries (p : Board × Catalog) : List (Option (CNF Nat)) := (denials p.1).map (fun r => summarize (p.2,r))

def finish (ts : List (Option (CNF Nat))) : Option (CNF Nat) :=
  if ts.all Option.isSome then some (ts.flatMap (fun t => t.getD [])) else none

def project (b : Board) : Option (CNF Nat) := finish (summaries (b,catalog b))

def consequences (p : Board × Catalog) : CNF Nat :=
  (denials p.1).flatMap (fun r => p.2.flatMap (blockers r))

def Agrees (a : Nat → Bool) (pins : Clause Nat) : Prop := ∀ l ∈ pins, a l.1 = l.2

def ValidTrial (b : Board) (t : Trial) : Prop :=
  (∀ c ∈ t, c = cell b c.1 ∧ c.1.length ≤ 2) ∧
    (∀ a : Nat → Bool, ∃ c ∈ t, Agrees a c.1) ∧ t.length ≤ 4

theorem condition_good {b : Board} (good : Good b) (pins : Clause Nat) : Good (condition b pins) := by
  induction pins generalizing b with
  | nil => exact good
  | cons l ls ih => exact ih (Signals.pin_good good l)

theorem condition_live (b : Board) (a : Nat → Bool) (pins : Clause Nat) (same : Agrees a pins) :
    liveRules (condition b pins) a = liveRules b a := by
  induction pins generalizing b with
  | nil => rfl
  | cons l ls ih =>
    change liveRules (condition (pin b l) ls) a = liveRules b a
    exact (ih _ (fun m hm => same m (List.mem_cons_of_mem _ hm))).trans
      (Signals.pin_live b a l (same l List.mem_cons_self))

private theorem singleton_valid (b : Board) (x : Nat) : ValidTrial b (singleTrial b x) := by
  refine ⟨?_,?_,by change 2 ≤ 4; decide⟩
  · intro c used
    simp only [singleTrial,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> exact ⟨rfl,by change 1 ≤ 2; decide⟩
  · intro a
    cases bit : a x
    · exact ⟨cell b [(x,false)],by simp [singleTrial],by simpa [Agrees,cell] using bit⟩
    · exact ⟨cell b [(x,true)],by simp [singleTrial],by simpa [Agrees,cell] using bit⟩

private theorem pair_valid (b : Board) (x y : Nat) : ValidTrial b (pairTrial b x y) := by
  refine ⟨?_,?_,by change 4 ≤ 4; decide⟩
  · intro c used
    simp only [pairTrial,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> exact ⟨rfl,by change 2 ≤ 2; decide⟩
  · intro a
    let c := cell b [(x,a x),(y,a y)]
    have used : c ∈ pairTrial b x y := by cases h : a x <;> cases i : a y <;> simp [c,pairTrial,h,i]
    exact ⟨c,used,by simp [Agrees,c,cell]⟩

theorem catalog_valid {b : Board} {t : Trial} (used : t ∈ catalog b) : ValidTrial b t := by
  rcases List.mem_cons.mp used with rfl | rest
  · refine ⟨?_,fun a => ⟨cell b [],by simp [baseTrial],by simp [Agrees,cell]⟩,by change 1 ≤ 4; decide⟩
    intro c h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl,by change 0 ≤ 2; decide⟩
  · rcases List.mem_append.mp rest with singles | pairs
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp singles
      exact singleton_valid b x
    · obtain ⟨x,_,chosen⟩ := List.mem_flatMap.mp pairs
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp chosen
      exact pair_valid b x y

theorem catalog_count (b : Board) : (catalog b).length ≤
    1 + (exterior b).numVars + (exterior b).numVars ^ 2 := by
  let names := (exterior b).distinctVars
  have h (xs : List Nat) : (xs.flatMap fun x => (names.filter fun y => decide (x < y)).map (pairTrial b x)).length ≤
      xs.length * names.length := by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      have k := List.length_filter_le (fun y => decide (x < y)) names
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
  have count := h names
  have len : names.length = (exterior b).numVars := CNF.length_distinctVars _
  simp only [catalog,listTrials,List.length_cons,List.length_append,List.length_map]
  change names.length + (names.flatMap fun x => (names.filter fun y => decide (x < y)).map (pairTrial b x)).length + 1 ≤ _
  rw [len,pow_two]
  rw [len] at count
  omega

private theorem sign_opposite {l : Literal Nat} {a : Nat → Bool} : a l.negate.1 = l.negate.2 ↔ a l.1 ≠ l.2 := by
  obtain ⟨v,s⟩ := l
  cases s <;> cases bit : a v <;> simp [Std.Sat.Literal.negate,bit]

private theorem exterior_yes {r : Propagation.Record} {c : Cell} {a : Nat → Bool}
    (same : Agrees a c.1) (h : exteriorTrue r c = true) : r.1.eval a = true := by
  obtain ⟨l,used,bit⟩ := List.any_eq_true.mp h
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,same l (List.contains_iff_mem.mp bit)⟩

private theorem exterior_no {r : Propagation.Record} {c : Cell} {a : Nat → Bool}
    (same : Agrees a c.1) (h : exteriorFalse r c = true) : r.1.eval a = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨l,used,val⟩ := (Clause.eval_eq_true_iff ..).mp yes
  exact (sign_opposite.mp (same l.negate (List.contains_iff_mem.mp (List.all_eq_true.mp h l used)))) val

private theorem denial_down {r : Propagation.Record} {a u : Nat → Bool} (quiet : head r = false)
    (small : ∀ v, a v ≤ u v) (holds : r.2.eval u = true) : r.2.eval a = true := by
  obtain ⟨l,used,bit⟩ := (Clause.eval_eq_true_iff ..).mp holds
  have sign : l.2 = false := by
    cases h : l.2
    · rfl
    · have broken : head r = true := List.any_eq_true.mpr ⟨l,used,h⟩
      simp [quiet] at broken
  have bound := small l.1
  rw [bit,sign] at bound
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,(Bool.le_antisymm bound (Bool.false_le _)).trans sign.symm⟩

def status (b : Board) (a : Nat → Bool) (r : Propagation.Record) : Bool :=
  r.1.eval a || r.2.eval (HornSAT.assignment (liveRules b a))

theorem classify_exact {b : Board} (good : Good b) {r : Propagation.Record} (quiet : head r = false)
    {c : Cell} (formed : c = cell b c.1) {a : Nat → Bool} (same : Agrees a c.1) {bit : Bool}
    (valid : classify r c = some bit) : status b a r = bit := by
  let g := condition b c.1
  have okay : Good g := condition_good good c.1
  have live : liveRules g a = liveRules b a := condition_live _ _ _ same
  have low (v : Nat) : c.2.1.contains v ≤ HornSAT.assignment (liveRules b a) v := by
    have test := Envelope.assignment_mono okay (Envelope.live_subset g a) (Envelope.lower_subset g a) v
    rw [live] at test
    rw [formed]
    exact test
  have high (v : Nat) : HornSAT.assignment (liveRules b a) v ≤ c.2.2.contains v := by
    have test := Envelope.assignment_mono okay (fun _ z => z) (Envelope.live_subset g a) v
    rw [live] at test
    rw [formed]
    exact test
  unfold classify at valid
  split at valid
  · rename_i yes
    cases valid
    apply Bool.or_eq_true_iff.mpr
    exact (Bool.or_eq_true_iff.mp yes).imp (exterior_yes same) (denial_down quiet high)
  · split at valid
    · rename_i no
      cases valid
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp no
      have irrelevant : r.2.eval (HornSAT.assignment (liveRules b a)) = false := by
        apply Bool.eq_false_iff.mpr
        intro trueAt
        have lowYes := denial_down quiet low trueAt
        simp [lowYes] at right
      simp [status,exterior_no same left,irrelevant]
    · simp at valid

private theorem negated_pin_clause (a : Nat → Bool) (pins : Clause Nat) :
    Clause.eval a (pins.map Std.Sat.Literal.negate) = true ↔ ¬ Agrees a pins := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨k,seen,bit⟩ same
    obtain ⟨l,used,rfl⟩ := List.mem_map.mp seen
    exact (sign_opposite.mp bit) (same l used)
  · intro no
    by_contra absent
    apply no
    intro l used
    by_contra bad
    exact absent ⟨l.negate,List.mem_map_of_mem used,sign_opposite.mpr bad⟩

theorem blockers_sound {b : Board} (good : Good b) {r : Propagation.Record} (quiet : head r = false)
    {t : Trial} (valid : ValidTrial b t) (a : Nat → Bool) (holds : status b a r = true) : (blockers r t).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro clause used
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp used
  obtain ⟨hc,chosen⟩ := List.mem_filter.mp mem
  apply (negated_pin_clause a c.1).mpr
  intro same
  have impossible := classify_exact good quiet (valid.1 _ hc).1 same (beq_iff_eq.mp chosen)
  simp [holds] at impossible

theorem blockers_exact {b : Board} (good : Good b) {r : Propagation.Record} (quiet : head r = false)
    {t : Trial} (valid : ValidTrial b t) (full : complete r t = true) (a : Nat → Bool) :
    (blockers r t).eval a = true ↔ status b a r = true := by
  refine ⟨?_,blockers_sound good quiet valid a⟩
  intro ok
  obtain ⟨c,hc,same⟩ := valid.2.1 a
  have decided : (classify r c).isSome = true := List.all_eq_true.mp full c hc
  cases result : classify r c with
  | none => simp [result] at decided
  | some bit =>
    cases bit
    · have seen : c.1.map Std.Sat.Literal.negate ∈ blockers r t :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hc,by simp [result]⟩)
      exact ((negated_pin_clause ..).mp ((CNF.eval_eq_true_iff ..).mp ok _ seen) same).elim
    · exact classify_exact good quiet (valid.1 _ hc).1 same result

theorem summarize_exact {b : Board} {r : Propagation.Record} (good : Good b) (quiet : head r = false)
    {f : CNF Nat} (chosen : summarize (catalog b,r) = some f) (a : Nat → Bool) : f.eval a = true ↔ status b a r = true := by
  cases q : findTrial (catalog b,r) with
  | none => simp [summarize,q] at chosen
  | some t =>
    have eq : blockers r t = f := by simpa [summarize,q] using chosen
    have pick : (catalog b).find? (complete r) = some t := q
    rw [← eq]
    exact blockers_exact good quiet (catalog_valid (List.mem_of_find?_eq_some pick)) (List.find?_some pick) a

private theorem status_exact {b : Board} (good : Good b) (a : Nat → Bool) : eval b a = true ↔
    ∀ r ∈ denials b, status b a r = true := by
  rw [Envelope.live_exact good,Envelope.demands_exact]
  constructor
  · intro yes r used
    obtain ⟨hr,quiet⟩ := List.mem_filter.mp used
    unfold status
    cases h : r.2.eval (HornSAT.assignment (liveRules b a))
    · simp [yes r hr (by simpa using quiet) h]
    · simp
  · intro yes r hr quiet neg
    have good := yes r (List.mem_filter.mpr ⟨hr,by simp [quiet]⟩)
    simpa [status,neg] using good

theorem project_exact {b : Board} {f : CNF Nat} (good : Good b) (hit : project b = some f) (a : Nat → Bool) :
    f.eval a = true ↔ eval b a = true := by
  unfold project finish at hit
  split at hit
  · rename_i all
    cases hit
    rw [status_exact good]
    have val (r : Propagation.Record) (hr : r ∈ denials b) :
        ((summarize (catalog b,r)).getD []).eval a = true ↔ status b a r = true := by
      have yes : (summarize (catalog b,r)).isSome = true := List.all_eq_true.mp all _ (List.mem_map_of_mem hr)
      cases h : summarize (catalog b,r) with
      | none => simp [h] at yes
      | some g => exact summarize_exact good (by simpa using (List.mem_filter.mp hr).2) h a
    have flat : CNF.eval a ((summaries (b,catalog b)).flatMap fun t => t.getD []) = true ↔
        ∀ r ∈ denials b, ((summarize (catalog b,r)).getD []).eval a = true := by
      rw [CNF.eval_flatMap_eq_true_iff]
      exact List.forall_mem_map
    rw [flat]
    exact ⟨fun h r hr => (val r hr).mp (h r hr),fun h r hr => (val r hr).mpr (h r hr)⟩
  · simp at hit

theorem consequences_sound {b : Board} (good : Good b) (a : Nat → Bool) (model : eval b a = true) :
    (consequences (b,catalog b)).eval a = true := by
  rw [consequences,CNF.eval_flatMap_eq_true_iff]
  intro r hr
  rw [CNF.eval_flatMap_eq_true_iff]
  intro t ht
  exact blockers_sound good (by simpa using (List.mem_filter.mp hr).2) (catalog_valid ht) a ((status_exact good a).mp model _ hr)

private theorem blockers_width {b : Board} {t : Trial} (h : ValidTrial b t) (r : Propagation.Record) :
    ∀ c ∈ blockers r t, c.length ≤ 2 := by
  intro c hc
  obtain ⟨entry,mem,rfl⟩ := List.mem_map.mp hc
  simpa only [List.length_map] using (h.1 entry (List.mem_filter.mp mem).1).2

theorem consequences_width (b : Board) : ∀ c ∈ consequences (b,catalog b), c.length ≤ 2 := by
  intro c seen
  obtain ⟨r,_,inside⟩ := List.mem_flatMap.mp seen
  obtain ⟨t,ht,used⟩ := List.mem_flatMap.mp inside
  exact blockers_width (catalog_valid ht) r _ used

theorem project_shape {b : Board} {f : CNF Nat} (made : project b = some f) :
    (∀ c ∈ f, c.length ≤ 2) ∧ f.length ≤ 4*b.length := by
  have widthOne (r : Propagation.Record) : ∀ c ∈ (summarize (catalog b,r)).getD [], c.length ≤ 2 := by
    cases q : findTrial (catalog b,r) with
    | none => simp [summarize,q]
    | some t =>
      have pick : (catalog b).find? (complete r) = some t := q
      simpa [summarize,q] using blockers_width (catalog_valid (List.mem_of_find?_eq_some pick)) r
  have few (r : Propagation.Record) : ((summarize (catalog b,r)).getD []).length ≤ 4 := by
    cases q : findTrial (catalog b,r) with
    | none => simp [summarize,q]
    | some t =>
      have pick : (catalog b).find? (complete r) = some t := q
      have h := catalog_valid (List.mem_of_find?_eq_some pick)
      simpa [summarize,q,blockers] using (List.length_filter_le (fun c => classify r c == some false) t).trans h.2.2
  have count (xs : Board) : (xs.flatMap (fun r => (summarize (catalog b,r)).getD [])).length ≤ 4*xs.length := by
    induction xs with
    | nil => simp
    | cons r rs ih =>
      have out := few r
      simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_add,Nat.mul_one]
      omega
  unfold project finish at made
  split at made
  · cases made
    simp only [summaries,List.flatMap_map]
    refine ⟨?_,(count _).trans (Nat.mul_le_mul_left _ (List.length_filter_le _ _))⟩
    intro c hc
    obtain ⟨r,_,used⟩ := List.mem_flatMap.mp hc
    exact widthOne r _ used
  · simp at made

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PairDenials
