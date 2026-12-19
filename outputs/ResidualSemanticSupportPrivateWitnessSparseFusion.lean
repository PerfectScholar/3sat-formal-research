import ResidualSemanticSupportPrivateWitnessConnectorJoinEntry

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open TwoTerminal (Names)
open Join (Factor Board Holds Models Satisfiable)

set_option maxHeartbeats 1950000
set_option maxRecDepth 18500

abbrev Signature := Names × Names
abbrev Pair := Factor × Factor

def restrict (scope trueNames : Names) : Names := scope.filter trueNames.contains

theorem restrict_reads (scope trueNames : Names) (v : Nat) :
    (restrict scope trueNames).contains v = (scope.contains v && trueNames.contains v) := by
  apply Bool.eq_iff_iff.mpr
  simp [restrict]

theorem restrict_eq_iff {scope x y : Names} :
    restrict scope x = restrict scope y ↔ ∀ v ∈ scope,x.contains v = y.contains v := by
  constructor
  · intro h v hv
    have eq := congrArg (fun ns : Names => ns.contains v) h
    simpa only [restrict_reads,List.contains_iff_mem.mpr hv,Bool.true_and] using eq
  · exact List.filter_congr

def shared (l r : Factor) : Names := restrict l.1.dedup r.1

theorem mem_shared {l r : Factor} {v : Nat} : v ∈ shared l r ↔ v ∈ l.1 ∧ v ∈ r.1 := by
  simp [shared,restrict]

def fragments (overlap visible : Names) (t : Factor) : List Signature :=
  let own := restrict visible t.1
  (t.2.map (fun w => (restrict overlap w,restrict own w))).dedup

theorem fragment_exact {overlap visible : Names} {t : Factor} {s : Signature} :
    s ∈ fragments overlap visible t ↔
    ∃ w ∈ t.2,(restrict overlap w,restrict (restrict visible t.1) w) = s := by
  simp only [fragments,List.mem_dedup,List.mem_map]

def stitch (visible leftScope left right : Names) : Names :=
  visible.filter (fun v => if leftScope.contains v then left.contains v else right.contains v)

theorem stitch_reads {visible leftScope left right : Names} {v : Nat} (live : v ∈ visible) :
    (stitch visible leftScope left right).contains v =
      if v ∈ leftScope then left.contains v else right.contains v := by
  apply Bool.eq_iff_iff.mpr
  by_cases on : v ∈ leftScope <;> simp [stitch,live,on]

def combine (visible leftScope : Names) (ls rs : List Signature) : List Names :=
  (ls.flatMap (fun l => (rs.filter (fun r => r.1 == l.1)).map
    (fun r => stitch visible leftScope l.2 r.2))).dedup

theorem mem_combine {visible leftScope : Names} {ls rs : List Signature} {w : Names} :
    w ∈ combine visible leftScope ls rs ↔
      ∃ l ∈ ls,∃ r ∈ rs,r.1 = l.1 ∧ stitch visible leftScope l.2 r.2 = w := by
  simp only [combine,List.mem_dedup,List.mem_flatMap,List.mem_map,List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨l,hl,r,⟨hr,eq⟩,seen⟩
    exact ⟨l,hl,r,hr,eq,seen⟩
  · rintro ⟨l,hl,r,hr,eq,seen⟩
    exact ⟨l,hl,r,⟨hr,eq⟩,seen⟩

def matchedCount (ls rs : List Signature) : Nat :=
  (ls.map (fun l => (rs.filter (fun r => r.1 == l.1)).length)).sum

theorem fragments_count (visible overlap : Names) (t : Factor) :
    (fragments overlap visible t).length ≤ t.2.length := by
  unfold fragments
  exact (List.dedup_sublist _).length_le.trans_eq (List.length_map _)

theorem combine_count (visible leftScope : Names) (ls rs : List Signature) :
    (combine visible leftScope ls rs).length ≤ matchedCount ls rs := by
  unfold combine matchedCount
  refine (List.dedup_sublist _).length_le.trans_eq ?_
  simp [List.length_flatMap]

theorem matched_count_le_product (ls rs : List Signature) :
    matchedCount ls rs ≤ ls.length * rs.length := by
  have comparison : (ls.map (fun l => (rs.filter (fun r => r.1 == l.1)).length)).sum ≤
      (ls.map (fun _ => rs.length)).sum :=
    List.sum_le_sum (fun l _ => List.length_filter_le _ _)
  simpa [matchedCount,List.map_const',List.sum_replicate,Nat.mul_comm] using comparison

def fuse (visible : Names) (p : Pair) : Factor :=
  let overlap := shared p.1 p.2
  let left := fragments overlap visible p.1
  let right := fragments overlap visible p.2
  (visible,combine visible p.1.1 left right)

theorem fuse_words {visible : Names} {l r : Factor} {w : Names} :
    w ∈ (fuse visible (l,r)).2 ↔ ∃ x ∈ l.2,∃ y ∈ r.2,
      (∀ v ∈ l.1,v ∈ r.1 → x.contains v = y.contains v) ∧
      stitch visible l.1 (restrict (restrict visible l.1) x) (restrict (restrict visible r.1) y) = w := by
  change w ∈ combine visible l.1 (fragments (shared l r) visible l) (fragments (shared l r) visible r) ↔ _
  rw [mem_combine]
  constructor
  · rintro ⟨a,memA,b,memB,link,found⟩
    obtain ⟨x,hx,rfl⟩ := fragment_exact.mp memA
    obtain ⟨y,hy,rfl⟩ := fragment_exact.mp memB
    refine ⟨x,hx,y,hy,fun v vl vr => (restrict_eq_iff.mp link.symm v (mem_shared.mpr ⟨vl,vr⟩)),found⟩
  · rintro ⟨x,hx,y,hy,agree,found⟩
    refine ⟨_,fragment_exact.mpr ⟨x,hx,rfl⟩,_,fragment_exact.mpr ⟨y,hy,rfl⟩,?_,found⟩
    exact (restrict_eq_iff.mpr (fun v hv => agree v (mem_shared.mp hv).1 (mem_shared.mp hv).2)).symm

private theorem reads_visible {visible scope w : Names} {v : Nat} (live : v ∈ visible) (inside : v ∈ scope) :
    (restrict (restrict visible scope) w).contains v = w.contains v := by
  simp only [restrict_reads,List.contains_iff_mem.mpr live,List.contains_iff_mem.mpr inside,Bool.true_and]

theorem fuse_exact {scope : Names} {l r : Factor} (insideScope : ∀ v ∈ scope,v ∈ l.1 ∨ v ∈ r.1) (a : Nat → Bool) :
    Holds a (fuse scope (l,r)) ↔ ∃ b : Nat → Bool,(∀ v ∈ scope,b v = a v) ∧ Holds b l ∧ Holds b r := by
  constructor
  · rintro ⟨q,stored,same⟩
    obtain ⟨x,hx,y,hy,both,rfl⟩ := fuse_words.mp stored
    let b (v : Nat) := if v ∈ l.1 then x.contains v else if v ∈ r.1 then y.contains v else a v
    refine ⟨b,?_,⟨x,hx,fun v hv => ite_eq_left hv⟩,⟨y,hy,?_⟩⟩
    · intro v port
      have eq := same v port
      change a v = (stitch scope l.1 (restrict (restrict scope l.1) x)
        (restrict (restrict scope r.1) y)).contains v at eq
      rw [stitch_reads port] at eq
      by_cases on : v ∈ l.1
      · simp only [on,ite_true,reads_visible port on] at eq
        exact (ite_eq_left on).trans eq.symm
      · have atRight := (insideScope v port).resolve_left on
        simp only [on,ite_false,reads_visible port atRight] at eq
        simpa [b,on,atRight] using eq.symm
    · intro v vr
      by_cases on : v ∈ l.1
      · simpa [b,on] using both v on vr
      · simp [b,on,vr]
  · rintro ⟨b,same,⟨x,hx,lReads⟩,⟨y,hy,rReads⟩⟩
    have agrees (v : Nat) (vl : v ∈ l.1) (vr : v ∈ r.1) :
        x.contains v = y.contains v := (lReads v vl).symm.trans (rReads v vr)
    refine ⟨_,fuse_words.mpr ⟨x,hx,y,hy,agrees,rfl⟩,?_⟩
    intro v port
    change v ∈ scope at port
    rw [stitch_reads port]
    by_cases on : v ∈ l.1
    · rw [ite_eq_left on,reads_visible port on]
      exact (same v port).symm.trans (lReads v on)
    · have atRight := (insideScope v port).resolve_left on
      rw [ite_eq_right on,reads_visible port atRight]
      exact (same v port).symm.trans (rReads v atRight)

def rest (ts : Board) (p : Pair) : Board := Join.remainder (Join.remainder ts p.1) p.2

theorem mem_rest {ts : Board} {p : Pair} {t : Factor} :
    t ∈ rest ts p ↔ t ∈ ts ∧ t ≠ p.1 ∧ t ≠ p.2 := by
  simp only [rest,Join.mem_remainder,and_assoc]

def boundary (ts : Board) (p : Pair) : Names :=
  Join.common (p.1.1 ++ p.2.1).dedup (rest ts p)

theorem mem_boundary {ts : Board} {p : Pair} {v : Nat} :
    v ∈ boundary ts p ↔ (v ∈ p.1.1 ∨ v ∈ p.2.1) ∧ ∃ t ∈ rest ts p,v ∈ t.1 := by
  simp only [boundary,Join.mem_common,List.mem_dedup,List.mem_append]

def replace (ts : Board) (p : Pair) : Board := fuse (boundary ts p) p :: rest ts p

theorem replace_exact {ts : Board} {p : Pair} (lLive : p.1 ∈ ts) (rLive : p.2 ∈ ts) (a : Nat → Bool) :
    Models (replace ts p) a ↔ ∃ b : Nat → Bool,
      (∀ t ∈ rest ts p,∀ v ∈ t.1,b v = a v) ∧ Models ts b := by
  have within (v : Nat) (live : v ∈ boundary ts p) : v ∈ p.1.1 ∨ v ∈ p.2.1 :=
    (mem_boundary.mp live).1
  constructor
  · intro ready
    have summary := ready _ List.mem_cons_self
    obtain ⟨c,ports,left,right⟩ := (fuse_exact within a).mp summary
    let b (v : Nat) := if v ∈ p.1.1 ∨ v ∈ p.2.1 then c v else a v
    have out (t : Factor) (ht : t ∈ rest ts p) (v : Nat) (reads : v ∈ t.1) : b v = a v := by
      by_cases on : v ∈ p.1.1 ∨ v ∈ p.2.1
      · exact (ite_eq_left on).trans (ports v (mem_boundary.mpr ⟨on,t,ht,reads⟩))
      · exact ite_eq_right on
    refine ⟨b,out,?_⟩
    intro t used
    by_cases isLeft : t = p.1
    · subst t
      obtain ⟨w,hw,read⟩ := left
      exact ⟨w,hw,fun v vl => (ite_eq_left (Or.inl vl)).trans (read v vl)⟩
    · by_cases isRight : t = p.2
      · subst t
        obtain ⟨w,hw,read⟩ := right
        exact ⟨w,hw,fun v vr => (ite_eq_left (Or.inr vr)).trans (read v vr)⟩
      · have seen : t ∈ rest ts p := mem_rest.mpr ⟨used,isLeft,isRight⟩
        obtain ⟨w,hw,read⟩ := ready t (List.mem_cons_of_mem _ seen)
        exact ⟨w,hw,fun v hv => (out t seen v hv).trans (read v hv)⟩
  · rintro ⟨b,same,ready⟩ t used
    rcases List.mem_cons.mp used with rfl | tail
    · refine (fuse_exact within a).mpr ⟨b,?_,ready _ lLive,ready _ rLive⟩
      intro v hv
      obtain ⟨_,u,hu,read⟩ := mem_boundary.mp hv
      exact same u hu v read
    · obtain ⟨w,hw,read⟩ := ready t (mem_rest.mp tail).1
      exact ⟨w,hw,fun v hv => (same t tail v hv).symm.trans (read v hv)⟩

theorem replace_sat {ts : Board} {p : Pair} (lLive : p.1 ∈ ts) (rLive : p.2 ∈ ts) :
    Satisfiable (replace ts p) ↔ Satisfiable ts := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,valid⟩ := (replace_exact lLive rLive a).mp h
    exact ⟨b,valid⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(replace_exact lLive rLive a).mpr ⟨a,fun _ _ _ _ => rfl,h⟩⟩

def offer (ts : Board) (p : Pair) : Option Board :=
  if p.1 == p.2 || (shared p.1 p.2).isEmpty then none
  else
    let next := replace ts p
    if (Join.encBoard next).length ≤ (Join.encBoard ts).length then some next else none

theorem offer_result {ts us : Board} {p : Pair} (h : offer ts p = some us) :
    p.1 ≠ p.2 ∧ replace ts p = us ∧ (Join.encBoard us).length ≤ (Join.encBoard ts).length := by
  unfold offer at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i notSkip
    split at h
    · rename_i bound
      cases Option.some.inj h
      refine ⟨fun eq => notSkip (by simp [eq]),rfl,bound⟩
    · contradiction

def step (ts : Board) : Option Board :=
  (Join.step ts).orElse (fun _ => (Join.pairs ts).findSome? (offer ts))

theorem step_properties {ts us : Board} (h : step ts = some us) :
    (Satisfiable us ↔ Satisfiable ts) ∧ (Join.encBoard us).length ≤ (Join.encBoard ts).length := by
  cases earlier : Join.step ts with
  | some old =>
    have eq : old = us := by simpa [step,earlier] using h
    subst old
    refine ⟨Join.step_exact earlier,?_⟩
    obtain ⟨_,_,_,_,hit⟩ := Join.step_found earlier
    exact Join.trial_bits hit
  | none =>
    have new : (Join.pairs ts).findSome? (offer ts) = some us := by simpa [step,earlier] using h
    obtain ⟨before,p,after,listed,hit,_⟩ := List.findSome?_eq_some_iff.mp new
    obtain ⟨l,r⟩ := p
    have occurs : (l,r) ∈ Join.pairs ts := by rw [listed]; simp
    obtain ⟨lh,rh⟩ := Join.mem_pairs.mp occurs
    obtain ⟨_,same,cap⟩ := offer_result hit
    exact ⟨same ▸ replace_sat lh rh,cap⟩

theorem replace_shorter {ts : Board} {p : Pair} (left : p.1 ∈ ts) (right : p.2 ∈ ts)
    (distinct : p.1 ≠ p.2) : (replace ts p).length < ts.length := by
  have offLeft : (Join.remainder ts p.1).length < ts.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p.1,left,by simp⟩
  have rightLives : p.2 ∈ Join.remainder ts p.1 :=
    Join.mem_remainder.mpr ⟨right,Ne.symm distinct⟩
  have offRight : (rest ts p).length < (Join.remainder ts p.1).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨p.2,rightLives,by simp⟩
  change (rest ts p).length + 1 < ts.length
  omega

theorem step_shorter {ts us : Board} (hit : step ts = some us) : us.length < ts.length := by
  cases earlier : Join.step ts with
  | some old =>
    have eq : old = us := by simpa [step,earlier] using hit
    exact eq ▸ Join.step_shorter earlier
  | none =>
    have new : (Join.pairs ts).findSome? (offer ts) = some us := by simpa [step,earlier] using hit
    obtain ⟨before,p,after,listed,offered,_⟩ := List.findSome?_eq_some_iff.mp new
    obtain ⟨l,r⟩ := p
    have occurs : (l,r) ∈ Join.pairs ts := by rw [listed]; simp
    obtain ⟨lh,rh⟩ := Join.mem_pairs.mp occurs
    obtain ⟨different,same,_⟩ := offer_result offered
    exact same ▸ replace_shorter lh rh different

def advance (ts : Board) : Board := (step ts).getD ts
def run (ts : Board) : Board := (advance^[ts.length]) ts
def solve (ts : Board) : Option Bool := Join.finish (run ts)

theorem advance_preserves (ts : Board) :
    (Satisfiable (advance ts) ↔ Satisfiable ts) ∧
      (Join.encBoard (advance ts)).length ≤ (Join.encBoard ts).length := by
  cases h : step ts with
  | none => simp [advance,h]
  | some us => simpa [advance,h] using step_properties h

theorem run_exact (ts : Board) : Satisfiable (run ts) ↔ Satisfiable ts := by
  have keep (n : Nat) : Satisfiable ((advance^[n]) ts) ↔ Satisfiable ts := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',(advance_preserves _).1,ih]
  exact keep _

theorem advance_fixed_of_budget {n : Nat} {ts : Board} (fits : ts.length ≤ n) :
    advance ((advance^[n]) ts) = (advance^[n]) ts := by
  induction n generalizing ts with
  | zero =>
    cases ts with
    | nil => rfl
    | cons t rest => simp at fits
  | succ n ih =>
    cases h : step ts with
    | none =>
      have same : advance ts = ts := by simp [advance,h]
      have all (m : Nat) : (advance^[m]) ts = ts := by
        induction m with
        | zero => rfl
        | succ m done => rw [Function.iterate_succ_apply',done,same]
      rw [all,same]
    | some us =>
      have small := step_shorter h
      have desc : advance ts = us := by simp [advance,h]
      rw [Function.iterate_succ_apply,desc]
      exact ih (by omega)

theorem run_fixed (ts : Board) : step (run ts) = none := by
  have fixed := advance_fixed_of_budget (ts := ts) (Nat.le_refl _)
  change advance (run ts) = run ts at fixed
  cases h : step (run ts) with
  | none => rfl
  | some us =>
    have eq : us = run ts := by simpa [advance,h] using fixed
    have lt := step_shorter h
    simp [eq] at lt

theorem solve_exact {ts : Board} {b : Bool} (known : solve ts = some b) :
    b = true ↔ Satisfiable ts := (Join.finish_exact known).trans (run_exact ts)

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse
