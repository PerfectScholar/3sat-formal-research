import ResidualIncidencePhaseIdentificationDirected

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs (eligiblePair)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact pivots)
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 19500
set_option maxHeartbeats 2200000

def anyCandidate (f : Rows) (x y : Nat) : Option Rule :=
  if eligiblePair f x y then
    let d := Contextual.context f x y
    if allows d.1 d.2 false then some (x,y,false)
    else if allows d.1 d.2 true then some (x,y,true) else none
  else none

def candidate (f : Rows) (x y : Nat) : Option Rule :=
  if x < y then anyCandidate f x y else none

def parent (f : Rows) (y : Nat) : Option Rule :=
  (pivots f).findSome? (fun x => candidate f x y)

def ordered (f : Rows) : List Nat := (pivots f).insertionSort (· ≤ ·)

def plan (f : Rows) : List Rule :=
  (ordered f).filterMap (parent f)

def targets (es : List Rule) : List Nat := es.map (fun e => e.2.1)

/-- Read a final value backwards through the sequence of overwrites. -/
def redirect (e : Rule) (reading : Literal Nat) : Literal Nat :=
  if reading.1 = e.2.1 then (e.1,signedValue e.2.2 reading.2) else reading

def address (es : List Rule) (v : Nat) : Literal Nat :=
  es.foldr redirect (v,false)

def table (es : List Rule) : List Rule := es.map (fun e => (e.2.1,address es e.2.1))

def lookup (t : List Rule) (v : Nat) : Literal Nat :=
  ((t.find? fun entry => entry.1 == v).map Prod.snd).getD (v,false)

def rewrite (es : List Rule) (f : Rows) : Rows :=
  let t := table es
  (SignedPropagationSubstitution.rewrite (lookup t) f).dedup

def batch (f : Rows) : Rows := rewrite (plan f) f

def solve (f : Rows) : Option Bool :=
  (Contextual.solve f).orElse fun _ => if narrow f then Contextual.solve (batch f) else none

theorem anyCandidate_spec {f : Rows} {x y : Nat} {e : Rule} (found : anyCandidate f x y = some e) :
    e.1 = x ∧ e.2.1 = y ∧ x ≠ y ∧ Safe f e ∧ x ∈ f.vars ∧ y ∈ f.vars := by
  unfold anyCandidate at found
  split at found
  next eligible =>
    have parsed : ((narrow f = true ∧ x ≠ y) ∧ x ∈ f.vars) ∧ y ∈ f.vars := by
      simpa only [eligiblePair,Bool.and_eq_true_iff,List.contains_iff_mem,bne_iff_ne] using eligible
    have narrowF := (narrow_exact _).mp parsed.1.1.1
    dsimp only [] at found
    split at found
    next yes =>
      cases found
      exact ⟨rfl,rfl,parsed.1.1.2,certifies_safe narrowF parsed.1.1.2 yes,parsed.1.2,parsed.2⟩
    next =>
      split at found
      next yes =>
        cases found
        exact ⟨rfl,rfl,parsed.1.1.2,certifies_safe narrowF parsed.1.1.2 yes,parsed.1.2,parsed.2⟩
      next => cases found
  next => cases found

private theorem candidate_spec {f : Rows} {x y : Nat} {e : Rule} (found : candidate f x y = some e) :
    e.1 = x ∧ e.2.1 = y ∧ x < y ∧ Safe f e ∧ x ∈ f.vars ∧ y ∈ f.vars := by
  unfold candidate at found
  split at found
  next smaller =>
    obtain ⟨hx,hy,_,safe,left,right⟩ := anyCandidate_spec found
    exact ⟨hx,hy,smaller,safe,left,right⟩
  next => cases found

private theorem parent_spec {f : Rows} {y : Nat} {e : Rule} (hit : parent f y = some e) :
    e.2.1 = y ∧ e.1 < e.2.1 ∧ Safe f e ∧ e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars := by
  obtain ⟨_,x,_,_,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  obtain ⟨hx,hy,hlt,hs,hx',hy'⟩ := candidate_spec found
  exact ⟨hy,by simpa only [hx,hy] using hlt,hs,hx.symm ▸ hx',hy.symm ▸ hy'⟩

theorem plan_sound (f : Rows) :
    (∀ e ∈ plan f, e.1 < e.2.1 ∧ Safe f e ∧ e.1 ∈ f.vars ∧ e.2.1 ∈ f.vars) ∧
      (plan f).Pairwise (fun l r => l.2.1 ≤ r.2.1) := by
  refine ⟨?_,?_⟩
  · intro e used
    obtain ⟨y,_,hit⟩ := List.mem_filterMap.mp used
    exact (parent_spec hit).2
  · unfold plan
    rw [List.pairwise_filterMap]
    apply (List.pairwise_insertionSort (· ≤ ·) (pivots f)).imp
    intro x y down r found s seen
    rw [(parent_spec found).1,(parent_spec seen).1]
    exact down

theorem plan_topological (f : Rows) :
    (∀ e ∈ plan f,e.1 ≠ e.2.1) ∧ (plan f).Pairwise (fun l r => l.1 ≠ r.2.1) := by
  obtain ⟨edges,ordered⟩ := plan_sound f
  refine ⟨fun e he => Nat.ne_of_lt (edges e he).1,?_⟩
  apply ordered.imp_of_mem
  intro e r he _ lower
  exact Nat.ne_of_lt ((edges e he).1.trans_le lower)

def repair (es : List Rule) (a : Nat → Bool) : Nat → Bool :=
  es.foldl (fun b e => move e b) a

private theorem redirect_value (e : Rule) (a : Nat → Bool) (r : Literal Nat) :
    signedValue (move e a r.1) r.2 = signedValue (a (redirect e r).1) (redirect e r).2 := by
  by_cases h : r.1 = e.2.1
  · simp only [move,redirect,h,ite_true,Function.update_self]
    cases a e.1 <;> cases e.2.2 <;> cases r.2 <;> rfl
  · simp [move,redirect,h,Function.update_of_ne]

theorem address_repairs (es : List Rule) (a : Nat → Bool) :
    SignedPropagationSubstitution.restore (address es) a = repair es a := by
  induction es generalizing a with
  | nil => funext v; simp [address,repair,SignedPropagationSubstitution.restore,signedValue]
  | cons e rest ih =>
    change SignedPropagationSubstitution.restore (address (e :: rest)) a = repair rest (move e a)
    rw [← ih]
    funext v
    exact (redirect_value e a (address rest v)).symm

private theorem repair_safe {f : Rows} {es : List Rule} (accepted : ∀ e ∈ es, Safe f e)
    {a : Nat → Bool} (model : f.eval a = true) : f.eval (repair es a) = true := by
  induction es generalizing a with
  | nil => exact model
  | cons e rest ih =>
    exact ih (fun r hr => accepted r (List.mem_cons_of_mem _ hr))
      (accepted e (by simp) a model)

theorem address_avoids {es : List Rule} (apart : ∀ e ∈ es,e.1 ≠ e.2.1)
    (sorted : es.Pairwise (fun l r => l.1 ≠ r.2.1)) (v : Nat) :
    (address es v).1 ∉ targets es := by
  induction es with
  | nil => simp [targets]
  | cons e rest ih =>
    obtain ⟨before,later⟩ := List.pairwise_cons.mp sorted
    have keep := ih (fun r hr => apart r (List.mem_cons_of_mem _ hr)) later
    have separate := apart e (by simp)
    rw [targets,List.map_cons,List.mem_cons]
    intro hit
    change (redirect e (address rest v)).1 = e.2.1 ∨ (redirect e (address rest v)).1 ∈ targets rest at hit
    by_cases h : (address rest v).1 = e.2.1
    · simp only [redirect,h,ite_true] at hit
      rcases hit with eq | found
      · exact separate eq
      · obtain ⟨look,used,eq⟩ := List.mem_map.mp found
        exact (before look used) eq.symm
    · simp only [redirect,h,ite_false] at hit
      exact hit.elim id keep

theorem address_keeps (es : List Rule) (v : Nat) (notTarget : v ∉ targets es) :
    address es v = (v,false) := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have apart : v ≠ e.2.1 := fun h => notTarget (List.mem_cons.mpr (.inl h))
    have later : v ∉ targets rest := fun h => notTarget (List.mem_cons_of_mem _ h)
    change redirect e (address rest v) = _
    simp [redirect,ih later,apart]

private theorem address_names (es : List Rule) (v : Nat) :
    (address es v).1 = v ∨ ∃ e ∈ es,(address es v).1 = e.1 := by
  induction es with
  | nil => exact Or.inl rfl
  | cons e rest ih =>
    change (redirect e (address rest v)).1 = v ∨ ∃ r ∈ e :: rest,(redirect e (address rest v)).1 = r.1
    by_cases h : (address rest v).1 = e.2.1
    · exact Or.inr ⟨e,by simp,by simp [redirect,h]⟩
    · simp only [redirect,h,ite_false]
      exact ih.imp id (fun ⟨r,hr,eq⟩ => ⟨r,List.mem_cons_of_mem _ hr,eq⟩)

theorem lookup_exact (es : List Rule) (v : Nat) : lookup (table es) v = address es v := by
  cases found : (table es).find? (fun e => e.1 == v) with
  | none =>
    have notTarget : v ∉ targets es := by
      intro used
      obtain ⟨e,he,same⟩ := List.mem_map.mp used
      have here : (e.2.1,address es e.2.1) ∈ table es := List.mem_map_of_mem he
      exact (List.find?_eq_none.mp found _ here) (by simp [same])
    simpa [lookup,found] using (address_keeps es v notTarget).symm
  | some entry =>
    have inside : entry ∈ table es := List.mem_of_find?_eq_some found
    have key : entry.1 = v := beq_iff_eq.mp (List.find?_some (p := fun e : Rule => e.1 == v) found)
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp inside
    simpa [lookup,found] using congrArg (address es) key

theorem rewrite_eval (es : List Rule) (f : Rows) (a : Nat → Bool) :
    (rewrite es f).eval a = f.eval (repair es a) := by
  have mapping : lookup (table es) = address es := funext (lookup_exact es)
  rw [← address_repairs es a,← mapping,← SignedPropagationSubstitution.rewrite_eval]
  apply Bool.eq_iff_iff.mpr
  simp [rewrite,CNF.eval_eq_true_iff]

theorem rewrite_projects {f : Rows} {es : List Rule}
    (apart : ∀ e ∈ es,e.1 ≠ e.2.1) (accepted : ∀ e ∈ es,Safe f e)
    (sorted : es.Pairwise (fun l r => l.1 ≠ r.2.1)) (a : Nat → Bool) :
    (rewrite es f).eval a = true ↔
      ∃ b,f.eval b = true ∧ ∀ v, v ∉ targets es → b v = a v := by
  constructor
  · intro yes
    refine ⟨repair es a,(rewrite_eval es f a).symm.trans yes,?_⟩
    intro v off
    rw [← address_repairs]
    simp [SignedPropagationSubstitution.restore,address_keeps es v off,signedValue]
  · rintro ⟨b,yes,agree⟩
    have same : repair es b = repair es a := by
      rw [← address_repairs es b,← address_repairs es a]
      funext v
      simp only [SignedPropagationSubstitution.restore,
        agree _ (address_avoids apart sorted v)]
    rw [rewrite_eval,← same]
    exact repair_safe accepted yes

theorem rewrite_support {f : Rows} {es : List Rule}
    (within : ∀ e ∈ es,e.1 ∈ f.vars) (apart : ∀ e ∈ es,e.1 ≠ e.2.1)
    (sorted : es.Pairwise (fun l r => l.1 ≠ r.2.1)) {v : Nat}
    (used : v ∈ (rewrite es f).vars) : v ∈ f.vars ∧ v ∉ targets es := by
  obtain ⟨r,hr,sign,lit⟩ := CNF.mem_vars.mp used
  have prior : r ∈ SignedPropagationSubstitution.rewrite (lookup (table es)) f :=
    List.mem_dedup.mp hr
  obtain ⟨row,hrow,rfl⟩ := List.mem_map.mp (List.mem_filter.mp prior).1
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp lit
  have rekey : (address es l.1).1 = v := by
    simpa only [SignedPropagationSubstitution.rename,lookup_exact] using congrArg Prod.fst eq
  have fresh : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨row,hrow,l.2,by simpa only [Prod.mk.eta] using hl⟩
  have live : (address es l.1).1 ∈ f.vars := by
    rcases address_names es l.1 with same | ⟨e,he,eq⟩
    · rwa [same]
    · rw [eq]
      exact within e he
  exact ⟨rekey ▸ live,rekey ▸ address_avoids apart sorted l.1⟩

theorem batch_projects (f : Rows) (a : Nat → Bool) :
    (batch f).eval a = true ↔
      ∃ b,f.eval b = true ∧ ∀ v, v ∉ targets (plan f) → b v = a v := by
  obtain ⟨apart,order⟩ := plan_topological f
  exact rewrite_projects apart (fun e he => ((plan_sound f).1 e he).2.1) order a

theorem batch_support (f : Rows) {v : Nat} (used : v ∈ (batch f).vars) :
    v ∈ f.vars ∧ v ∉ targets (plan f) := by
  obtain ⟨apart,order⟩ := plan_topological f
  exact rewrite_support (fun e he => ((plan_sound f).1 e he).2.2.1) apart order used

theorem batch_size (f : Rows) :
    (batch f).length ≤ f.length ∧ (batch f).numVars + (targets (plan f)).toFinset.card ≤ f.numVars := by
  constructor
  · exact (List.dedup_sublist _).length_le.trans (SignedPropagationSubstitution.rewrite_length _ _)
  · let keep := (batch f).vars.toFinset
    let gone := (targets (plan f)).toFinset
    have omitted (v : Nat) (want : v ∈ gone) : v ∈ f.vars := by
      obtain ⟨e,used,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp want)
      exact eq ▸ ((plan_sound f).1 e used).2.2.2
    have apart : Disjoint keep gone := by
      rw [Finset.disjoint_left]
      intro v left right
      exact (batch_support f (List.mem_toFinset.mp left)).2 (List.mem_toFinset.mp right)
    have contained : keep ∪ gone ⊆ f.vars.toFinset := by
      intro v used
      exact List.mem_toFinset.mpr ((Finset.mem_union.mp used).elim
        (fun h => (batch_support f (List.mem_toFinset.mp h)).1) (omitted v))
    have room := Finset.card_le_card contained
    rw [Finset.card_union_of_disjoint apart] at room
    exact room

theorem batch_width {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ batch f,r.length ≤ 3 :=
  fun r used => SignedPropagationSubstitution.rewrite_width _ _ _ width r (List.mem_dedup.mp used)

theorem batch_exact {f : Rows} (width : ∀ r ∈ f,r.length ≤ 3) : batch f ∈ ThreeSAT ↔ f ∈ ThreeSAT := by
  change ((∀ r ∈ batch f,r.length ≤ 3) ∧ (batch f).Satisfiable) ↔
    ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
  rw [and_iff_right (batch_width width),and_iff_right width]
  constructor
  · rintro ⟨a,model⟩
    obtain ⟨b,h,_⟩ := (batch_projects f a).mp model
    exact ⟨b,h⟩
  · rintro ⟨a,model⟩
    exact ⟨a,(batch_projects f a).mpr ⟨a,model,fun _ _ => rfl⟩⟩

theorem keeps_verdict {f : Rows} {b : Bool} (hit : Contextual.solve f = some b) :
    solve f = some b := by simp [solve,hit]

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases early : Contextual.solve f with
  | some old =>
    have same : old = b := by simpa [solve,early] using hit
    exact same ▸ Contextual.solve_exact early
  | none =>
    by_cases wide : narrow f = true
    · have answer : Contextual.solve (batch f) = some b := by simpa [solve,early,wide] using hit
      exact (Contextual.solve_exact answer).trans (batch_exact ((narrow_exact _).mp wide))
    · simp [solve,early,wide] at hit

#print axioms anyCandidate_spec
#print axioms plan_sound
#print axioms plan_topological
#print axioms address_repairs
#print axioms address_avoids
#print axioms lookup_exact
#print axioms rewrite_projects
#print axioms batch_support
#print axioms batch_size
#print axioms batch_projects
#print axioms solve_exact

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed
