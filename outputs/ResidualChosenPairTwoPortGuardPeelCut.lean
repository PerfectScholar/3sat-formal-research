import ResidualChosenPairTwoPortGuardPeel

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.Cofactor
open BinaryTorsoPath.TwoCut (Pins Bits Query admits assignment regions)
open TwoTerminal (Names outsideRows mem_local mem_outside)
open TwoTerminal.SignedIncidence.Components (discover_mem)
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination (narrow narrow_exact)

set_option maxRecDepth 19500
set_option maxHeartbeats 2400000
attribute [local irreducible] summarize PhaseMerge.solve narrow

abbrev Parities := Bool × Bool

def allows (p : Pins) (g : Rows) (want : Bool) : Bool :=
  TwoTerminal.bits.any fun b => ((b.1 ^^ b.2) == want) && g.eval (assignment p b)

def guardParities (q : Query) : Parities :=
  let g := BinaryTorsoPath.TwoCut.guard q
  let atPhase (b : Bits) := g.eval (assignment q.2 b)
  (atPhase (false,false) || atPhase (true,true),atPhase (false,true) || atPhase (true,false))

theorem guardParities_exact (q : Query) :
    guardParities q = (allows q.2 (BinaryTorsoPath.TwoCut.guard q) false,
      allows q.2 (BinaryTorsoPath.TwoCut.guard q) true) := by
  simp [guardParities,allows,TwoTerminal.bits]

def acceptsAt (parities : Parities) (status : Profile) : Bool :=
  status.elim false fun r => r.elim true fun bit => if bit then !parities.1 else !parities.2

def selected (q : Query) : List Names :=
  let parities := guardParities q
  (regions q).filter fun inside => acceptsAt parities (summarize (TwoTerminal.localRows q.1 inside,q.2))

def cut (q : Query) : Rows := outsideRows q.1 (selected q).flatten

theorem region_inside {q : Query} {s : Names} (region : s ∈ regions q) :
    s ⊆ (BinaryTorsoPath.TwoCut.hidden q).2 := by
  intro v hv
  exact (Blocks.mem_active.mp (Blocks.block_scope (discover_mem.mp region) hv)).2

theorem guard_vars {q : Query} {v : Nat} (used : v ∈ (BinaryTorsoPath.TwoCut.guard q).vars) : v = q.2.1 ∨ v = q.2.2 := by
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp used
  have out := mem_outside.mp hr
  have seen : v ∈ q.1.distinctVars := CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,out.1,b,lit⟩)
  by_cases left : v = q.2.1
  · exact Or.inl left
  · by_cases right : v = q.2.2
    · exact Or.inr right
    · exact (out.2 _ lit ((BinaryTorsoPath.TwoCut.hidden_exact q v).mpr ⟨seen,left,right⟩)).elim

theorem guardSub (q : Query) : BinaryTorsoPath.TwoCut.guard q ⊆ q.1 := fun _ h => (mem_outside.mp h).1

theorem acceptsAt_sound {p : Pins} {g : Rows} {status : Profile} {b : Bits}
    (yes : acceptsAt (allows p g false,allows p g true) status = true)
    (model : g.eval (assignment p b) = true) :
    phaseOK status b = true := by
  have actual : allows p g (b.1 ^^ b.2) = true :=
    List.any_eq_true.mpr ⟨b,TwoTerminal.bits_complete ..,Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,model⟩⟩
  cases status with
  | none => cases yes
  | some inner =>
    cases inner with
    | none => rfl
    | some forced =>
      by_cases matchBit : (b.1 ^^ b.2) = forced
      · exact beq_iff_eq.mpr matchBit
      · cases forced <;> cases found : (b.1 ^^ b.2) <;>
          simp_all only [acceptsAt,Option.elim_some,Bool.false_eq_true,ite_true,ite_false,Bool.not_true]

theorem shared_guard_model {q : Query} {a : Nat → Bool} (yes : (BinaryTorsoPath.TwoCut.guard q).eval a = true) :
    (BinaryTorsoPath.TwoCut.guard q).eval (assignment q.2 (a q.2.1,a q.2.2)) = true := by
  apply (CNF.eval_congr (τ := a) ?_).trans yes
  intro v used
  rcases guard_vars used with left | right
  · rw [left]
    simp [assignment]
  · rw [right]
    by_cases same : q.2.2 = q.2.1
    · simp [assignment,same]
    · simp [assignment,same]

def Under (g f : Rows) (inside : Names) : Prop :=
  ∀ a : Nat → Bool, g.eval a = true →
    ∃ b : Nat → Bool,(∀ v ∉ inside,b v = a v) ∧ (TwoTerminal.localRows f inside).eval b = true

theorem region_under {q : Query} {inside : Names} (region : inside ∈ regions q)
    (extendPort : ∀ a : Nat → Bool, (BinaryTorsoPath.TwoCut.guard q).eval a = true →
      admits (TwoTerminal.localRows q.1 inside,q.2) (a q.2.1,a q.2.2)) :
    Under (BinaryTorsoPath.TwoCut.guard q) q.1 inside := by
  classical
  intro a yes
  obtain ⟨model,localModel,left,right⟩ := extendPort a yes
  let w (v : Nat) := if v ∈ inside then model v else a v
  refine ⟨w,fun v h => by simp [w,h],?_⟩
  apply (CNF.eval_congr (τ := model) ?_).trans localModel
  intro v hv
  obtain ⟨r,hr,b,lit⟩ := CNF.mem_vars.mp hv
  by_cases insideV : v ∈ inside
  · simp [w,insideV]
  · by_cases atLeft : v = q.2.1
    · have fixed : w v = a v := ite_eq_right insideV
      exact fixed.trans (by simpa only [atLeft] using left.symm)
    · by_cases atRight : v = q.2.2
      · have fixed : w v = a v := ite_eq_right insideV
        exact fixed.trans (by simpa only [atRight] using right.symm)
      · exact (insideV (BinaryTorsoPath.TwoCut.region_closed region hr lit ⟨atLeft,atRight⟩)).elim

theorem selected_under {q : Query} {inside : Names} (used : inside ∈ selected q) :
    Under (BinaryTorsoPath.TwoCut.guard q) q.1 inside := by
  obtain ⟨region,recognition⟩ := List.mem_filter.mp used
  rw [guardParities_exact] at recognition
  exact region_under region (fun _ yes => summarize_sound (acceptsAt_sound recognition (shared_guard_model yes)))

private theorem outside_append (f : Rows) (x y : Names) :
    outsideRows (outsideRows f x) y = outsideRows f (x ++ y) := by
  simp only [outsideRows,List.filter_filter]
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,TwoTerminal.touches_iff,List.mem_append]
  constructor
  · rintro ⟨noY,noX⟩ ⟨l,hl,hX | hY⟩
    · exact noX ⟨l,hl,hX⟩
    · exact noY ⟨l,hl,hY⟩
  · intro absent
    exact ⟨fun ⟨l,hl,hy⟩ => absent ⟨l,hl,.inr hy⟩,fun ⟨l,hl,hx⟩ => absent ⟨l,hl,.inl hx⟩⟩

private theorem outside_agrees {f : Rows} {s : Names} {a b : Nat → Bool}
    (same : ∀ v ∉ s,b v = a v) : (outsideRows f s).eval b = (outsideRows f s).eval a := by
  apply CNF.eval_congr
  intro v seen
  obtain ⟨r,hr,bit,lit⟩ := CNF.mem_vars.mp seen
  exact same _ ((mem_outside.mp hr).2 (v,bit) lit)

theorem guardedBatch {g f : Rows} {areas : List Names}
    (safe : ∀ s ∈ areas, Under g f s) (away : ∀ v ∈ g.vars,v ∉ areas.flatten)
    (a : Nat → Bool) (guardOK : g.eval a = true) (kept : (outsideRows f areas.flatten).eval a = true) :
    ∃ b : Nat → Bool,(∀ v ∉ areas.flatten,b v = a v) ∧ f.eval b = true := by
  induction areas generalizing f a with
  | nil =>
    have raw : outsideRows f [] = f := by simp [outsideRows,TwoTerminal.touches]
    exact ⟨a,fun _ _ => rfl,by simpa only [List.flatten_nil,raw] using kept⟩
  | cons front tail ih =>
    change (outsideRows f (front ++ tail.flatten)).eval a = true at kept
    rw [← outside_append] at kept
    have rest (s : Names) (hs : s ∈ tail) : Under g (outsideRows f front) s := by
      intro a' yes
      obtain ⟨b,agree,model⟩ := safe s (List.mem_cons_of_mem _ hs) a' yes
      refine ⟨b,agree,(CNF.eval_eq_true_iff ..).mpr ?_⟩
      intro r used
      obtain ⟨hr,touch⟩ := mem_local.mp used
      exact (CNF.eval_eq_true_iff ..).mp model r (mem_local.mpr ⟨(mem_outside.mp hr).1,touch⟩)
    have noTail (v : Nat) (h : v ∈ g.vars) : v ∉ tail.flatten :=
      fun used => away v h (List.mem_append_right _ used)
    obtain ⟨b,agree,model⟩ := ih rest noTail a guardOK kept
    have guardB : g.eval b = true := (CNF.eval_congr (fun v used => agree v (noTail v used))).trans guardOK
    obtain ⟨c,same,localModel⟩ := safe front List.mem_cons_self b guardB
    refine ⟨c,fun v hv => (same v ?_).trans (agree v ?_),?_⟩
    · exact fun hit => hv (List.mem_append_left _ hit)
    · exact fun hit => hv (List.mem_append_right _ hit)
    · exact (PairProjection.eval_filter_split f (TwoTerminal.touches front) c).mpr
        ⟨localModel,(outside_agrees same).trans model⟩

theorem guard_kept_of_regions {q : Query} {areas : List Names} (ok : areas ⊆ regions q) :
    BinaryTorsoPath.TwoCut.guard q ⊆ outsideRows q.1 areas.flatten := by
  intro r hr
  refine mem_outside.mpr ⟨guardSub _ hr,?_⟩
  intro l hl inside
  obtain ⟨s,hs,member⟩ := List.mem_flatten.mp inside
  exact (mem_outside.mp hr).2 l hl (region_inside (ok hs) member)

theorem guard_avoids_of_regions {q : Query} {areas : List Names} {v : Nat}
    (ok : areas ⊆ regions q) (hv : v ∈ (BinaryTorsoPath.TwoCut.guard q).vars) : v ∉ areas.flatten := by
  intro inside
  obtain ⟨s,hs,member⟩ := List.mem_flatten.mp inside
  have interior := region_inside (ok hs) member
  have off := (BinaryTorsoPath.TwoCut.hidden_exact q _).mp interior
  exact (guard_vars hv).elim off.2.1 off.2.2

theorem guard_kept (q : Query) : BinaryTorsoPath.TwoCut.guard q ⊆ cut q :=
  guard_kept_of_regions (fun _ h => (List.mem_filter.mp h).1)

theorem guard_avoids {q : Query} {v : Nat} (hv : v ∈ (BinaryTorsoPath.TwoCut.guard q).vars) :
    v ∉ (selected q).flatten :=
  guard_avoids_of_regions (fun _ h => (List.mem_filter.mp h).1) hv

theorem outside_selected_exact {q : Query} {areas : List Names} (ok : areas ⊆ regions q)
    (safe : ∀ s ∈ areas, Under (BinaryTorsoPath.TwoCut.guard q) q.1 s) (a : Nat → Bool) :
    (outsideRows q.1 areas.flatten).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ areas.flatten,b v = a v) ∧ q.1.eval b = true := by
  constructor
  · intro kept
    have yes : (BinaryTorsoPath.TwoCut.guard q).eval a = true :=
      (CNF.eval_eq_true_iff ..).mpr fun r hr =>
        (CNF.eval_eq_true_iff ..).mp kept r (guard_kept_of_regions ok hr)
    exact guardedBatch safe (fun _ h => guard_avoids_of_regions ok h) a yes kept
  · rintro ⟨b,agree,model⟩
    exact (outside_agrees agree).symm.trans ((CNF.eval_eq_true_iff ..).mpr
      fun r hr => (CNF.eval_eq_true_iff ..).mp model r (mem_outside.mp hr).1)

theorem cut_exact (q : Query) (a : Nat → Bool) :
    (cut q).eval a = true ↔
      ∃ b : Nat → Bool,(∀ v ∉ (selected q).flatten,b v = a v) ∧ q.1.eval b = true :=
  outside_selected_exact (fun _ h => (List.mem_filter.mp h).1) (fun _ h => selected_under h) a

theorem cut_sat (q : Query) : (cut q).Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨b,_,model⟩ := (cut_exact q a).mp h
    exact ⟨b,model⟩
  · rintro ⟨a,h⟩
    exact ⟨a,(cut_exact q a).mpr ⟨a,fun _ _ => rfl,h⟩⟩

def offer (f : Rows) (p : Pins) : Option Rows :=
  if p.1 = p.2 then none else
    let g := cut (f,p)
    if g.length < f.length then some g else none

def best (f : Rows) : Option Rows := (BinaryTorsoPath.TwoCut.candidates f).findSome? (offer f)

def solve (f : Rows) : Option Bool :=
  if narrow f then (best f).elim (PhaseMerge.solve f) (fun g => (PhaseMerge.solve g).orElse (fun _ => PhaseMerge.solve f))
  else PhaseMerge.solve f

theorem offer_image {f g : Rows} {p : Pins} (h : offer f p = some g) : cut (f,p) = g := by
  unfold offer at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · exact Option.some.inj h
    · cases h

theorem solve_exact {f : Rows} {b : Bool} (hit : solve f = some b) : b = true ↔ f ∈ ThreeSAT := by
  by_cases width : narrow f = true
  · cases h : best f with
    | none => exact PhaseMerge.solve_exact (by simpa only [solve,ite_eq_left width,h,Option.elim_none] using hit)
    | some g =>
      have found : (BinaryTorsoPath.TwoCut.candidates f).findSome? (offer f) = some g := h
      obtain ⟨_,p,_,_,localHit,_⟩ := List.findSome?_eq_some_iff.mp found
      have eq := offer_image localHit
      cases final : PhaseMerge.solve g with
      | none =>
        exact PhaseMerge.solve_exact (by simpa only [solve,ite_eq_left width,h,Option.elim_some,final,
          Option.orElse_none] using hit)
      | some c =>
        have outcome : some c = some b := by
          simpa only [solve,ite_eq_left width,h,Option.elim_some,final,Option.orElse_some] using hit
        have same := Option.some.inj outcome
        subst c
        have small := (narrow_exact _).mp width
        have smallG : ∀ r ∈ g,r.length ≤ 3 := by
          intro r hr
          exact small r (mem_outside.mp (eq.symm ▸ hr)).1
        exact (PhaseMerge.solve_exact final).trans (by
          change ((∀ r ∈ g,r.length ≤ 3) ∧ g.Satisfiable) ↔ ((∀ r ∈ f,r.length ≤ 3) ∧ f.Satisfiable)
          rw [and_iff_right smallG,and_iff_right small,← eq]
          exact cut_sat _)
  · exact PhaseMerge.solve_exact (by simpa only [solve,ite_eq_right width] using hit)

theorem solve_retains {f : Rows} {b : Bool} (old : PhaseMerge.solve f = some b) :
    solve f = some b := by
  by_cases width : narrow f = true
  · cases h : best f with
    | none => simpa only [solve,ite_eq_left width,h,Option.elim_none] using old
    | some g =>
      cases final : PhaseMerge.solve g with
      | none => simpa only [solve,ite_eq_left width,h,Option.elim_some,final,Option.orElse_none] using old
      | some c =>
        have now : solve f = some c := by
          simp only [solve,ite_eq_left width,h,Option.elim_some,final,Option.orElse_some]
        have same : c = b := Bool.eq_iff_iff.mpr ((solve_exact now).trans (PhaseMerge.solve_exact old).symm)
        exact same ▸ now
  · simpa only [solve,ite_eq_right width] using old

#print axioms guardParities_exact
#print axioms acceptsAt_sound
#print axioms region_under
#print axioms outside_selected_exact
#print axioms selected_under
#print axioms guardedBatch
#print axioms cut_exact
#print axioms cut_sat
#print axioms solve_exact
#print axioms solve_retains

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.TwoAnchors.SignedCover.Stall.Peel.SharedForest.PhaseMerge.TwoPort
