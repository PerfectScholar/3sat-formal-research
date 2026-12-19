import ResidualColourPaletteBoundaryGateWitnessPinnedPropagation

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2050000

abbrev Reports := List (Lit × Report)
abbrev Search := Oracle × Reports × Book

def reports (q : Oracle × CNF Nat) : Reports :=
  (alphabet q.2).map fun l => (l,inspect (q,l))

def dead (bank : Reports) : Clause Nat :=
  (bank.filter fun e => e.2.1).map Prod.fst

def keepIfLive (q : Reports × Clause Nat) : Clause Nat :=
  let gone := dead q.1
  q.2.filter fun t => !gone.contains t

def prune (q : Reports × CNF Nat) : CNF Nat :=
  visible (keepIfLive (q.1,alphabet q.2),q.2)

def forces (bank : Reports) (x u : Lit) : Bool :=
  bank.any (fun e => (e.1 == x) && e.2.2.contains u)

def gate (q : Oracle × Reports) (p : Move) : Bool :=
  let x := p.1.1.2
  let u := p.2.1.2
  let y := p.1.1.1
  let w := p.2.1.1
  (u != x) && (w != x) && p.1.2.contains u && !conflict (q.1,y,w) &&
    forces q.2 x u && aligned q.1 p

def forLeft (q : Search × Record) : Option Move :=
  q.1.2.2.findSome? fun r =>
    if gate (q.1.1,q.1.2.1) (q.2,r) then some (q.2,r) else none

def choose (q : Search) : Option Move := q.2.2.findSome? fun r => forLeft (q,r)

theorem reports_exact {q : Oracle × CNF Nat} {e : Lit × Report} :
    e ∈ reports q ↔ e.1 ∈ alphabet q.2 ∧ e.2 = inspect (q,e.1) := by
  constructor
  · intro h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    exact ⟨hl,rfl⟩
  · rcases e with ⟨l,reply⟩
    rintro ⟨hl,eq⟩
    change reply = inspect (q,l) at eq
    subst reply
    exact List.mem_map_of_mem hl

theorem dead_sound {b rs : CNF Nat} (thin : Binary b) {x : Lit}
    (hit : x ∈ dead (reports (build b,rs))) : ImpossibleUnder b rs x := by
  obtain ⟨⟨l,r⟩,seen,rfl⟩ := List.mem_map.mp hit
  obtain ⟨member,checked⟩ := List.mem_filter.mp seen
  obtain ⟨_,eq⟩ := reports_exact.mp member
  change r = inspect ((build b,rs),l) at eq
  exact refutation_sound thin (by rw [← eq]; exact checked)

theorem forces_sound {b rs : CNF Nat} (thin : Binary b) {x u : Lit}
    (hit : forces (reports (build b,rs)) x u = true) : ImpliesUnder b rs x u := by
  obtain ⟨⟨l,r⟩,member,both⟩ := List.any_eq_true.mp hit
  obtain ⟨id,tag⟩ := Bool.and_eq_true_iff.mp both
  have name : l = x := beq_iff_eq.mp id
  subst l
  obtain ⟨_,eq⟩ := reports_exact.mp member
  change r = inspect ((build b,rs),x) at eq
  exact implication_sound thin (by rw [← eq]; exact List.contains_iff_mem.mp tag)

theorem prune_exact {b rs : CNF Nat} (thin : Binary b) :
    (b ++ prune (reports (build b,rs),rs)).Satisfiable ↔ (b ++ rs).Satisfiable := by
  constructor
  · rintro ⟨a,known⟩
    obtain ⟨base,after⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans known)
    have full : rs.eval a = true := visible_reflects after
    exact ⟨a,by simp [CNF.eval_append,base,full]⟩
  · rintro ⟨a,known⟩
    obtain ⟨base,full⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans known)
    have keeps (t : Lit) (live : t ∈ alphabet rs) (on : a t.1 = t.2) :
        t ∈ keepIfLive (reports (build b,rs),alphabet rs) := by
      have no : (dead (reports (build b,rs))).contains t = false :=
        Bool.eq_false_iff.mpr (fun gone => dead_sound thin (List.contains_iff_mem.mp gone) a base full on)
      exact List.mem_filter.mpr ⟨live,by
        change (!(dead (reports (build b,rs))).contains t) = true
        simp only [no,Bool.not_false]⟩
    have after : (prune (reports (build b,rs),rs)).eval a = true := visible_all full keeps
    exact ⟨a,by simp [CNF.eval_append,base,after]⟩

theorem choose_some {q : Search} {p : Move} (found : choose q = some p) :
    p.1 ∈ q.2.2 ∧ p.2 ∈ q.2.2 ∧ gate (q.1,q.2.1) p = true := by
  change q.2.2.findSome? (fun r => forLeft (q,r)) = some p at found
  obtain ⟨earlier,l,later,split,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  change q.2.2.findSome? (fun r => if gate (q.1,q.2.1) (l,r) then some (l,r) else none) = some p at hit
  obtain ⟨initial,r,rest,parts,works,_⟩ := List.findSome?_eq_some_iff.mp hit
  by_cases good : gate (q.1,q.2.1) (l,r) = true
  · have eq : (l,r) = p := by simpa [good] using works
    subst p
    exact ⟨by rw [split]; exact List.mem_append_right _ List.mem_cons_self,
      by rw [parts]; exact List.mem_append_right _ List.mem_cons_self,good⟩
  · simp [good] at works

theorem chosen_cut_exact {b rs : CNF Nat} (thin : Binary b) {cs : Book} {p : Move}
    (valid : Correct (build b) rs cs) (chosen : choose (build b,reports (build b,rs),cs) = some p) :
    (b ++ TwoWay.cut rs p.1.1.2).Satisfiable ↔ (b ++ rs).Satisfiable := by
  obtain ⟨inA,inC,pass⟩ := choose_some chosen
  rcases p with ⟨⟨⟨y,x⟩,a⟩,⟨⟨w,u⟩,c⟩⟩
  simp only [gate,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨⟨⟨_,wx⟩,blockedU⟩,pairYW⟩,force⟩,both⟩ := pass
  obtain ⟨liveY,_,yx,hitY,lists⟩ := valid.1 _ _ inA
  obtain ⟨liveW,liveU,_,hitW,listsW⟩ := valid.1 _ _ inC
  have pairXU : conflict (build b,x,u) = false := by
    have charged := ((lists u).mp blockedU).2
    simpa only [blocked,Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp charged).1
  have go := (aligned_iff_transfers thin lists listsW pairXU pairYW).mp both
  exact cut_exact_of liveU (survivors_exact.mpr ⟨liveY,yx⟩) (survivors_exact.mpr ⟨liveW,wx⟩)
    hitY hitW go (.inr (forces_sound thin force))

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized.Pinned
