import ResidualSilentPivotCompact
import ResidualSeedDomainImplicationCover
import ResidualContextualBinaryPivot

/-! Share falsifier incompatibilities before testing all rows of the opposite phase. -/
namespace CanonicalResidual.BinaryCoverProfile

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain.ImplicationCover
  (falsifiable falsifiable_exact)
open SilentPivot.Compact (accepts bounded compile covers compile_exact compile_bound)

abbrev Lit := Literal Nat
abbrev Row := Clause Nat
abbrev Oracle := GuardImplicationTable.Oracle
abbrev Banks := CNF Nat × CNF Nat

def blocks (o : Oracle) (x y : Lit) : Bool := GuardImplicationTable.precedes o x.negate y

def pending (o : Oracle) (f : CNF Nat) : CNF Nat := f.filter (falsifiable o)

def neighbors (o : Oracle) (labels l : Row) : Row :=
  labels.filter (fun y => l.any (fun x => blocks o x y))

def demands (o : Oracle) (left right : CNF Nat) : CNF Nat :=
  let labels := right.flatten.dedup
  (left.map (neighbors o labels)).dedup

def scanDemands (p : Banks) : Bool :=
  if bounded p.1 then p.2.all (accepts (compile p.1)) else p.2.all (covers p.1)

def testPending (o : Oracle) (left right : CNF Nat) : Bool :=
  scanDemands (demands o left right,right)

def check (h : CNF Nat) (banks : Banks) : Bool :=
  let o := GuardImplicationTable.build h
  testPending o (pending o banks.1) (pending o banks.2)

set_option maxHeartbeats 1000000

private theorem negate_twice (l : Lit) : l.negate.negate = l := by
  obtain ⟨v,b⟩ := l
  cases b <;> rfl

private theorem eval_append (a : Nat → Bool) (l r : Row) : (l ++ r).eval a = (l.eval a || r.eval a) := by
  induction l with
  | nil => simp [Clause.eval_nil]
  | cons x rest ih => simp only [List.cons_append,Clause.eval_cons,ih,Bool.or_assoc]

private theorem blocks_exact {h : CNF Nat} (width : ∀ r ∈ h,r.length ≤ 2) (x y : Lit) :
    blocks (GuardImplicationTable.build h) x y = true ↔
      ∀ a : Nat → Bool, h.eval a = true → x.eval a = false → y.eval a = true := by
  rw [blocks,GuardImplicationTable.precedes_exact width]
  simp [GuardAnchorOrder.Precedes]

private theorem blocks_swap {h : CNF Nat} (width : ∀ r ∈ h,r.length ≤ 2) (x y : Lit) :
    blocks (GuardImplicationTable.build h) x y = blocks (GuardImplicationTable.build h) y x := by
  have swap (u v : Lit)
      (ready : ∀ a : Nat → Bool,h.eval a = true → u.eval a = false → v.eval a = true) :
      ∀ a : Nat → Bool,h.eval a = true → v.eval a = false → u.eval a = true := by
    intro a model off
    cases flag : u.eval a
    · exact (Bool.false_ne_true (off.symm.trans (ready a model flag))).elim
    · rfl
  rw [Bool.eq_iff_iff,blocks_exact width,blocks_exact width]
  exact ⟨swap _ _,swap _ _⟩

private theorem cross_open {h : CNF Nat} (width : ∀ r ∈ h,r.length ≤ 2) {l r : Row}
    (left : falsifiable (GuardImplicationTable.build h) l = true)
    (right : falsifiable (GuardImplicationTable.build h) r = true)
    (cross : ∀ x ∈ l,∀ y ∈ r, blocks (GuardImplicationTable.build h) x y = false) :
    falsifiable (GuardImplicationTable.build h) (l ++ r) = true := by
  let o := GuardImplicationTable.build h
  have lh : Shared.check o (l.map Std.Sat.Literal.negate) = true := left
  have rh : Shared.check o (r.map Std.Sat.Literal.negate) = true := right
  obtain ⟨alive,lc⟩ := Bool.and_eq_true_iff.mp lh
  obtain ⟨_,rc⟩ := Bool.and_eq_true_iff.mp rh
  change Shared.check o ((l ++ r).map Std.Sat.Literal.negate) = true
  rw [List.map_append]
  refine Bool.and_eq_true_iff.mpr ⟨alive,List.all_eq_true.mpr ?_⟩
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  rcases List.mem_append.mp hp with pl | pr <;> rcases List.mem_append.mp hq with ql | qr
  · exact List.all_eq_true.mp (List.all_eq_true.mp lc p pl) q ql
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp pl
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp qr
    simpa only [Shared.compatible,negate_twice,blocks,o,Bool.not_eq_true'] using cross x hx y hy
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ql
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp pr
    have no := (blocks_swap width x y).symm.trans (cross x hx y hy)
    simpa only [Shared.compatible,negate_twice,blocks,o,Bool.not_eq_true'] using no
  · exact List.all_eq_true.mp (List.all_eq_true.mp rc p pr) q qr

theorem blocked_pair_exact {h : CNF Nat} (width : ∀ r ∈ h,r.length ≤ 2) {l r : Row}
    (left : falsifiable (GuardImplicationTable.build h) l = true)
    (right : falsifiable (GuardImplicationTable.build h) r = true) :
    (∃ x ∈ l,∃ y ∈ r,blocks (GuardImplicationTable.build h) x y = true) ↔
      falsifiable (GuardImplicationTable.build h) (l ++ r) = false := by
  constructor
  · rintro ⟨x,hx,y,hy,blocked⟩
    apply Bool.eq_false_iff.mpr
    intro violates
    obtain ⟨a,base,both⟩ := (falsifiable_exact width _).mp violates
    rw [eval_append,Bool.or_eq_false_iff] at both
    have xOff : x.eval a = false := by
      apply Bool.eq_false_iff.mpr
      exact fun yes => Bool.false_ne_true (both.1.symm.trans ((Clause.eval_eq_true_iff ..).mpr
        ⟨x,hx,(Literal.eval_eq_true_iff a x).mp yes⟩))
    have yOn := (blocks_exact width _ _).mp blocked a base xOff
    exact Bool.false_ne_true (both.2.symm.trans ((Clause.eval_eq_true_iff ..).mpr
      ⟨y,hy,(Literal.eval_eq_true_iff a y).mp yOn⟩))
  · intro closed
    by_contra no
    have cross : ∀ x ∈ l,∀ y ∈ r,blocks (GuardImplicationTable.build h) x y = false :=
      fun x hx y hy => Bool.eq_false_iff.mpr fun yes => no ⟨x,hx,y,hy,yes⟩
    rw [cross_open width left right cross] at closed
    contradiction

theorem demand_query {o : Oracle} {left right : CNF Nat} {r : Row} (listed : r ∈ right) :
    covers (demands o left right) r = true ↔
      ∀ l ∈ left,∃ x ∈ l,∃ y ∈ r,blocks o x y = true := by
  simp only [covers,List.all_eq_true,demands,List.mem_dedup,List.forall_mem_map]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro _
  simp only [SilentPivot.Compact.hits,neighbors,List.any_eq_true,List.mem_filter,List.contains_iff_mem]
  constructor
  · rintro ⟨y,⟨_,x,hx,deny⟩,hy⟩
    exact ⟨x,hx,y,hy,deny⟩
  · rintro ⟨x,hx,y,hy,deny⟩
    exact ⟨y,⟨List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,listed,hy⟩),x,hx,deny⟩,hy⟩

theorem scanDemands_exact {p : Banks} (width : ∀ r ∈ p.2,r.length ≤ 2) :
    scanDemands p = p.2.all (covers p.1) := by
  unfold scanDemands
  split
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    exact forall_congr' fun r => forall_congr' fun listed => by rw [compile_exact (width r listed)]
  · rfl

theorem checked_profiles {h left right : CNF Nat} (binary : ∀ r ∈ h,r.length ≤ 2)
    (thin : ∀ r ∈ right,r.length ≤ 2) :
    check h (left,right) = true ↔
      ∀ l ∈ left,∀ r ∈ right, falsifiable (GuardImplicationTable.build h) (l ++ r) = false := by
  let o := GuardImplicationTable.build h
  change testPending o (pending o left) (pending o right) = true ↔ _
  rw [testPending,scanDemands_exact (fun r listed => thin r (List.mem_filter.mp listed).1)]
  simp only [List.all_eq_true]
  constructor
  · intro done l hl r hr
    by_cases hlive : falsifiable o l = true
    · by_cases hrive : falsifiable o r = true
      · have seen := List.mem_filter.mpr ⟨hr,hrive⟩
        exact (blocked_pair_exact binary hlive hrive).mp
          ((demand_query seen).mp (done r seen) l (List.mem_filter.mpr ⟨hl,hlive⟩))
      · apply Bool.eq_false_iff.mpr
        intro bad
        obtain ⟨a,model,hr⟩ := (falsifiable_exact binary _).mp bad
        rw [eval_append,Bool.or_eq_false_iff] at hr
        exact hrive ((falsifiable_exact binary _).mpr ⟨a,model,hr.2⟩)
    · apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨a,model,hl⟩ := (falsifiable_exact binary _).mp bad
      rw [eval_append,Bool.or_eq_false_iff] at hl
      exact hlive ((falsifiable_exact binary _).mpr ⟨a,model,hl.1⟩)
  · intro complete r hr
    obtain ⟨inRight,liveRight⟩ := List.mem_filter.mp hr
    apply (demand_query hr).mpr
    intro l hl
    obtain ⟨inLeft,liveLeft⟩ := List.mem_filter.mp hl
    exact (blocked_pair_exact binary liveLeft liveRight).mpr (complete l inLeft r inRight)

theorem check_exact {h left right : CNF Nat} (binary : ∀ r ∈ h,r.length ≤ 2)
    (thin : ∀ r ∈ right,r.length ≤ 2) :
    check h (left,right) = true ↔ ∀ a : Nat → Bool,h.eval a = true →
      left.eval a = true ∨ right.eval a = true := by
  rw [checked_profiles binary thin]
  constructor
  · intro checked a model
    by_contra! both
    obtain ⟨l,hl,ln⟩ : ∃ l ∈ left,l.eval a ≠ true := by
      by_contra! yes
      exact both.1 ((CNF.eval_eq_true_iff ..).mpr yes)
    obtain ⟨r,hr,rn⟩ : ∃ r ∈ right,r.eval a ≠ true := by
      by_contra! yes
      exact both.2 ((CNF.eval_eq_true_iff ..).mpr yes)
    have witness : (l ++ r).eval a = false := by
      rw [eval_append,Bool.or_eq_false_iff]
      exact ⟨Bool.eq_false_iff.mpr ln,Bool.eq_false_iff.mpr rn⟩
    exact Bool.false_ne_true ((checked l hl r hr).symm.trans
      ((falsifiable_exact binary _).mpr ⟨a,model,witness⟩))
  · intro covered l hl r hr
    apply Bool.eq_false_iff.mpr
    intro fails
    obtain ⟨a,model,both⟩ := (falsifiable_exact binary _).mp fails
    rw [eval_append,Bool.or_eq_false_iff] at both
    rcases covered a model with onLeft | onRight
    · exact Bool.false_ne_true (both.1.symm.trans ((CNF.eval_eq_true_iff ..).mp onLeft l hl))
    · exact Bool.false_ne_true (both.2.symm.trans ((CNF.eval_eq_true_iff ..).mp onRight r hr))

theorem same_as_phase_cover {h left right : CNF Nat} (binary : ∀ r ∈ h,r.length ≤ 2)
    (thin : ∀ r ∈ right,r.length ≤ 2) :
    check h (left,right) = JointPhaseCover.covers (h,[left,right]) := by
  rw [Bool.eq_iff_iff,check_exact binary thin,JointPhaseCover.covers_spec _ _ (by simp) binary]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact forall_congr' (fun a => forall_congr' fun _ => by
    constructor
    · rintro (l | r)
      · exact ⟨left,.inl rfl,l⟩
      · exact ⟨right,.inr rfl,r⟩
    · rintro ⟨_,rfl | rfl,m⟩
      · exact .inl m
      · exact .inr m)

theorem bounded_profile {o : Oracle} {left right : CNF Nat}
    (degree : ∀ r ∈ demands o left right,r.length ≤ 2) :
    (compile (demands o left right)).length ≤ 4 :=
  compile_bound degree

end CanonicalResidual.BinaryCoverProfile
