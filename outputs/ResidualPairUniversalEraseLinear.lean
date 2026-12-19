import ResidualPairUniversalErase
import ResidualCoveredPivotLinear
import ResidualScopeGuardStarTriangleFree

namespace CanonicalResidual.PairUniversalErase.Linear

open Cslib.Logic.PL Finset DistinctSupports
open HornPair (LinearThree)
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree (NoTriangle)

set_option maxHeartbeats 890000

private def ClearOf (u v : Nat) (r s : Clause Nat) : Prop :=
  ∀ l ∈ r, l.1 ≠ u → l.1 ≠ v → l.negate ∉ s

private def ExteriorHit (u v : Nat) (a : Nat → Bool) (r : Clause Nat) : Prop :=
  ∃ l ∈ r,l.1 ≠ u ∧ l.1 ≠ v ∧ a l.1 = l.2

private theorem negate_twice (l : Literal Nat) : l.negate.negate = l := by
  rcases l with ⟨x,b⟩
  cases b <;> rfl

private theorem clear_symm {u v : Nat} {r s : Clause Nat} (h : ClearOf u v r s) : ClearOf u v s r := by
  intro l hl hu hv it
  exact h l.negate it hu hv (by rw [negate_twice]; exact hl)

private theorem one_literal {f : CNF Nat} (shape : LinearThree f) {r : Clause Nat} (used : r ∈ f)
    {l q : Literal Nat} (hl : l ∈ r) (hq : q ∈ r) (same : l.1 = q.1) : l = q := by
  have unique : r.Pairwise (fun (x y : Literal Nat) => x.1 ≠ y.1) :=
    List.pairwise_map.mp ((CoveredPivot.Linear.exact_three shape r used).2)
  let : Std.Symm (fun (x y : Literal Nat) => x.1 ≠ y.1) := ⟨fun _ _ h => Ne.symm h⟩
  by_contra different
  exact unique.forall hl hq different same

private theorem no_opposites {f : CNF Nat} (shape : LinearThree f) {r : Clause Nat} (used : r ∈ f)
    {l : Literal Nat} (hl : l ∈ r) (hn : l.negate ∈ r) : False := by
  have same := one_literal shape used hl hn rfl
  obtain ⟨x,b⟩ := l
  cases b <;> simp [Std.Sat.Literal.negate] at same

private theorem clear_self {f : CNF Nat} (shape : LinearThree f) {r : Clause Nat} (used : r ∈ f) (u v : Nat) :
    ClearOf u v r r := fun _ hl _ _ hn => no_opposites shape used hl hn

private theorem lit_support {r : Clause Nat} {l : Literal Nat} (used : l ∈ r) : l.1 ∈ support r :=
  support_mem.mpr ⟨l,used,rfl⟩

private theorem shared_name {f : CNF Nat} (shape : LinearThree f) {r s : Clause Nat} (hr : r ∈ f) (hs : s ∈ f)
    (apart : r ≠ s) {u v : Nat} (uR : u ∈ support r) (uS : u ∈ support s) (vR : v ∈ support r) (vS : v ∈ support s) :
    u = v := Finset.card_le_one.mp (shape.2 r hr s hs apart) u (Finset.mem_inter.mpr ⟨uR,uS⟩)
      v (Finset.mem_inter.mpr ⟨vR,vS⟩)

private theorem clear_shared {f : CNF Nat} (shape : LinearThree f) {r s : Clause Nat} (hr : r ∈ f) (hs : s ∈ f)
    (apart : r ≠ s) {u v w : Nat} (atR : w ∈ support r) (atS : w ∈ support s) (selected : w = u ∨ w = v) :
    ClearOf u v r s := by
  intro l hl hu hv hn
  have same : l.1 = w := shared_name shape hr hs apart (lit_support hl) (lit_support (l := l.negate) hn) atR atS
  exact selected.elim (fun h => hu (same.trans h)) (fun h => hv (same.trans h))

private theorem kill_exterior (u v : Nat) (rs : CNF Nat) (clear : ∀ r ∈ rs, ∀ s ∈ rs,ClearOf u v r s) :
    ∃ a : Nat → Bool,∀ r ∈ rs,¬ ExteriorHit u v a r := by
  let a (w : Nat) := rs.any fun r => r.contains (w,false)
  refine ⟨a,?_⟩
  rintro r hr ⟨⟨n,b⟩,hl,hu,hv,hit⟩
  cases b with
  | false =>
    have must : a n = true := List.any_eq_true.mpr ⟨r,hr,List.contains_iff_mem.mpr hl⟩
    exact Bool.false_ne_true (hit.symm.trans must)
  | true =>
    obtain ⟨s,hs,found⟩ := List.any_eq_true.mp hit
    exact clear r hr s hs (n,true) hl hu hv (List.contains_iff_mem.mp found)

private theorem kill_two {u v : Nat} {f : CNF Nat} (shape : LinearThree f) {r s : Clause Nat} (hr : r ∈ f) (hs : s ∈ f)
    (disagree : ClearOf u v r s) : ∃ a : Nat → Bool,¬ ExteriorHit u v a r ∧ ¬ ExteriorHit u v a s := by
  have matrix : ∀ x ∈ [r,s], ∀ y ∈ [r,s],ClearOf u v x y := by
    intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact clear_self shape hr u v
    · exact disagree
    · exact clear_symm disagree
    · exact clear_self shape hs u v
  obtain ⟨a,hit⟩ := kill_exterior u v [r,s] matrix
  exact ⟨a,hit r (by simp),hit s (by simp)⟩

private theorem kill_three {u v : Nat} {f : CNF Nat} (shape : LinearThree f) {r s t : Clause Nat}
    (hr : r ∈ f) (hs : s ∈ f) (ht : t ∈ f) (rs : ClearOf u v r s) (rt : ClearOf u v r t) (st : ClearOf u v s t) :
    ∃ a : Nat → Bool,¬ ExteriorHit u v a r ∧ ¬ ExteriorHit u v a s ∧ ¬ ExteriorHit u v a t := by
  have matrix : ∀ x ∈ [r,s,t], ∀ y ∈ [r,s,t],ClearOf u v x y := by
    intro x hx y hy
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact clear_self shape hr u v
    · exact rs
    · exact rt
    · exact clear_symm rs
    · exact clear_self shape hs u v
    · exact st
    · exact clear_symm rt
    · exact clear_symm st
    · exact clear_self shape ht u v
  obtain ⟨a,hit⟩ := kill_exterior u v [r,s,t] matrix
  exact ⟨a,hit r (by simp),hit s (by simp),hit t (by simp)⟩

private theorem only_forces {f : CNF Nat} (shape : LinearThree f) {r : Clause Nat} (hr : r ∈ f)
    {u v w : Nat} {b x y : Bool} {a : Nat → Bool} (has : (w,b) ∈ r)
    (only : ∀ l ∈ r,l.1 = u ∨ l.1 = v → l.1 = w) (dead : ¬ ExteriorHit u v a r)
    (ready : r.eval (assign (u,v) a x y) = true) : assign (u,v) a x y w = b := by
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ready
  by_cases selected : l.1 = u ∨ l.1 = v
  · have eq : l = (w,b) := one_literal shape hr hl has (only l hl selected)
    simpa only [eq] using yes
  · have free := not_or.mp selected
    exact False.elim (dead ⟨l,hl,free.1,free.2,(assign_away (u,v) a x y free.1 free.2).symm.trans yes⟩)

private theorem local_at {f : CNF Nat} {u v w : Nat} {r : Clause Nat} (hr : r ∈ f) (selected : w = u ∨ w = v)
    (atRow : w ∈ support r) : r ∈ PairProjection.localRows (f,(u,v)) := by
  obtain ⟨l,hl,rfl⟩ := support_mem.mp atRow
  exact local_mem.mpr ⟨hr,l,hl,selected⟩

private theorem nonshared_conflict {f : CNF Nat} (shape : LinearThree f) {u v w : Nat} {r s : Clause Nat}
    (hr : r ∈ f) (hs : s ∈ f) (selected : w = u ∨ w = v) {b : Bool} (pos : (w,b) ∈ r) (neg : (w,!b) ∈ s)
    (one : ∀ l ∈ r,l.1 = u ∨ l.1 = v → l.1 = w) (two : ∀ l ∈ s,l.1 = u ∨ l.1 = v → l.1 = w) :
    ¬ Total (f,(u,v)) := by
  have apart : r ≠ s := fun eq => no_opposites shape hr (l := (w,b)) pos (eq.symm ▸ neg)
  have rp : w ∈ support r := lit_support pos
  have sp : w ∈ support s := lit_support neg
  obtain ⟨a,badR,badS⟩ := kill_two shape hr hs (clear_shared shape hr hs apart rp sp selected)
  intro total
  obtain ⟨x,y,model⟩ := total a
  have yes := only_forces shape hr pos one badR ((CNF.eval_eq_true_iff ..).mp model r (local_at hr selected rp))
  have no := only_forces shape hs neg two badS ((CNF.eval_eq_true_iff ..).mp model s (local_at hs selected sp))
  have impossible : b = !b := yes.symm.trans no
  cases b <;> contradiction

private theorem only_left {u v : Nat} {r : Clause Nat} (no : v ∉ support r) : ∀ l ∈ r,l.1 = u ∨ l.1 = v → l.1 = u :=
  fun l used selected => selected.resolve_right (fun h => no (support_mem.mpr ⟨l,used,h⟩))

private theorem only_right {u v : Nat} {r : Clause Nat} (no : u ∉ support r) : ∀ l ∈ r,l.1 = u ∨ l.1 = v → l.1 = v :=
  fun l used selected => selected.resolve_left (fun h => no (support_mem.mpr ⟨l,used,h⟩))

def Centered (f : CNF Nat) (u v : Nat) : Prop :=
  ∃ c ∈ f, ∃ a b : Bool, (u,a) ∈ c ∧ (v,b) ∈ c ∧
    (∀ r ∈ f,r ≠ c → (u,a) ∉ r ∧ (v,b) ∉ r) ∧
    ∀ r ∈ f, (u,!a) ∈ r → ∀ s ∈ f, (v,!b) ∈ s →
      ∃ l ∈ r,l.1 ≠ u ∧ l.1 ≠ v ∧ l.negate ∈ s

private theorem other_excludes {f : CNF Nat} (shape : LinearThree f) {c r : Clause Nat} (hc : c ∈ f) (hr : r ∈ f)
    (different : r ≠ c) {u v : Nat} (apart : u ≠ v) (uc : u ∈ support c) (vc : v ∈ support c) (ur : u ∈ support r) :
    v ∉ support r := fun vr => apart (shared_name shape hr hc different ur uc vr vc)

private theorem center_exists {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f) {u v : Nat}
    (uLive : u ∈ f.vars) (total : Total (f,(u,v))) : ∃ c ∈ f,u ∈ support c ∧ v ∈ support c := by
  by_contra none
  obtain ⟨r,hr,pos⟩ := both u uLive true
  obtain ⟨s,hs,neg⟩ := both u uLive false
  have rOut : v ∉ support r := fun hit => none ⟨r,hr,lit_support pos,hit⟩
  have sOut : v ∉ support s := fun hit => none ⟨s,hs,lit_support neg,hit⟩
  exact nonshared_conflict shape hr hs (Or.inl rfl) pos neg (only_left rOut) (only_left sOut) total

private theorem opposite_bit {a b : Bool} (different : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

private theorem center_only_signs {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f)
    {u v : Nat} (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) (apart : u ≠ v) (total : Total (f,(u,v)))
    {c : Clause Nat} (hc : c ∈ f) {a b : Bool} (pa : (u,a) ∈ c) (pb : (v,b) ∈ c) :
    ∀ r ∈ f,r ≠ c → (u,a) ∉ r ∧ (v,b) ∉ r := by
  intro r hr diff
  have atU : u ∈ support c := lit_support pa
  have atV : v ∈ support c := lit_support pb
  constructor
  · intro seen
    obtain ⟨s,hs,also⟩ := both u uLive (!a)
    have different : s ≠ c := fun eq => no_opposites shape hc (l := (u,a)) pa (eq ▸ also)
    have outR := other_excludes shape hc hr diff apart atU atV (lit_support seen)
    have outS := other_excludes shape hc hs different apart atU atV (lit_support also)
    exact nonshared_conflict shape hr hs (Or.inl rfl) seen also (only_left outR) (only_left outS) total
  · intro seen
    obtain ⟨s,hs,also⟩ := both v vLive (!b)
    have different : s ≠ c := fun eq => no_opposites shape hc (l := (v,b)) pb (eq ▸ also)
    have outR := other_excludes shape hc hr diff (Ne.symm apart) atV atU (lit_support seen)
    have outS := other_excludes shape hc hs different (Ne.symm apart) atV atU (lit_support also)
    exact nonshared_conflict shape hr hs (Or.inr rfl) seen also (only_right outR) (only_right outS) total

private theorem center_requires_conflict {f : CNF Nat} (shape : LinearThree f) {u v : Nat} (apart : u ≠ v)
    (total : Total (f,(u,v))) {c : Clause Nat} (hc : c ∈ f) {a b : Bool} (pa : (u,a) ∈ c) (pb : (v,b) ∈ c)
    {r s : Clause Nat} (hr : r ∈ f) (hs : s ∈ f) (negU : (u,!a) ∈ r) (negV : (v,!b) ∈ s) :
    ∃ l ∈ r,l.1 ≠ u ∧ l.1 ≠ v ∧ l.negate ∈ s := by
  by_contra missing
  have atU : u ∈ support c := lit_support pa
  have atV : v ∈ support c := lit_support pb
  have ru : u ∈ support r := lit_support negU
  have sv : v ∈ support s := lit_support negV
  have rc : r ≠ c := fun eq => no_opposites shape hc (l := (u,a)) pa (eq ▸ negU)
  have sc : s ≠ c := fun eq => no_opposites shape hc (l := (v,b)) pb (eq ▸ negV)
  have outR := other_excludes shape hc hr rc apart atU atV ru
  have outS := other_excludes shape hc hs sc (Ne.symm apart) atV atU sv
  have cr := clear_shared shape hc hr rc.symm atU ru (v := v) (Or.inl rfl)
  have cs := clear_shared shape hc hs sc.symm atV sv (u := u) (Or.inr rfl)
  have rs : ClearOf u v r s := fun l hl hu hv hn => missing ⟨l,hl,hu,hv,hn⟩
  obtain ⟨base,badC,badR,badS⟩ := kill_three shape hc hr hs cr cs rs
  obtain ⟨x,y,model⟩ := total base
  have tests := (CNF.eval_eq_true_iff ..).mp model
  have forcedU := only_forces shape hr negU (only_left outR) badR (tests r (local_at hr (Or.inl rfl) ru))
  have forcedV := only_forces shape hs negV (only_right outS) badS (tests s (local_at hs (Or.inr rfl) sv))
  obtain ⟨l,used,phase⟩ := (Clause.eval_eq_true_iff ..).mp (tests c (local_at hc (Or.inl rfl) atU))
  by_cases isU : l.1 = u
  · have same : l = (u,a) := one_literal shape hc used pa isU
    have good : assign (u,v) base x y u = a := by simpa only [same] using phase
    have impossible : a = !a := good.symm.trans forcedU
    cases a <;> contradiction
  · by_cases isV : l.1 = v
    · have same : l = (v,b) := one_literal shape hc used pb isV
      have good : assign (u,v) base x y v = b := by simpa only [same] using phase
      have impossible : b = !b := good.symm.trans forcedV
      cases b <;> contradiction
    · exact badC ⟨l,used,isU,isV,(assign_away (u,v) base x y isU isV).symm.trans phase⟩

private theorem centered_total {f : CNF Nat} {u v : Nat} (apart : u ≠ v) (condition : Centered f u v) : Total (f,(u,v)) := by
  obtain ⟨c,_,a,b,pa,pb,pins,pairs⟩ := condition
  intro base
  have fromExternal {r : Clause Nat} (x y : Bool) (found : ExteriorHit u v base r) : r.eval (assign (u,v) base x y) = true := by
    obtain ⟨l,hl,hu,hv,phase⟩ := found
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(assign_away (u,v) base x y hu hv).trans phase⟩
  have fromLeft {r : Clause Nat} {x y : Bool} (hit : (u,x) ∈ r) : r.eval (assign (u,v) base x y) = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨(u,x),hit,assign_left (u,v) base x y⟩
  have fromRight {r : Clause Nat} {x y : Bool} (hit : (v,y) ∈ r) : r.eval (assign (u,v) base x y) = true :=
    (Clause.eval_eq_true_iff ..).mpr ⟨(v,y),hit,assign_right (u,v) base x y apart⟩
  have phase (x y : Bool) (center : x = a ∨ y = b)
      (allLeft : x = !a ∨ ∀ r ∈ f, (u,!a) ∈ r → ExteriorHit u v base r)
      (allRight : y = !b ∨ ∀ r ∈ f, (v,!b) ∈ r → ExteriorHit u v base r) :
      (PairProjection.localRows (f,(u,v))).eval (assign (u,v) base x y) = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨used,l,hl,selected⟩ := local_mem.mp hr
    by_cases same : r = c
    · subst r
      rcases center with rfl | rfl
      · exact fromLeft pa
      · exact fromRight pb
    · obtain ⟨nu,nv⟩ := pins r used same
      obtain ⟨w,bit⟩ := l
      change w = u ∨ w = v at selected
      rcases selected with onLeft | onRight
      · subst w
        have eq : bit = !a := opposite_bit (fun h => nu (h ▸ hl))
        have touch : (u,!a) ∈ r := eq ▸ hl
        rcases allLeft with rfl | proof
        · exact fromLeft touch
        · exact fromExternal x y (proof r used touch)
      · subst w
        have eq : bit = !b := opposite_bit (fun h => nv (h ▸ hl))
        have touch : (v,!b) ∈ r := eq ▸ hl
        rcases allRight with rfl | proof
        · exact fromRight touch
        · exact fromExternal x y (proof r used touch)
  by_cases left : ∀ r ∈ f, (u,!a) ∈ r → ExteriorHit u v base r
  · exact ⟨a,!b,phase _ _ (.inl rfl) (.inr left) (.inl rfl)⟩
  · have existsDead : ∃ r ∈ f,(u,!a) ∈ r ∧ ¬ ExteriorHit u v base r := by
      by_contra! allFound
      exact left allFound
    obtain ⟨r,hr,hit,dead⟩ := existsDead
    have right : ∀ s ∈ f,(v,!b) ∈ s → ExteriorHit u v base s := by
      intro s hs lit
      obtain ⟨l,hl,hu,hv,opposite⟩ := pairs r hr hit s hs lit
      have falseHere : base l.1 ≠ l.2 := fun yes => dead ⟨l,hl,hu,hv,yes⟩
      exact ⟨l.negate,opposite,hu,hv,opposite_bit falseHere⟩
    exact ⟨!a,b,phase _ _ (.inr rfl) (.inl rfl) (.inr right)⟩

theorem total_iff_centered {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f) {u v : Nat}
    (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) (apart : u ≠ v) : Total (f,(u,v)) ↔ Centered f u v := by
  refine ⟨?_,centered_total apart⟩
  intro total
  obtain ⟨c,hc,hu,hv⟩ := center_exists shape both uLive total
  obtain ⟨⟨x,a⟩,pa,eqU⟩ := support_mem.mp hu
  obtain ⟨⟨y,b⟩,pb,eqV⟩ := support_mem.mp hv
  change x = u at eqU
  change y = v at eqV
  subst x
  subst y
  exact ⟨c,hc,a,b,pa,pb,center_only_signs shape both uLive vLive apart total hc pa pb,
    fun r hr negU s hs negV => center_requires_conflict shape apart total hc pa pb hr hs negU negV⟩

theorem triangle_free_no_pair {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f)
    (acyclic : NoTriangle f) {u v : Nat} (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) : safe (f,(u,v)) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro h
  obtain ⟨apart,total⟩ := (safe_iff _).mp h
  obtain ⟨c,hc,a,b,pa,pb,_,pairs⟩ := (total_iff_centered shape both uLive vLive apart).mp total
  obtain ⟨r,hr,negU⟩ := both u uLive (!a)
  obtain ⟨s,hs,negV⟩ := both v vLive (!b)
  have rc : r ≠ c := fun eq => no_opposites shape hc (l := (u,a)) pa (eq ▸ negU)
  have sc : s ≠ c := fun eq => no_opposites shape hc (l := (v,b)) pb (eq ▸ negV)
  have cu : u ∈ support c := lit_support pa
  have cv : v ∈ support c := lit_support pb
  have ru : u ∈ support r := lit_support negU
  have sv : v ∈ support s := lit_support negV
  have rs : r ≠ s := fun eq => other_excludes shape hc hr rc apart cu cv ru (eq.symm ▸ sv)
  obtain ⟨l,hl,offU,offV,opposite⟩ := pairs r hr negU s hs negV
  have triangle := acyclic c hc r hr s hs rc.symm rs sc u (Finset.mem_inter.mpr ⟨cu,ru⟩)
    l.1 (Finset.mem_inter.mpr ⟨lit_support hl,lit_support (l := l.negate) opposite⟩) v (Finset.mem_inter.mpr ⟨sv,cv⟩)
  exact triangle.elim (fun h => offU h.symm) (fun h => h.elim offV (Ne.symm apart))

theorem centered_local_three {f : CNF Nat} (shape : LinearThree f) (both : PureSweep.BothSigns f)
    {u v : Nat} (apart : u ≠ v) (uLive : u ∈ f.vars) (vLive : v ∈ f.vars) (centered : Centered f u v) :
    3 ≤ (PairProjection.localRows (f,(u,v))).length := by
  obtain ⟨c,hc,a,b,pa,pb,_,_⟩ := centered
  obtain ⟨r,hr,negU⟩ := both u uLive (!a)
  obtain ⟨s,hs,negV⟩ := both v vLive (!b)
  have rc : r ≠ c := fun eq => no_opposites shape hc (l := (u,a)) pa (eq ▸ negU)
  have sc : s ≠ c := fun eq => no_opposites shape hc (l := (v,b)) pb (eq ▸ negV)
  have cu : u ∈ support c := lit_support pa
  have cv : v ∈ support c := lit_support pb
  have ru : u ∈ support r := lit_support negU
  have sv : v ∈ support s := lit_support negV
  have rs : r ≠ s := fun eq => other_excludes shape hc hr rc apart cu cv ru (eq.symm ▸ sv)
  have cIn := local_at hc (v := v) (Or.inl rfl) cu
  have rIn := local_at hr (v := v) (Or.inl rfl) ru
  have sIn := local_at hs (u := u) (Or.inr rfl) sv
  have contained : ({r,s,c} : Finset (Clause Nat)) ⊆ (PairProjection.localRows (f,(u,v))).toFinset := by
    intro row hRow
    simp only [Finset.mem_insert,Finset.mem_singleton] at hRow
    rcases hRow with rfl | rfl | rfl
    · exact List.mem_toFinset.mpr rIn
    · exact List.mem_toFinset.mpr sIn
    · exact List.mem_toFinset.mpr cIn
  have size := (Finset.card_le_card contained).trans (List.toFinset_card_le _)
  have outside : r ∉ ({s,c} : Finset (Clause Nat)) := by simp [rs,rc]
  rwa [Finset.card_insert_of_notMem outside,Finset.card_pair sc] at size

end CanonicalResidual.PairUniversalErase.Linear
