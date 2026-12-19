import ResidualAffineBoundarySyndromeGuardPathChoiceDominanceNative
import ResidualWideRelativePairCompatibilityNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceFusion

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.WideRelativeCompletion
open CompatibilityClosure (Domain Domains Feasible flatten_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins (viable_exact)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared (pairwise_extend)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins.Shared renaming check -> checkPins

set_option maxHeartbeats 1450000
set_option maxRecDepth 4700

abbrev encBundle := BatchBinary.encRow
abbrev encDomain := encList encBundle
abbrev encDomains := encList encDomain

def rest (ds : Domains) (a b : Domain) : Domains :=
  ds.filter (fun d => (d != a) && (d != b))

def joinWith (o : Oracle) (p : Clause Nat) (b : Domain) : Domain :=
  (b.map (p ++ ·)).filter (checkPins o)

def pairs (o : Oracle) (a b : Domain) : Domain := a.flatMap fun p => joinWith o p b

def profile (o : Oracle) (context : Domain) (p : Clause Nat) : Domain :=
  context.filter fun q => checkPins o (p ++ q)

abbrev Record := Domain × Clause Nat

def decorated (o : Oracle) (context : Domain) (joined : Domain) : List Record :=
  joined.map fun p => (profile o context p,p)

def lookup (rs : List Record) (key : Domain) : List (Clause Nat) :=
  ((rs.find? (fun r => r.1 == key)).map Prod.snd).toList

def choose (rs : List Record) : Domain :=
  (rs.map Prod.fst).dedup.flatMap (lookup rs)

def fuse (o : Oracle) (ds : Domains) (a b : Domain) : Domains :=
  let shell := rest ds a b
  choose (decorated o shell.flatten (pairs o a b)) :: shell

private theorem check_mono {o : Oracle} {ps qs : Clause Nat} (sub : ps ⊆ qs)
    (works : checkPins o qs = true) : checkPins o ps = true := by
  simp only [checkPins,Bool.and_eq_true,List.all_eq_true] at works ⊢
  exact ⟨works.1,fun x hx y hy => works.2 x (sub hx) y (sub hy)⟩

theorem pairs_spec {o : Oracle} {a b : Domain} {r : Clause Nat} :
    r ∈ pairs o a b ↔ ∃ p ∈ a, ∃ q ∈ b, r = p ++ q ∧ checkPins o r = true := by
  constructor
  · intro used
    obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp used
    obtain ⟨seen,good⟩ := List.mem_filter.mp inside
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp seen
    exact ⟨p,hp,q,hq,eq.symm,good⟩
  · rintro ⟨p,hp,q,hq,rfl,good⟩
    exact List.mem_flatMap.mpr ⟨p,hp,List.mem_filter.mpr ⟨List.mem_map_of_mem hq,good⟩⟩

private theorem lookup_spec {rs : List Record} {key : Domain} {p : Clause Nat} :
    p ∈ lookup rs key → (key,p) ∈ rs := by
  unfold lookup
  rintro seen
  cases found : rs.find? (fun r => r.1 == key) with
  | none => simp [found] at seen
  | some r =>
    have ident : p = r.2 := by simpa [found] using seen
    have yes := List.find?_some found
    have same : r.1 = key := beq_iff_eq.mp yes
    rw [ident,← same,Prod.eta]
    exact List.mem_of_find?_eq_some found

theorem choose_member {o : Oracle} {context joined : Domain} {p : Clause Nat}
    (used : p ∈ choose (decorated o context joined)) : p ∈ joined := by
  obtain ⟨key,_,seen⟩ := List.mem_flatMap.mp used
  obtain ⟨q,hq,same⟩ := List.mem_map.mp (lookup_spec seen)
  have eq : q = p := congrArg Prod.snd same
  exact eq ▸ hq

theorem choose_rep {o : Oracle} {context joined : Domain} {p : Clause Nat} (used : p ∈ joined) :
    ∃ q ∈ choose (decorated o context joined), profile o context p = profile o context q := by
  let rs := decorated o context joined
  let key := profile o context p
  have inTable : (key,p) ∈ rs := List.mem_map_of_mem (f := fun l => (profile o context l,l)) used
  have keyIn : key ∈ (rs.map Prod.fst).dedup := List.mem_dedup.mpr (List.mem_map_of_mem inTable)
  cases h : rs.find? (fun r => r.1 == key) with
  | none => exact False.elim (List.find?_eq_none.mp h (key,p) inTable (by simp))
  | some r =>
    have kept : r.2 ∈ lookup rs key := by simp [lookup,h]
    refine ⟨r.2,List.mem_flatMap.mpr ⟨key,keyIn,kept⟩,?_⟩
    obtain ⟨q,_,same⟩ := List.mem_map.mp (lookup_spec kept)
    have front : profile o context q = key := congrArg Prod.fst same
    have back : q = r.2 := congrArg Prod.snd same
    exact front.symm.trans (congrArg (profile o context) back)

theorem profile_transport {o : Oracle} {context : Domain} {p q r : Clause Nat}
    (same : profile o context p = profile o context q)
    (inContext : r ∈ context) (was : checkPins o (p ++ r) = true) :
    checkPins o (q ++ r) = true := by
  have listed : r ∈ profile o context p := List.mem_filter.mpr ⟨inContext,was⟩
  rw [same] at listed
  exact (List.mem_filter.mp listed).2

private theorem feasible_with_rep {o : Oracle} {shell : Domains} {old fresh pins : Clause Nat}
    (same : profile o shell.flatten old = profile o shell.flatten fresh)
    (freshLive : checkPins o fresh = true) (oldListed : old ⊆ pins) (live : checkPins o pins = true)
    (all : ∀ d ∈ shell, ∃ p ∈ d,p ⊆ pins) {menu : Domain} (kept : fresh ∈ menu) :
    Feasible o (menu :: shell) := by
  classical
  let external := shell.flatten.filter fun p => decide (p ⊆ pins)
  have approved (p : Clause Nat) (hp : p ∈ external) : p ∈ shell.flatten ∧ p ⊆ pins := by
    obtain ⟨seen,test⟩ := List.mem_filter.mp hp
    exact ⟨seen,of_decide_eq_true test⟩
  let rows := fresh :: external
  have mono : checkPins o [] = true := check_mono (by simp) live
  have both (p q target : Clause Nat) (hp : p ⊆ target) (hq : q ⊆ target)
      (good : checkPins o target = true) : checkPins o (p ++ q) = true :=
    check_mono (fun _ h => (List.mem_append.mp h).elim (hp ·) (hq ·)) good
  have cross (r : Clause Nat) (inside : r ∈ external) : checkPins o (fresh ++ r) = true :=
    profile_transport same (approved r inside).1 (both old r pins oldListed (approved r inside).2 live)
  have works : checkPins o rows.flatten = true := by
    apply (flatten_exact o rows).mpr
    refine ⟨mono,fun p hp q hq => ?_⟩
    rcases List.mem_cons.mp hp with pHead | hpTail
    · subst p
      rcases List.mem_cons.mp hq with qHead | hqTail
      · subst q
        exact both fresh fresh fresh (fun _ h => h) (fun _ h => h) freshLive
      · exact cross q hqTail
    · rcases List.mem_cons.mp hq with qHead | hqTail
      · subst q
        exact check_mono (fun _ h => List.mem_append.mpr (or_comm.mp (List.mem_append.mp h))) (cross p hpTail)
      · exact both p q pins (approved p hpTail).2 (approved q hqTail).2 live
  refine ⟨rows.flatten,works,fun d hd => ?_⟩
  rcases List.mem_cons.mp hd with rfl | hd
  · exact ⟨fresh,kept,fun _ hz => List.mem_flatten.mpr ⟨fresh,by simp [rows],hz⟩⟩
  · obtain ⟨r,hr,subset⟩ := all d hd
    have w : r ∈ external := List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨d,hd,hr⟩,decide_eq_true subset⟩
    exact ⟨r,hr,fun _ h => List.mem_flatten.mpr ⟨r,List.mem_cons_of_mem _ w,h⟩⟩

theorem fuse_exact {o : Oracle} {ds : Domains} {a b : Domain} (ha : a ∈ ds) (hb : b ∈ ds) :
    Feasible o (fuse o ds a b) ↔ Feasible o ds := by
  let shell := rest ds a b
  let joined := pairs o a b
  let menu := choose (decorated o shell.flatten joined)
  constructor
  · rintro ⟨pins,live,all⟩
    obtain ⟨whole,inMenu,covered⟩ := all menu (by simp [fuse,menu,shell,joined])
    obtain ⟨p,hp,q,hq,rfl,_⟩ := pairs_spec.mp (choose_member inMenu)
    refine ⟨pins,live,fun d hd => ?_⟩
    by_cases ca : d = a
    · subst d
      exact ⟨p,hp,fun _ h => covered (List.mem_append_left _ h)⟩
    by_cases cb : d = b
    · subst d
      exact ⟨q,hq,fun _ h => covered (List.mem_append_right _ h)⟩
    have inShell : d ∈ shell := List.mem_filter.mpr ⟨hd,by simp [ca,cb]⟩
    exact all d (List.mem_cons_of_mem menu inShell)
  · rintro ⟨pins,live,all⟩
    obtain ⟨p,hp,coveredP⟩ := all a ha
    obtain ⟨q,hq,coveredQ⟩ := all b hb
    have sub : p ++ q ⊆ pins := fun _ h => (List.mem_append.mp h).elim (coveredP ·) (coveredQ ·)
    have paired : p ++ q ∈ joined := pairs_spec.mpr ⟨p,hp,q,hq,rfl,check_mono sub live⟩
    obtain ⟨fresh,kept,transfer⟩ := choose_rep (context := shell.flatten) paired
    obtain ⟨_,_,_,_,_,freshLive⟩ := pairs_spec.mp (choose_member kept)
    exact feasible_with_rep transfer freshLive sub live (fun d hd => all d (List.mem_filter.mp hd).1) kept

def gate (o : Oracle) (ds : Domains) (a b : Domain) : Option Domains :=
  let out := fuse o ds a b
  if out.length < ds.length ∧ (encDomains out).length ≤ (encDomains ds).length then some out else none

def step (o : Oracle) (ds : Domains) : Option Domains :=
  ds.findSome? fun a => ds.findSome? (gate o ds a)

theorem step_spec {o : Oracle} {ds out : Domains} (hit : step o ds = some out) :
    out.length < ds.length ∧ (encDomains out).length ≤ (encDomains ds).length ∧
      (Feasible o out ↔ Feasible o ds) := by
  obtain ⟨a,ha,hitA⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨b,hb,hitB⟩ := List.exists_of_findSome?_eq_some hitA
  simp only [gate] at hitB
  split at hitB
  · rename_i gain
    obtain rfl := Option.some.inj hitB
    exact ⟨gain.1,gain.2,fuse_exact ha hb⟩
  · contradiction

abbrev State := Oracle × Domains

def tick (p : State) : State := (p.1,(step p.1 p.2).getD p.2)

def close (o : Oracle) (ds : Domains) : Domains := (tick^[ds.length + 1] (o,ds)).2

private theorem iterate_exact (o : Oracle) (ds : Domains) (n : Nat) :
    Feasible o (tick^[n] (o,ds)).2 ↔ Feasible o ds := by
  induction n generalizing ds with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases hit : step o ds with
    | none => simpa only [tick,hit,Option.getD_none] using ih ds
    | some out =>
      simpa only [tick,hit,Option.getD_some] using (ih out).trans (step_spec hit).2.2

theorem close_exact (o : Oracle) (ds : Domains) : Feasible o (close o ds) ↔ Feasible o ds :=
  iterate_exact o ds _

private theorem enough (o : Oracle) (ds : Domains) {n : Nat} (budget : ds.length < n) :
    step o (tick^[n] (o,ds)).2 = none := by
  induction n generalizing ds with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases hit : step o ds with
    | none =>
      have fixed : tick (o,ds) = (o,ds) := by simp [tick,hit]
      simpa only [fixed,Function.iterate_fixed fixed] using hit
    | some out =>
      have next : tick (o,ds) = (o,out) := by simp [tick,hit]
      rw [next]
      exact ih out (by have := (step_spec hit).1; omega)

theorem close_fixed (o : Oracle) (ds : Domains) : step o (close o ds) = none :=
  enough o ds (Nat.lt_succ_self _)

def singletonMenus (f : CNF Nat) : Domains := f.map (List.map fun l => [l])

theorem singletonMenus_exact {base f : CNF Nat} (binary : ∀ r ∈ base,r.length ≤ 2) :
    Feasible (build base) (singletonMenus f) ↔ ChoiceDominance.Model base f := by
  constructor
  · rintro ⟨pins,live,all⟩
    rw [pairwise_extend binary] at live
    obtain ⟨a,model,fit⟩ := (viable_exact binary pins).mp live
    refine ⟨a,model,(CNF.eval_eq_true_iff ..).mpr fun r hr => ?_⟩
    obtain ⟨p,hp,covered⟩ := all _ (List.mem_map_of_mem hr)
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,fit l (covered (by simp))⟩
  · rintro ⟨a,model,all⟩
    let pins := f.flatten.filter (fun l => l.eval a)
    have checked : checkPins (build base) pins = true := by
      rw [pairwise_extend binary]
      exact (viable_exact binary pins).mpr ⟨a,model,fun l hl =>
        (Literal.eval_eq_true_iff a l).mp (List.mem_filter.mp hl).2⟩
    refine ⟨pins,checked,fun d hd => ?_⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
    obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp all r hr)
    refine ⟨[l],List.mem_map_of_mem hl,fun k hk => ?_⟩
    have eq : k = l := List.mem_singleton.mp hk
    subst k
    exact List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨r,hr,hl⟩,(Literal.eval_eq_true_iff a l).mpr yes⟩

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceFusion
