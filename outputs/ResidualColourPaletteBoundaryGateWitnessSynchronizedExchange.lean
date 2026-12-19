import ResidualColourPaletteBoundaryGateWitnessJointRefutationNative

/-! Transfer a witness and its only possible retained blocker together.
The other witness's blockers are harmless when they already conflict with
the first witness in the old model. -/
namespace CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (Oracle build)
open CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.Shortening (Lit Binary)

set_option maxRecDepth 6500
set_option maxHeartbeats 2200000

abbrev Move := Record × Record
abbrev Query := Oracle × Book
abbrev Model := BinaryClauseMinimum.Model

def without (ls : Clause Nat) (x u : Lit) : Clause Nat :=
  removeLiteral (removeLiteral (ls,x),u)

def aligned (o : Oracle) (p : Move) : Bool :=
  let x := p.1.1.2
  let u := p.2.1.2
  (without p.1.2 x u).all (fun t => conflict (o,u,t)) &&
    (without p.2.2 x u).all (fun t => conflict (o,x,t))

def gate (o : Oracle) (p : Move) : Bool :=
  let x := p.1.1.2
  let u := p.2.1.2
  let y := p.1.1.1
  let w := p.2.1.1
  (u != x) && (w != x) && p.1.2.contains u && !conflict (o,y,w) &&
    (without p.1.2 x u).isEmpty &&
    (without p.2.2 x u).all (fun t => conflict (o,x,t))

def forLeft (q : Query × Record) : Option Move :=
  q.1.2.findSome? fun r =>
    if gate q.1.1 (q.2,r) then some (q.2,r) else none

def choose (q : Query) : Option Move := q.2.findSome? fun r => forLeft (q,r)

theorem without_exact {ls : Clause Nat} {x u t : Lit} :
    t ∈ without ls x u ↔ t ∈ ls ∧ t ≠ x ∧ t ≠ u := by
  simp only [without,remove_mem,and_assoc]

theorem aligned_exact {o : Oracle} {x y u w : Lit} {a c : Clause Nat} :
    aligned o (((y,x),a),((w,u),c)) = true ↔
      (∀ t ∈ without a x u,conflict (o,u,t) = true) ∧
      (∀ t ∈ without c x u,conflict (o,x,t) = true) := by
  simp only [aligned,Bool.and_eq_true,List.all_eq_true]

private theorem model_subset {b : CNF Nat} {ps qs : Clause Nat} (model : Model b ps)
    (sub : qs ⊆ ps) : Model b qs := by
  obtain ⟨a,base,selected⟩ := model
  exact ⟨a,base,fun t h => selected _ (sub h)⟩

private theorem model_pair {b : CNF Nat} (thin : Binary b) {ps : Clause Nat}
    (model : Model b ps) {u v : Lit} (hu : u ∈ ps) (hv : v ∈ ps) :
    conflict (build b,u,v) = false :=
  (pair_compatible thin u v).mpr
    (model_subset model (List.cons_subset.mpr ⟨hu,List.cons_subset.mpr ⟨hv,List.nil_subset _⟩⟩))

private theorem reverse_pair {b : CNF Nat} (thin : Binary b) {u v : Lit}
    (p : conflict (build b,u,v) = false) : conflict (build b,v,u) = false :=
  model_pair thin ((pair_compatible thin u v).mp p) (by simp) (by simp)

private theorem extend_with_pair {b : CNF Nat} (thin : Binary b) {ps : Clause Nat}
    {y w : Lit} (before : Model b ps) (pair : conflict (build b,y,w) = false)
    (fitsRest : ∀ t ∈ ps,conflict (build b,y,t) = false ∧ conflict (build b,w,t) = false) :
    Model b (y::w::ps) := by
  have witness := (pair_compatible thin y w).mp pair
  have yy := model_pair thin witness (u := y) (v := y) (by simp) (by simp)
  have ww := model_pair thin witness (u := w) (v := w) (by simp) (by simp)
  have live : b.Satisfiable := by
    obtain ⟨a,good,_⟩ := before
    exact ⟨a,good⟩
  have clean : clashes (build b,ps) = false :=
    conflict_free_iff.mpr (fun _ h _ k => model_pair thin before h k)
  have withW : clashes (build b,w::ps) = false := by
    apply replacement_compatible_iff.mpr
    exact ⟨clean,fits_exact.mpr ⟨ww,fun t ht =>
      ⟨(fitsRest t ht).2,reverse_pair thin (fitsRest t ht).2⟩⟩⟩
  apply extend_pins thin live
  apply replacement_compatible_iff.mpr
  refine ⟨withW,fits_exact.mpr ⟨yy,fun t ht => ?_⟩⟩
  rcases List.mem_cons.mp ht with rfl | tail
  · exact ⟨pair,reverse_pair thin pair⟩
  · exact ⟨(fitsRest _ tail).1,reverse_pair thin (fitsRest _ tail).1⟩

def Transfers (b : CNF Nat) (alpha : Clause Nat) (x u y w : Lit) : Prop :=
  ∀ ps : Clause Nat,ps ⊆ without alpha x u → Model b (x::u::ps) → Model b (y::w::ps)

theorem aligned_iff_transfers {b : CNF Nat} (thin : Binary b)
    {alpha a c : Clause Nat} {x u y w : Lit}
    (left : Lists (build b) alpha x y a) (right : Lists (build b) alpha u w c)
    (sourcePair : conflict (build b,x,u) = false) (targetPair : conflict (build b,y,w) = false) :
    aligned (build b) (((y,x),a),((w,u),c)) = true ↔ Transfers b alpha x u y w := by
  have transferFits {t : Lit} (known : t ∈ without alpha x u) {old new opposite : Lit} {bs : Clause Nat}
      (lists : Lists (build b) alpha old new bs)
      (complete : ∀ r ∈ without bs x u,conflict (build b,opposite,r) = true)
      (before : conflict (build b,old,t) = false) (other : conflict (build b,opposite,t) = false) :
      conflict (build b,new,t) = false := by
    obtain ⟨live,nx,nu⟩ := without_exact.mp known
    apply Bool.eq_false_iff.mpr
    intro clash
    have inList := (lists t).mpr ⟨live,by simp [blocked,before,clash]⟩
    exact Bool.false_ne_true (other.symm.trans (complete _ (without_exact.mpr ⟨inList,nx,nu⟩)))
  constructor
  · rintro allowed ps inside BEFORE
    obtain ⟨canY,canW⟩ := aligned_exact.mp allowed
    apply extend_with_pair thin (model_subset BEFORE (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) targetPair
    intro t ht
    have pin : t ∈ x::u::ps := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
    have xOK := model_pair thin BEFORE List.mem_cons_self pin
    have uOK := model_pair thin BEFORE (List.mem_cons_of_mem _ List.mem_cons_self) pin
    exact ⟨transferFits (inside ht) left canY xOK uOK,transferFits (inside ht) right canW uOK xOK⟩
  · intro transfer
    apply aligned_exact.mpr
    have originalTriple {t : Lit} (xt : conflict (build b,x,t) = false)
        (ut : conflict (build b,u,t) = false) : Model b (x::u::[t]) := by
      have source := (pair_compatible thin x t).mp xt
      have single := model_subset source (fun l hl => List.mem_cons_of_mem x hl)
      exact extend_with_pair thin single sourcePair (fun l hl => by
        obtain rfl := List.mem_singleton.mp hl
        exact ⟨xt,ut⟩)
    constructor
    · intro t found
      obtain ⟨member,nx,nu⟩ := without_exact.mp found
      obtain ⟨present,blockedT⟩ := (left t).mp member
      have bits : conflict (build b,x,t) = false ∧ conflict (build b,y,t) = true := by
        simpa [blocked] using blockedT
      cases cond : conflict (build b,u,t)
      · exfalso
        have one : [t] ⊆ without alpha x u := fun l h => List.mem_singleton.mp h ▸
          without_exact.mpr ⟨present,nx,nu⟩
        have after := transfer [t] one (originalTriple bits.1 cond)
        have good := model_pair thin after List.mem_cons_self (by simp : t ∈ y::w::[t])
        exact Bool.false_ne_true (good.symm.trans bits.2)
      · rfl
    · intro t found
      obtain ⟨member,nx,nu⟩ := without_exact.mp found
      obtain ⟨present,blockedT⟩ := (right t).mp member
      have bits : conflict (build b,u,t) = false ∧ conflict (build b,w,t) = true := by
        simpa [blocked] using blockedT
      cases cond : conflict (build b,x,t)
      · exfalso
        have one : [t] ⊆ without alpha x u := fun l h => List.mem_singleton.mp h ▸
          without_exact.mpr ⟨present,nx,nu⟩
        have after := transfer [t] one (originalTriple cond bits.1)
        have good := model_pair thin after (List.mem_cons_of_mem _ List.mem_cons_self) (by simp : t ∈ y::w::[t])
        exact Bool.false_ne_true (good.symm.trans bits.2)
      · rfl

theorem choose_some {q : Query} {p : Move} (found : choose q = some p) :
    p.1 ∈ q.2 ∧ p.2 ∈ q.2 ∧ gate q.1 p = true := by
  change q.2.findSome? (fun r => forLeft (q,r)) = some p at found
  obtain ⟨earlier,l,later,split,hit,_⟩ := List.findSome?_eq_some_iff.mp found
  change q.2.findSome? (fun r => if gate q.1 (l,r) then some (l,r) else none) = some p at hit
  obtain ⟨initial,r,rest,parts,works,_⟩ := List.findSome?_eq_some_iff.mp hit
  by_cases good : gate q.1 (l,r) = true
  · have eq : (l,r) = p := by simpa [good] using works
    subst p
    exact ⟨by rw [split]; exact List.mem_append_right _ List.mem_cons_self,
      by rw [parts]; exact List.mem_append_right _ List.mem_cons_self,good⟩
  · simp [good] at works

theorem cut_sat_of_cover {b rs : CNF Nat} {x : Lit} {ps : Clause Nat}
    (inside : ps ⊆ survivors rs x) (coverage : covers (rs,ps) = true) (valid : Model b ps) :
    (b ++ TwoWay.cut rs x).Satisfiable := by
  obtain ⟨a,base,pins⟩ := valid
  have rows : (TwoWay.cut rs x).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨old,seen,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,atR,hit⟩ := covers_exact.mp coverage _ seen
    exact (Clause.eval_eq_true_iff ..).mpr ⟨t,narrowRow_exact.mpr ⟨atR,inside hit⟩,pins _ hit⟩
  exact ⟨a,by simp [CNF.eval_append,base,rows]⟩

theorem next_cover {rs : CNF Nat} {pool : Clause Nat} {x y : Lit}
    (hit : hits rs (y,x) = true) (all : covers (rs,pool) = true) :
    covers (rs,y::removeLiteral (pool,x)) = true := by
  apply Exchange.replacement_covers_iff.mpr
  apply Exchange.coversEach_exact.mpr
  intro r hr
  obtain ⟨known,only⟩ := (Exchange.affected_private_iff (l := x) all).mp hr
  exact hits_exact.mp hit _ known only.1

def RequiredWith (b rs : CNF Nat) (x u : Lit) : Prop :=
  ∀ m : Nat → Bool,b.eval m = true → rs.eval m = true → m x.1 = x.2 → m u.1 = u.2

def TransfersAlone (b : CNF Nat) (alpha : Clause Nat) (x u y : Lit) : Prop :=
  ∀ ps : Clause Nat,ps ⊆ without alpha x u → Model b (x::ps) → Model b (y::ps)

theorem cut_exact_of {b rs : CNF Nat} {x u y w : Lit}
    (liveU : u ∈ alphabet rs) (hasY : y ∈ survivors rs x) (hasW : w ∈ survivors rs x)
    (hitY : hits rs (y,x) = true) (hitW : hits rs (w,u) = true)
    (goTogether : Transfers b (alphabet rs) x u y w)
    (alternative : TransfersAlone b (alphabet rs) x u y ∨ RequiredWith b rs x u) :
    (b ++ TwoWay.cut rs x).Satisfiable ↔ (b ++ rs).Satisfiable := by
  constructor
  · rintro ⟨m,good⟩
    obtain ⟨base,short⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans good)
    have full : rs.eval m = true := by
      apply (CNF.eval_eq_true_iff ..).mpr
      intro r hr
      have row := (CNF.eval_eq_true_iff ..).mp short _ (List.mem_map_of_mem hr)
      obtain ⟨t,atR,on⟩ := (Clause.eval_eq_true_iff ..).mp row
      exact (Clause.eval_eq_true_iff ..).mpr ⟨t,(narrowRow_exact.mp atR).1,on⟩
    exact ⟨m,by simp [CNF.eval_append,base,full]⟩
  · rintro ⟨m,good⟩
    obtain ⟨base,full⟩ := Bool.and_eq_true_iff.mp ((CNF.eval_append ..).symm.trans good)
    let pool := (alphabet rs).filter fun t => m t.1 == t.2
    have covered : covers (rs,pool) = true := by
      apply covers_exact.mpr
      intro r hr
      obtain ⟨t,here,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp full _ hr)
      have live := alphabet_exact.mpr (List.mem_flatten.mpr ⟨r,hr,here⟩)
      exact ⟨t,here,List.mem_filter.mpr ⟨live,beq_iff_eq.mpr on⟩⟩
    have original : Model b pool := ⟨m,base,fun _ h => beq_iff_eq.mp (List.mem_filter.mp h).2⟩
    have known : pool ⊆ alphabet rs := List.filter_sublist.subset
    by_cases hasX : x ∈ pool
    · by_cases hasU : u ∈ pool
      · let rest := without pool x u
        have inRest : rest ⊆ without (alphabet rs) x u := fun t ht => by
          obtain ⟨old,nx,nu⟩ := without_exact.mp ht
          exact without_exact.mpr ⟨known old,nx,nu⟩
        have old : Model b (x::u::rest) := by
          apply model_subset original
          exact List.cons_subset.mpr ⟨hasX,List.cons_subset.mpr ⟨hasU,fun _ h => (without_exact.mp h).1⟩⟩
        have next := goTogether rest inRest old
        have inside : y::w::rest ⊆ survivors rs x :=
          List.cons_subset.mpr ⟨hasY,List.cons_subset.mpr ⟨hasW,fun t ht => by
            obtain ⟨old,nx,_⟩ := without_exact.mp (inRest ht)
            exact survivors_exact.mpr ⟨old,nx⟩⟩⟩
        have all : covers (rs,y::w::rest) = true := by
          apply covers_exact.mpr
          intro r hr
          obtain ⟨t,seen,on⟩ := covers_exact.mp covered _ hr
          by_cases nx : t = x
          · subst t
            exact ⟨y,hits_exact.mp hitY _ hr seen,List.mem_cons_self⟩
          by_cases nu : t = u
          · subst t
            exact ⟨w,hits_exact.mp hitW _ hr seen,List.mem_cons_of_mem _ List.mem_cons_self⟩
          exact ⟨t,seen,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (without_exact.mpr ⟨on,nx,nu⟩))⟩
        exact cut_sat_of_cover inside all next
      · rcases alternative with single | forced
        · let rest := removeLiteral (pool,x)
          have inRest : rest ⊆ without (alphabet rs) x u := fun t ht => by
            obtain ⟨old,nx⟩ := remove_mem.mp ht
            exact without_exact.mpr ⟨known old,nx,fun eq => hasU (eq ▸ old)⟩
          have old : Model b (x::rest) :=
            model_subset original (List.cons_subset.mpr ⟨hasX,fun _ ht => (remove_mem.mp ht).1⟩)
          have goes := single rest inRest old
          exact cut_sat_of_cover
            (List.cons_subset.mpr ⟨hasY,fun _ ht => survivors_exact.mpr
              ⟨(without_exact.mp (inRest ht)).1,(remove_mem.mp ht).2⟩⟩)
            (next_cover hitY covered) goes
        · have xOn := beq_iff_eq.mp (List.mem_filter.mp hasX).2
          have uOn := forced m base full xOn
          exact (hasU (List.mem_filter.mpr ⟨liveU,beq_iff_eq.mpr uOn⟩)).elim
    · have inside : pool ⊆ survivors rs x := fun t ht =>
        survivors_exact.mpr ⟨known ht,fun eq => hasX (eq ▸ ht)⟩
      exact cut_sat_of_cover inside covered original

theorem chosen_cut_exact {b rs : CNF Nat} (thin : Binary b) {cs : Book} {p : Move}
    (valid : Correct (build b) rs cs) (chosen : choose (build b,cs) = some p) :
    (b ++ TwoWay.cut rs p.1.1.2).Satisfiable ↔ (b ++ rs).Satisfiable := by
  obtain ⟨inA,inC,pass⟩ := choose_some chosen
  rcases p with ⟨⟨⟨y,x⟩,a⟩,⟨⟨w,u⟩,c⟩⟩
  simp only [gate,Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem,Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨⟨⟨_,wx⟩,blockedU⟩,pairYW⟩,empty⟩,opposite⟩ := pass
  obtain ⟨liveY,_,yx,hitY,lists⟩ := valid.1 _ _ inA
  obtain ⟨liveW,liveU,_,hitW,listsW⟩ := valid.1 _ _ inC
  have pairXU : conflict (build b,x,u) = false := by
    have charged := ((lists u).mp blockedU).2
    simpa only [blocked,Bool.not_eq_true'] using (Bool.and_eq_true_iff.mp charged).1
  have emptyLeft : without a x u = [] := List.isEmpty_iff.mp empty
  have alignedMove : aligned (build b) (((y,x),a),((w,u),c)) = true := by
    simp [aligned,emptyLeft,opposite]
  have goTogether := (aligned_iff_transfers thin lists listsW pairXU pairYW).mp alignedMove
  have newPair := (pair_compatible thin y w).mp pairYW
  have yViable := model_pair thin newPair (u := y) (v := y) (by simp) (by simp)
  have hasY : y ∈ survivors rs x := survivors_exact.mpr ⟨liveY,yx⟩
  have hasW : w ∈ survivors rs x := survivors_exact.mpr ⟨liveW,wx⟩
  apply cut_exact_of liveU hasY hasW hitY hitW goTogether
  left
  intro rest inRest old
  have inside : rest ⊆ alphabet rs := fun _ ht => (without_exact.mp (inRest ht)).1
  apply (extend_iff_no_blocker thin lists yViable inside old).mpr
  intro t ht found
  obtain ⟨_,nx,nu⟩ := without_exact.mp (inRest ht)
  have invalid : t ∈ without a x u := without_exact.mpr ⟨found,nx,nu⟩
  rw [emptyLeft] at invalid
  exact List.not_mem_nil invalid

end CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase.FunctionalReach.Roots.Semantic.PairDemands.Latent.Generated.Saturation.MinimalPins.Exchange.Dominance.Blockers.TwoWay.PrivateBlockers.Joint.Refutation.Synchronized
