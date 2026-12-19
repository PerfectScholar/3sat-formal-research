import ResidualNAEQuadraticSignedBalanceBoundaryProjection
import ResidualNAEQuadraticSignedBalanceBoundarySearch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection.Closure

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open BoundaryAgreement (support)
open BoundaryProjection (OptionSat)
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

abbrev Pending := Option Balances
abbrev Trial := Option Pending

def assembled (k : Nat) (rs : Balances) (p : Key) (ps : List Balances) : Trial :=
  if 1<ps.length then
    match (BoundaryProjection.rewritten k p ps).map List.flatten with
    | none => some none
    | some out =>
      let next := out.dedup
      if next.length<rs.length then some (some next) else none
  else none

def trial (k : Nat) (rs : Balances) (p : Key) : Trial :=
  if p.1==p.2 then none
  else assembled k rs p (BoundaryDiscover.split [p.1,p.2] rs)

theorem trial_useful (k : Nat) (rs : Balances) (p : Key) (same : p.1≠p.2)
    (split : 1<(BoundaryDiscover.split [p.1,p.2] rs).length) :
    trial k rs p=
      match BoundaryProjection.rewriteAt k p rs with
      | none => some none
      | some out =>
        let next := out.dedup
        if next.length<rs.length then some (some next) else none := by
  simp [trial,same,assembled,split,BoundaryProjection.rewriteAt]
  cases BoundaryProjection.rewritten k p (BoundaryDiscover.split [p.1,p.2] rs) <;> rfl
theorem trial_exact (k : Nat) (rs : Balances) (p : Key) (out : Pending)
    (hit : trial k rs p=some out) : OptionSat out↔OptionSat (some rs) := by
  by_cases same : p.1=p.2
  · simp [trial,same] at hit
  · by_cases split : 1<(BoundaryDiscover.split [p.1,p.2] rs).length
    · have exactRewrite := BoundaryProjection.rewrite_exact k p same rs
      cases h : BoundaryProjection.rewriteAt k p rs with
      | none =>
        have eq : out=none := by simpa [trial_useful k rs p same split,h] using hit.symm
        subst out
        rwa [h] at exactRewrite
      | some q =>
        by_cases shorter : q.dedup.length<rs.length
        · have eq : some q.dedup=out := by
            simpa [trial_useful k rs p same split,h,shorter] using hit
          subst out
          rw [h] at exactRewrite
          exact (show OptionSat (some q.dedup)↔OptionSat (some q) from by simp [OptionSat,HoldsBalances]).trans exactRewrite
        · simp [trial_useful k rs p same split,h,shorter] at hit
    · simp [trial,same,assembled,split] at hit

theorem trial_some (k : Nat) (rs : Balances) (p : Key) (out : Balances)
    (hit : trial k rs p=some (some out)) :
    out.length<rs.length ∧ ∃ q,BoundaryProjection.rewriteAt k p rs=some q ∧ out=q.dedup := by
  by_cases same : p.1=p.2
  · simp [trial,same] at hit
  · by_cases split : 1<(BoundaryDiscover.split [p.1,p.2] rs).length
    · cases h : BoundaryProjection.rewriteAt k p rs with
      | none => simp [trial_useful k rs p same split,h] at hit
      | some q =>
        by_cases shorter : q.dedup.length<rs.length
        · have eq : q.dedup=out := by simpa [trial_useful k rs p same split,h,shorter] using hit
          exact ⟨eq ▸ shorter,q,rfl,eq.symm⟩
        · simp [trial_useful k rs p same split,h,shorter] at hit
    · simp [trial,same,assembled,split] at hit

theorem trial_row (k : Nat) (rs : Balances) (p : Key) (out : Balances)
    (hit : trial k rs p=some (some out)) {r : Vertices} (rm : r∈out) :
    r∈rs∨r=ModFour.pinRow (p,false)∨r=ModFour.pinRow (p,true) := by
  obtain ⟨_,q,h,eq⟩ := trial_some k rs p out hit
  rw [eq,List.mem_dedup] at rm
  exact BoundaryProjection.rewrite_row k p rs q h rm

def choose (k : Nat) (rs : Balances) (acc : Trial) (p : Key) : Trial :=
  acc.orElse fun _=>trial k rs p

def plan (k : Nat) (rs : Balances) : Trial :=
  (BoundarySearch.candidates rs).foldl (choose k rs) none

theorem fold_origin (k : Nat) (rs : Balances) (ps : List Key) (acc : Trial) (out : Pending)
    (hit : ps.foldl (choose k rs) acc=some out) :
    acc=some out∨∃ p∈ps,trial k rs p=some out := by
  induction ps generalizing acc with
  | nil => exact Or.inl hit
  | cons p ps ih =>
    rcases ih (choose k rs acc p) hit with head|⟨q,qm,hq⟩
    · cases h : acc with
      | none => exact Or.inr ⟨p,List.mem_cons_self,by simpa [choose,h] using head⟩
      | some q => exact Or.inl (by simpa [choose,h] using head)
    · exact Or.inr ⟨q,List.mem_cons_of_mem _ qm,hq⟩

theorem plan_origin (k : Nat) (rs : Balances) (out : Pending) (hit : plan k rs=some out) :
    ∃ p∈BoundarySearch.candidates rs,trial k rs p=some out := by
  rcases fold_origin k rs _ none out hit with no|yes
  · contradiction
  · exact yes

def advance (k : Nat) (s : Pending) : Pending :=
  match s with
  | none => none
  | some rs => (plan k rs).getD (some rs)

def rank (s : Pending) : Nat :=
  match s with
  | none => 0
  | some rs => rs.length+1

theorem advance_exact (k : Nat) (s : Pending) : OptionSat (advance k s)↔OptionSat s := by
  cases s with
  | none => rfl
  | some rs =>
    cases h : plan k rs with
    | none => simp [advance,h]
    | some out =>
      obtain ⟨p,_,hit⟩ := plan_origin k rs out h
      simpa [advance,h] using trial_exact k rs p out hit

theorem advance_strict (k : Nat) (s : Pending) (changed : advance k s≠s) :
    rank (advance k s)<rank s := by
  cases s with
  | none => exact (changed rfl).elim
  | some rs =>
    cases h : plan k rs with
    | none => exact (changed (by simp [advance,h])).elim
    | some out =>
      cases out with
      | none => simp [advance,h,rank]
      | some q =>
        obtain ⟨p,_,hit⟩ := plan_origin k rs (some q) h
        have short := (trial_some k rs p q hit).1
        simp [advance,h,rank,short]

theorem iterate_exact (k : Nat) (s : Pending) (n : Nat) :
    OptionSat ((advance k)^[n] s)↔OptionSat s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_exact k _).trans ih

theorem settle (k : Nat) (s : Pending) (n : Nat) (enough : rank s≤n) :
    advance k ((advance k)^[n] s)=(advance k)^[n] s := by
  induction n generalizing s with
  | zero =>
    change advance k s=s
    by_contra changed
    have lt := advance_strict k s changed
    omega
  | succ n ih =>
    by_cases fixed : advance k s=s
    · rw [Function.iterate_fixed fixed _]
      exact fixed
    · rw [Function.iterate_succ_apply]
      exact ih (advance k s) (by have := advance_strict k s fixed; omega)

def close (k : Nat) (rs : Balances) : Pending := (advance k)^[rs.length+1] (some rs)

theorem close_exact (k : Nat) (rs : Balances) : OptionSat (close k rs)↔OptionSat (some rs) := iterate_exact k _ _

theorem close_fixed (k : Nat) (rs : Balances) : advance k (close k rs)=close k rs :=
  settle k (some rs) _ (by rfl)

def RowSafe (orig : Balances) (r : Vertices) : Prop :=
  r∈orig∨∃ p : Key,∃ b : Bool,p.1∈support orig ∧ p.2∈support orig ∧ r=ModFour.pinRow (p,b)

theorem safe_support (orig rs : Balances) (safe : ∀ r∈rs,RowSafe orig r)
    {x : Nat} (xm : x∈support rs) : x∈support orig := by
  obtain ⟨r,rm,xr⟩ := List.mem_flatMap.mp xm
  rcases safe r rm with same|⟨p,b,pm,qm,eq⟩
  · exact List.mem_flatMap.mpr ⟨r,same,xr⟩
  · subst r
    simp [ModFour.pinRow] at xr
    rcases xr with h|h
    · exact h.symm ▸ pm
    · exact h.symm ▸ qm

theorem pair_names {xs : List Nat} {p : Key} (pm : p∈CliqueBalance.pairs xs) :
    p.1∈xs ∧ p.2∈xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [CliqueBalance.pairs_cons] at pm
    rcases List.mem_append.mp pm with head|tail
    · obtain ⟨y,ym,rfl⟩ := List.mem_map.mp head
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ ym⟩
    · obtain ⟨a,b⟩ := ih tail
      exact ⟨List.mem_cons_of_mem _ a,List.mem_cons_of_mem _ b⟩

theorem candidate_support (rs : Balances) (p : Key) (pm : p∈BoundarySearch.candidates rs) :
    p.1∈support rs ∧ p.2∈support rs := by
  have both := pair_names pm
  have fromName (x : Nat) (xm : x∈CNF.distinctVars rs) : x∈support rs := by
    obtain ⟨r,rm,b,lm⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp xm)
    exact List.mem_flatMap.mpr ⟨r,rm,List.mem_map_of_mem lm⟩
  exact ⟨fromName _ both.1,fromName _ both.2⟩

theorem trial_safe (k : Nat) (orig rs : Balances) (p : Key) (pm : p∈BoundarySearch.candidates rs)
    (safe : ∀ r∈rs,RowSafe orig r) (out : Balances) (hit : trial k rs p=some (some out)) :
    ∀ r∈out,RowSafe orig r := by
  have names := candidate_support rs p pm
  have first := safe_support orig rs safe names.1
  have second := safe_support orig rs safe names.2
  intro r rm
  rcases trial_row k rs p out hit rm with prior|eq|eq
  · exact safe r prior
  · exact Or.inr ⟨p,false,first,second,eq⟩
  · exact Or.inr ⟨p,true,first,second,eq⟩

theorem advance_resources (k : Nat) (orig rs out : Balances)
    (safe : ∀ r∈rs,RowSafe orig r) (hit : advance k (some rs)=some out) :
    out.length≤rs.length ∧ ∀ r∈out,RowSafe orig r := by
  cases h : plan k rs with
  | none =>
    have eq : rs=out := by simpa [advance,h] using hit
    subst out
    exact ⟨le_rfl,safe⟩
  | some trialOut =>
    have eq : trialOut=some out := by simpa [advance,h] using hit
    subst trialOut
    obtain ⟨p,pm,found⟩ := plan_origin k rs (some out) h
    exact ⟨(trial_some k rs p out found).1.le,trial_safe k orig rs p pm safe out found⟩

theorem reachable (k : Nat) (rs : Balances) (n : Nat) (out : Balances)
    (hit : (advance k)^[n] (some rs)=some out) :
    out.length≤rs.length ∧ ∀ r∈out,RowSafe rs r := by
  induction n generalizing out with
  | zero =>
    have eq : rs=out := Option.some.inj hit
    subst out
    exact ⟨le_rfl,fun r rm=>Or.inl rm⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hit
    cases h : (advance k)^[n] (some rs) with
    | none => simp [advance,h] at hit
    | some prior =>
      rw [h] at hit
      obtain ⟨len,safe⟩ := ih prior h
      obtain ⟨next,nsafe⟩ := advance_resources k rs prior out safe hit
      exact ⟨next.trans len,nsafe⟩

abbrev Marked := Bool×Pending

def fastTick (k : Nat) (s : Marked) : Marked :=
  if s.1 then s else let next:=advance k s.2; (next==s.2,next)

theorem fast_step (k : Nat) (s : Marked) (stable : s.1=true→advance k s.2=s.2) :
    (fastTick k s).2=advance k s.2 ∧ ((fastTick k s).1=true→advance k (fastTick k s).2=(fastTick k s).2) := by
  rcases s with ⟨b,ps⟩
  cases b with
  | false =>
    simp only [fastTick,Bool.false_eq_true,ite_false]
    refine ⟨trivial,?_⟩
    intro eq
    have same := beq_iff_eq.mp eq
    rw [same]
    exact same
  | true => have h := stable rfl; simp [fastTick,h]

def fastClose (k : Nat) (rs : Balances) : Pending := ((fastTick k)^[rs.length+1] (false,some rs)).2

theorem fast_iterate (k : Nat) (rs : Balances) (n : Nat) :
    (((fastTick k)^[n] (false,some rs))).2=(advance k)^[n] (some rs) ∧
      (((fastTick k)^[n] (false,some rs)).1=true→
        advance k (((fastTick k)^[n] (false,some rs)).2)=((fastTick k)^[n] (false,some rs)).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have step := fast_step k _ ih.2
    exact ⟨step.1.trans (congrArg (advance k) ih.1),step.2⟩

theorem fast_close_eq (k : Nat) (rs : Balances) : fastClose k rs=close k rs := (fast_iterate k rs (rs.length+1)).1

theorem fast_close_exact (k : Nat) (rs : Balances) : OptionSat (fastClose k rs)↔OptionSat (some rs) := by
  rw [fast_close_eq]
  exact close_exact k rs

theorem fast_close_fixed (k : Nat) (rs : Balances) : advance k (fastClose k rs)=fastClose k rs := by
  rw [fast_close_eq]
  exact close_fixed k rs

#print axioms trial_exact
#print axioms trial_some
#print axioms plan_origin
#print axioms advance_exact
#print axioms reachable
#print axioms fast_close_exact
#print axioms fast_close_fixed

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.BoundaryProjection.Closure
