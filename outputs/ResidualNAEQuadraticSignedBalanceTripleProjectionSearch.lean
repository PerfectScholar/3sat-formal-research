import ResidualNAEQuadraticSignedBalanceTripleProjectionNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open TripleTable (Ports)
open BoundaryAgreement (support)
open BoundaryProjection (OptionSat)
open BoundaryProjection.Closure (Pending Trial rank)
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

def triples (xs : List Nat) : List Ports :=
  xs.flatMap fun x=>(CliqueBalance.pairs xs).map fun p=>(x,p)

def candidates (rs : Balances) : List Ports := triples (CNF.distinctVars rs)

theorem candidate_support (rs : Balances) (t : Ports) (tm : t∈candidates rs) :
    ∀ x∈ports t,x∈support rs := by
  obtain ⟨root,rm,here⟩ := List.mem_flatMap.mp tm
  obtain ⟨p,pm,rfl⟩ := List.mem_map.mp here
  have names := BoundaryProjection.Closure.pair_names pm
  have inBank (x : Nat) (xm : x∈CNF.distinctVars rs) : x∈support rs := by
    obtain ⟨r,hm,b,lm⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp xm)
    exact List.mem_flatMap.mpr ⟨r,hm,List.mem_map_of_mem lm⟩
  intro x xm
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at xm
  rcases xm with rfl|rfl|rfl
  · exact inBank _ rm
  · exact inBank _ names.1
  · exact inBank _ names.2

def reduce (rs : Balances) (out : Pending) : Trial :=
  match out with
  | none => some none
  | some q => if q.dedup.length<rs.length then some (some q.dedup) else none

def eligible (rs : Balances) (t : Ports) : Bool :=
  validPorts t && decide (1<(BoundaryDiscover.split (ports t) rs).length)

def trial (k : Nat) (rs : Balances) (t : Ports) : Trial :=
  if eligible rs t then reduce rs (rewriteAt k t rs) else none

theorem trial_exact (k : Nat) (rs : Balances) (t : Ports) (out : Pending)
    (hit : trial k rs t=some out) : OptionSat out↔OptionSat (some rs) := by
  by_cases h : eligible rs t=true
  · have hh := h
    simp [eligible] at hh
    have ne := (valid_ports t).mp hh.1
    have exactRewrite := rewrite_exact k t ne rs
    cases eq : rewriteAt k t rs with
    | none =>
      have same : out=none := by simpa [trial,h,eq,reduce] using hit.symm
      subst out
      simpa [eq,OptionSat] using exactRewrite
    | some q =>
      by_cases len : q.dedup.length<rs.length
      · have same : some q.dedup=out := by simpa [trial,h,eq,reduce,len] using hit
        subst out
        rw [eq] at exactRewrite
        exact (show OptionSat (some q.dedup)↔OptionSat (some q) from by simp [OptionSat,HoldsBalances]).trans exactRewrite
      · simp [trial,h,eq,reduce,len] at hit
  · simp [trial,h] at hit

theorem trial_some (k : Nat) (rs : Balances) (t : Ports) (out : Balances)
    (hit : trial k rs t=some (some out)) :
    out.length<rs.length ∧ ∃ q,rewriteAt k t rs=some q ∧ out=q.dedup := by
  by_cases h : eligible rs t=true
  · cases eq : rewriteAt k t rs with
    | none => simp [trial,h,eq,reduce] at hit
    | some q =>
      by_cases len : q.dedup.length<rs.length
      · have same : q.dedup=out := by simpa [trial,h,eq,reduce,len] using hit
        exact ⟨same ▸ len,q,rfl,same.symm⟩
      · simp [trial,h,eq,reduce,len] at hit
  · simp [trial,h] at hit

def RowSafe (orig : Balances) (r : Vertices) : Prop :=
  r∈orig∨(r.length≤3 ∧ ∀ l∈r,l.1∈support orig)

theorem safe_support (orig rs : Balances) (safe : ∀ r∈rs,RowSafe orig r)
    {x : Nat} (xm : x∈support rs) : x∈support orig := by
  obtain ⟨r,rm,xr⟩ := List.mem_flatMap.mp xm
  rcases safe r rm with old|⟨_,fresh⟩
  · exact List.mem_flatMap.mpr ⟨r,old,xr⟩
  · obtain ⟨l,lm,rfl⟩ := List.mem_map.mp xr
    exact fresh l lm

theorem trial_safe (k : Nat) (orig rs : Balances) (t : Ports) (tm : t∈candidates rs)
    (safe : ∀ r∈rs,RowSafe orig r) (out : Balances) (hit : trial k rs t=some (some out)) :
    ∀ r∈out,RowSafe orig r := by
  obtain ⟨_,q,eq,rfl⟩ := trial_some k rs t out hit
  intro r rm
  rw [List.mem_dedup] at rm
  rcases rewrite_row k t rs q eq rm with old|⟨len,fresh⟩
  · exact safe r old
  · exact Or.inr ⟨len,fun l lm=>safe_support orig rs safe (candidate_support rs t tm _ (fresh l lm))⟩

def choose (k : Nat) (rs : Balances) (acc : Trial) (t : Ports) : Trial :=
  acc.orElse fun _=>trial k rs t

def plan (k : Nat) (rs : Balances) : Trial :=
  (candidates rs).foldl (choose k rs) none

theorem fold_origin (k : Nat) (rs : Balances) (ts : List Ports) (acc : Trial) (out : Pending)
    (hit : ts.foldl (choose k rs) acc=some out) :
    acc=some out∨∃ t∈ts,trial k rs t=some out := by
  induction ts generalizing acc with
  | nil => exact Or.inl hit
  | cons t ts ih =>
    rcases ih (choose k rs acc t) hit with head|⟨q,qm,hq⟩
    · cases h : acc with
      | none => exact Or.inr ⟨t,List.mem_cons_self,by simpa [choose,h] using head⟩
      | some q => exact Or.inl (by simpa [choose,h] using head)
    · exact Or.inr ⟨q,List.mem_cons_of_mem _ qm,hq⟩

theorem plan_origin (k : Nat) (rs : Balances) (out : Pending) (hit : plan k rs=some out) :
    ∃ t∈candidates rs,trial k rs t=some out := by
  rcases fold_origin k rs _ none out hit with no|yes
  · contradiction
  · exact yes

theorem plan_exact (k : Nat) (rs : Balances) (out : Pending) (hit : plan k rs=some out) :
    OptionSat out↔OptionSat (some rs) := by
  obtain ⟨t,_,ht⟩ := plan_origin k rs out hit
  exact trial_exact k rs t out ht

theorem plan_progress (k : Nat) (orig rs out : Balances)
    (safe : ∀ r∈rs,RowSafe orig r) (hit : plan k rs=some (some out)) :
    out.length<rs.length ∧ ∀ r∈out,RowSafe orig r := by
  obtain ⟨t,tm,ht⟩ := plan_origin k rs (some out) hit
  exact ⟨(trial_some k rs t out ht).1,trial_safe k orig rs t tm safe out ht⟩

#print axioms candidate_support
#print axioms trial_exact
#print axioms plan_exact
#print axioms plan_progress

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.TripleProjection.Search
