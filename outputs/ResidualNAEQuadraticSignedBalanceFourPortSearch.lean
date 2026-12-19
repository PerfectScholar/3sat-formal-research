import ResidualNAEQuadraticSignedBalanceFourPortGrowth

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Search

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open Constraint (Balances HoldsBalances)
open BoundaryAgreement (support)
open BoundaryProjection (OptionSat)
open BoundaryProjection.Closure (Trial Pending)
open Growth (Bounded)
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def quadruples (xs : List Nat) : List Ports :=
  xs.flatMap fun x=>(TripleProjection.Search.triples xs).map fun t=>(x,t)

def candidates (rs : Balances) : List Ports := quadruples (CNF.distinctVars rs)

theorem candidate_support (rs : Balances) (t : Ports) (tm : t∈candidates rs) :
    ∀ x∈ports t,x∈support rs := by
  obtain ⟨root,hm,here⟩ := List.mem_flatMap.mp tm
  obtain ⟨u,um,rfl⟩ := List.mem_map.mp here
  have rest := TripleProjection.Search.candidate_support rs u um
  intro x xm
  change x∈root::TripleProjection.ports u at xm
  rcases List.mem_cons.mp xm with rfl|xu
  · obtain ⟨r,rm,b,lm⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hm)
    exact List.mem_flatMap.mpr ⟨r,rm,List.mem_map_of_mem lm⟩
  · exact rest x xu

def eligible (rs : Balances) (t : Ports) : Bool :=
  validPorts t && decide (1<(BoundaryDiscover.split (ports t) rs).length)

def trial (k : Nat) (rs : Balances) (t : Ports) : Trial :=
  if eligible rs t then TripleProjection.Search.reduce rs (Aggregate.rewriteAt k t rs) else none

theorem trial_exact (k : Nat) (rs : Balances) (t : Ports) (out : Pending)
    (hit : trial k rs t=some out) : OptionSat out↔OptionSat (some rs) := by
  by_cases h : eligible rs t=true
  · have hh := h
    simp [eligible] at hh
    have ne := (valid_ports t).mp hh.1
    have exactRewrite := Aggregate.rewrite_exact k t rs ne
    cases eq : Aggregate.rewriteAt k t rs with
    | none =>
      have same : out=none := by simpa [trial,h,eq,TripleProjection.Search.reduce] using hit.symm
      subst out
      simpa [eq,OptionSat] using exactRewrite
    | some q =>
      by_cases len : q.dedup.length<rs.length
      · have same : some q.dedup=out := by simpa [trial,h,eq,TripleProjection.Search.reduce,len] using hit
        subst out
        rw [eq] at exactRewrite
        exact (show OptionSat (some q.dedup)↔OptionSat (some q) from by simp [OptionSat,HoldsBalances]).trans exactRewrite
      · simp [trial,h,eq,TripleProjection.Search.reduce,len] at hit
  · simp [trial,h] at hit

theorem trial_some (k : Nat) (rs : Balances) (t : Ports) (out : Balances)
    (hit : trial k rs t=some (some out)) :
    out.length<rs.length ∧ out=(Aggregate.output k t rs).dedup := by
  by_cases h : eligible rs t=true
  · by_cases live : Aggregate.live (Aggregate.combined (Aggregate.reports k t rs))=true
    · have eq : Aggregate.rewriteAt k t rs=some (Aggregate.output k t rs) := by
        simp [Aggregate.rewrite_at_eq,live]
      by_cases len : (Aggregate.output k t rs).dedup.length<rs.length
      · have same : (Aggregate.output k t rs).dedup=out := by
          simpa [trial,h,eq,TripleProjection.Search.reduce,len] using hit
        exact ⟨same ▸ len,same.symm⟩
      · simp [trial,h,eq,TripleProjection.Search.reduce,len] at hit
    · have eq : Aggregate.rewriteAt k t rs=none := by simp [Aggregate.rewrite_at_eq,live]
      simp [trial,h,eq,TripleProjection.Search.reduce] at hit
  · simp [trial,h] at hit

theorem trial_bounded (k : Nat) (rs : Balances) (t : Ports) (tm : t∈candidates rs)
    (w b : Nat) (good : Bounded w b rs) (width : 5≤w) (zero : (encNat 0).length≤b)
    (out : Balances) (hit : trial k rs t=some (some out)) :
    Bounded w (b+Growth.delta) out := by
  obtain ⟨_,rfl⟩ := trial_some k rs t out hit
  have all := Growth.output_bounded k t rs w b good width zero (candidate_support rs t tm)
  exact fun r rm=>all r (List.mem_dedup.mp rm)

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

theorem plan_progress (k : Nat) (rs out : Balances) (hit : plan k rs=some (some out)) :
    out.length<rs.length := by
  obtain ⟨t,_,ht⟩ := plan_origin k rs (some out) hit
  exact (trial_some k rs t out ht).1

theorem plan_bounded (k : Nat) (rs out : Balances) (w b : Nat) (good : Bounded w b rs)
    (width : 5≤w) (zero : (encNat 0).length≤b) (hit : plan k rs=some (some out)) :
    Bounded w (b+Growth.delta) out := by
  obtain ⟨t,tm,ht⟩ := plan_origin k rs (some out) hit
  exact trial_bounded k rs t tm w b good width zero out ht

abbrev Rule := TripleProjection.Search.Fixed.Rule

structure BoundedPlan (run : Rule) : Prop where
  exactness : ∀ rs out,run rs=some out→ (OptionSat out↔OptionSat (some rs))
  progress : ∀ rs out,run rs=some (some out)→ out.length<rs.length
  resources : ∀ rs out w b,Bounded w b rs→ 5≤w→ (encNat 0).length≤b→
    run rs=some (some out)→ Bounded w (b+Growth.delta) out

theorem plan_good (k : Nat) : BoundedPlan (plan k) :=
  ⟨plan_exact k,plan_progress k,plan_bounded k⟩

def jointPlan (k : Nat) (rs : Balances) : Trial :=
  (TripleProjection.Search.Fixed.jointPlan k rs).orElse fun _=>plan k rs

theorem prior_safe (k : Nat) (rs out : Balances) (hit : TripleProjection.Search.Fixed.jointPlan k rs=some (some out)) :
    out.length<rs.length ∧ ∀ r∈out,TripleProjection.Search.RowSafe rs r :=
  (TripleProjection.Search.Fixed.joint_monotone k).progress rs rs out (fun _r rm=>Or.inl rm) hit

theorem joint_good (k : Nat) : BoundedPlan (jointPlan k) := by
  constructor
  · intro rs out hit
    cases h : TripleProjection.Search.Fixed.jointPlan k rs with
    | none => exact plan_exact k rs out (by simpa [jointPlan,h] using hit)
    | some q =>
      have eq : q=out := by simpa [jointPlan,h] using hit
      subst q
      exact (TripleProjection.Search.Fixed.joint_monotone k).exactness rs out h
  · intro rs out hit
    cases h : TripleProjection.Search.Fixed.jointPlan k rs with
    | none => exact plan_progress k rs out (by simpa [jointPlan,h] using hit)
    | some q =>
      have eq : q=some out := by simpa [jointPlan,h] using hit
      subst q
      exact (prior_safe k rs out h).1
  · intro rs out w b good width zero hit
    cases h : TripleProjection.Search.Fixed.jointPlan k rs with
    | none => exact plan_bounded k rs out w b good width zero (by simpa [jointPlan,h] using hit)
    | some q =>
      have eq : q=some out := by simpa [jointPlan,h] using hit
      subst q
      intro r rm
      rcases (prior_safe k rs out h).2 r rm with old|⟨len,names⟩
      · exact (Growth.weaken good le_rfl (Nat.le_add_right _ _)) r old
      · exact ⟨by omega,fun l lm=>(Growth.name_bound w b rs good (names l lm)).trans (Nat.le_add_right _ _)⟩

#print axioms candidate_support
#print axioms trial_exact
#print axioms trial_bounded
#print axioms joint_good

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Search
