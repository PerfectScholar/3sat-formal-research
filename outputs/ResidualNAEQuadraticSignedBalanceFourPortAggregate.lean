import ResidualNAEQuadraticSignedBalanceFourPortTransfer

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Aggregate

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open FourPortTable (Pattern Mask allows)
open BoundaryAgreement (support Valid)
open BoundaryProjection (OptionSat)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def full : Mask := (true,true,true,true,true,true,true,true)

def meet (a b : Mask) : Mask :=
  (a.1 && b.1,a.2.1 && b.2.1,a.2.2.1 && b.2.2.1,a.2.2.2.1 && b.2.2.2.1,
    a.2.2.2.2.1 && b.2.2.2.2.1,a.2.2.2.2.2.1 && b.2.2.2.2.2.1,
    a.2.2.2.2.2.2.1 && b.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2 && b.2.2.2.2.2.2.2)

theorem allows_full (p : Pattern) : allows full p=true := by
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem allows_meet (a b : Mask) (p : Pattern) :
    allows (meet a b) p=true↔allows a p=true ∧ allows b p=true := by
  rcases p with ⟨x,y,z⟩
  cases x <;> cases y <;> cases z <;> simp [meet,allows]

abbrev Report := Balances×Option Mask

def reports (k : Nat) (t : Ports) (rs : Balances) : List Report :=
  (BoundaryDiscover.split (ports t) rs).map fun q=>(q,mask k t q)

def combined (rs : List Report) : Mask :=
  (rs.map fun q=>q.2.getD full).foldl meet full

def kept (rs : List Report) : List Balances :=
  (rs.filter fun q=>q.2.isNone).map Prod.fst

theorem fold_exact (ms : List Mask) (m : Mask) (p : Pattern) :
    allows (ms.foldl meet m) p=true↔allows m p=true ∧ ∀ q∈ms,allows q p=true := by
  induction ms generalizing m with
  | nil => simp
  | cons q ms ih =>
    simp only [List.foldl_cons,ih,allows_meet,List.forall_mem_cons]
    tauto

theorem combined_exact (rs : List Report) (p : Pattern) :
    allows (combined rs) p=true↔∀ q∈rs,allows (q.2.getD full) p=true := by
  simp only [combined,fold_exact,allows_full,true_and,List.forall_mem_map]

theorem kept_mem (k : Nat) (t : Ports) (rs : Balances) (q : Balances) :
    q∈kept (reports k t rs)↔q∈BoundaryDiscover.split (ports t) rs ∧ mask k t q=none := by
  constructor
  · intro h
    obtain ⟨r,rm,eq⟩ := List.mem_map.mp h
    obtain ⟨origin,unknown⟩ := List.mem_filter.mp rm
    obtain ⟨b,bm,rfl⟩ := List.mem_map.mp origin
    subst q
    exact ⟨bm,by simpa using unknown⟩
  · rintro ⟨qm,unknown⟩
    exact List.mem_map.mpr ⟨(q,mask k t q),
      List.mem_filter.mpr ⟨List.mem_map_of_mem qm,by simp [unknown]⟩,rfl⟩

def Local (t : Ports) (p : Pattern) (rs : Balances) : Prop :=
  ∃ a : Nat→Bool,HoldsBalances a rs ∧ patternOf t a=p

theorem aggregate_exact (k : Nat) (t : Ports) (rs : Balances) (ne : distinct t) (p : Pattern) :
    Local t p rs↔allows (combined (reports k t rs)) p=true ∧
      ∀ q∈kept (reports k t rs),Local t p q := by
  rw [Local,split_relation t rs p ne,combined_exact]
  constructor
  · intro all
    constructor
    · intro r rm
      obtain ⟨q,qm,rfl⟩ := List.mem_map.mp rm
      cases h : mask k t q with
      | none => simp [allows_full]
      | some m => exact (mask_exact k t q ne m h p).mpr (all q qm)
    · intro q qm
      exact all q ((kept_mem k t rs q).mp qm).1
  · rintro ⟨all,keep⟩ q qm
    cases h : mask k t q with
    | none => exact keep q ((kept_mem k t rs q).mpr ⟨qm,h⟩)
    | some m =>
      have ok := all (q,mask k t q) (List.mem_map_of_mem qm)
      exact (mask_exact k t q ne m h p).mp (by simpa [h] using ok)

def base (t : Ports) (rs : Balances) : Nat :=
  ((ports t++support rs).foldl max 0)+1

theorem fold_max_ge (xs : List Nat) (a : Nat) : a≤xs.foldl max a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact (le_max_left a x).trans (ih (max a x))

theorem fold_max_mem (xs : List Nat) (a x : Nat) (h : x∈xs) : x≤xs.foldl max a := by
  induction xs generalizing a with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|hm
    · exact (le_max_right a x).trans (fold_max_ge ys (max a x))
    · exact ih (max a y) hm

theorem base_ports (t : Ports) (rs : Balances) (x : Nat) (xp : x∈ports t) : x<base t rs := by
  have h := fold_max_mem (ports t++support rs) 0 x (List.mem_append_left _ xp)
  unfold base
  omega

theorem base_support (t : Ports) (rs : Balances) (x : Nat) (xp : x∈support rs) : x<base t rs := by
  have h := fold_max_mem (ports t++support rs) 0 x (List.mem_append_right _ xp)
  unfold base
  omega

theorem kept_support (k : Nat) (t : Ports) (rs q : Balances) (qm : q∈kept (reports k t rs))
    {x : Nat} (xm : x∈support q) : x∈support rs := by
  obtain ⟨r,rm,xr⟩ := List.mem_flatMap.mp xm
  exact List.mem_flatMap.mpr ⟨r,(BoundaryDiscover.piece_sublist _ _ ((kept_mem k t rs q).mp qm).1).subset rm,xr⟩

def summary (k : Nat) (t : Ports) (rs : Balances) : Balances :=
  Transfer.emit t (base t rs) (combined (reports k t rs))

def output (k : Nat) (t : Ports) (rs : Balances) : Balances :=
  summary k t rs++(kept (reports k t rs)).flatten

theorem summary_separate (k : Nat) (t : Ports) (rs q : Balances) (qm : q∈kept (reports k t rs))
    {x : Nat} (xs : x∈support (summary k t rs)) (xq : x∈support q) (off : x∉ports t) : False := by
  obtain ⟨r,rm,xr⟩ := List.mem_flatMap.mp xs
  obtain ⟨l,lm,rfl⟩ := List.mem_map.mp xr
  have high := ((Transfer.emit_row t (base t rs) (combined (reports k t rs)) r rm).2 l lm).resolve_left off
  have low := base_support t rs l.1 (kept_support k t rs q qm xq)
  omega

theorem output_valid (k : Nat) (t : Ports) (rs : Balances) :
    Valid (output k t rs) (summary k t rs::kept (reports k t rs)) (ports t) := by
  refine ⟨fun r=>by simp [output,List.mem_flatten],?_⟩
  intro u um v vm x xu xv off
  rcases List.mem_cons.mp um with rfl|uk
  · rcases List.mem_cons.mp vm with rfl|vk
    · rfl
    · exact (summary_separate k t rs v vk xu xv off).elim
  · rcases List.mem_cons.mp vm with rfl|vk
    · exact (summary_separate k t rs u uk xv xu off).elim
    · exact (BoundaryDiscover.valid (ports t) rs).apart u ((kept_mem k t rs u).mp uk).1
        v ((kept_mem k t rs v).mp vk).1 x xu xv off

theorem valid_relation (t : Ports) (rs : Balances) (ps : List Balances) (p : Pattern)
    (ne : distinct t) (good : Valid rs ps (ports t)) :
    Local t p rs↔∀ q∈ps,Local t p q := by
  let pat := realize t p
  have hz : pat t.1=false := by
    rcases ne with ⟨⟨uv,uw,vw⟩,ux,vx,wx⟩
    simp [front] at uv uw
    simp [pat,realize,uv,uw,ux]
  have read : (pat t.2.1,pat t.2.2.1,pat t.2.2.2)=p := by
    have h := realize_pattern t p ne
    simpa [pat,patternOf,CanonicalResidual.ParityElimination.WidthTwo.SupportForest.edgeBit,hz] using h
  have eq := BoundaryAgreement.boundary_exact rs ps (ports t) good t.1 (by simp [ports]) pat hz
  simpa only [Local,agrees_pattern t pat _ hz,read] using eq

theorem output_relation (k : Nat) (t : Ports) (rs : Balances) (ne : distinct t) (p : Pattern) :
    Local t p (output k t rs)↔Local t p rs := by
  rw [valid_relation t _ _ p ne (output_valid k t rs),List.forall_mem_cons,aggregate_exact k t rs ne p]
  unfold Local summary
  rw [Transfer.emit_relation t (base t rs) (combined (reports k t rs)) p ne (base_ports t rs)]

def live (m : Mask) : Bool := FourPortTable.patterns.any (allows m)

theorem live_of_allowed (m : Mask) (p : Pattern) (h : allows m p=true) : live m=true :=
  List.any_eq_true.mpr ⟨p,FourPortTable.in_patterns p,h⟩

def rewriteAt (k : Nat) (t : Ports) (rs : Balances) : Option Balances :=
  let rep := reports k t rs
  let m := combined rep
  if live m then some (Transfer.emit t (base t rs) m++(kept rep).flatten) else none

theorem rewrite_at_eq (k : Nat) (t : Ports) (rs : Balances) :
    rewriteAt k t rs=if live (combined (reports k t rs)) then some (output k t rs) else none := rfl

theorem rewrite_exact (k : Nat) (t : Ports) (rs : Balances) (ne : distinct t) :
    OptionSat (rewriteAt k t rs)↔∃ a : Nat→Bool,HoldsBalances a rs := by
  by_cases h : live (combined (reports k t rs))=true
  · rw [rewrite_at_eq,ite_eq_left h]
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb,_⟩ := (output_relation k t rs ne (patternOf t a)).mp ⟨a,ha,rfl⟩
      exact ⟨b,hb⟩
    · rintro ⟨a,ha⟩
      obtain ⟨b,hb,_⟩ := (output_relation k t rs ne (patternOf t a)).mpr ⟨a,ha,rfl⟩
      exact ⟨b,hb⟩
  · rw [rewrite_at_eq,ite_eq_right h]
    simp only [OptionSat,false_iff]
    rintro ⟨a,fit⟩
    have allowed := ((aggregate_exact k t rs ne (patternOf t a)).mp ⟨a,fit,rfl⟩).1
    exact h (live_of_allowed _ _ allowed)

theorem output_row (k : Nat) (t : Ports) (rs : Balances) (r : Vertices) (rm : r∈output k t rs) :
    r∈rs∨(r.length=5 ∧ ∀ l∈r,l.1∈ports t∨(base t rs≤l.1 ∧ l.1<base t rs+8)) := by
  rcases List.mem_append.mp rm with shared|keptRow
  · exact Or.inr (Transfer.emit_row _ _ _ _ shared)
  · obtain ⟨q,qm,rq⟩ := List.mem_flatten.mp keptRow
    exact Or.inl ((BoundaryDiscover.piece_sublist _ _ ((kept_mem k t rs q).mp qm).1).subset rq)

#print axioms aggregate_exact
#print axioms output_valid
#print axioms output_relation
#print axioms rewrite_exact
#print axioms output_row

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.FourPortProjection.Aggregate
