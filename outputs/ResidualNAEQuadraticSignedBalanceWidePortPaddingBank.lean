import ResidualNAEQuadraticSignedBalanceWidePortPadding

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Padding.Bank

open Cslib.Logic.PL
open Constraint (Balances HoldsBalances)
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def Mixed (a : Nat→Bool) (r : Vertices) : Prop :=
  0<r.countP (Literal.eval a) ∧ r.countP (Literal.eval a)<r.length

theorem mixed_agree (r : Vertices) (a b : Nat→Bool) (agree : ∀ l∈r,a l.1=b l.1) :
    Mixed a r↔Mixed b r := by rw [Mixed,Mixed,count_agree r a b agree]

def padded (r : Vertices) (base : Nat) : Vertices := r++helpers base (r.length-3)

theorem row_at (r : Vertices) (a : Nat→Bool) (base : Nat) (enough : 3≤r.length)
    (scope : ∀ l∈r,l.1<base) :
    (∃ b : Nat→Bool,(∀ x<base,b x=a x) ∧ |tally b (padded r base)|≤1)↔Mixed a r := by
  unfold Mixed
  rw [←exact_count r.length (r.countP (Literal.eval a)) enough]
  constructor
  · rintro ⟨b,same,fit⟩
    have count := count_agree r b a (fun l lm=>same l.1 (scope l lm))
    refine ⟨(helpers base (r.length-3)).countP (Literal.eval b),?_,?_⟩
    · simpa [helper_length] using (List.countP_le_length (l:=helpers base (r.length-3)) (p:=Literal.eval b))
    · simpa [padded,tally,List.countP_append,count,helper_length] using fit
  · rintro ⟨j,hj,fit⟩
    let b := extend a base j
    have same : ∀ x<base,b x=a x := fun x hx=>by simp [b,extend,hx]
    have count := count_agree r b a (fun l lm=>same l.1 (scope l lm))
    have hc := helper_count a base (r.length-3) j hj
    exact ⟨b,same,by simpa [padded,tally,List.countP_append,count,helper_length,b,hc] using fit⟩

theorem padded_scope (r : Vertices) (base : Nat) (scope : ∀ l∈r,l.1<base)
    (l : Vertex) (lm : l∈padded r base) : l.1<base+(r.length-3) := by
  rcases List.mem_append.mp lm with old|fresh
  · have h := scope l old
    omega
  · obtain ⟨j,jm,rfl⟩ := List.mem_map.mp fresh
    have h := List.mem_range.mp jm
    simp only
    omega

def compile (base : Nat) : Balances→Balances
  | []=>[]
  | r::rs=>padded r base::compile (base+(r.length-3)) rs

theorem compile_exact (rs : Balances) (base : Nat) (a : Nat→Bool)
    (width : ∀ r∈rs,3≤r.length) (scope : ∀ r∈rs,∀ l∈r,l.1<base) :
    (∃ b : Nat→Bool,(∀ x<base,b x=a x) ∧ HoldsBalances b (compile base rs))↔∀ r∈rs,Mixed a r := by
  induction rs generalizing base a with
  | nil =>
    constructor
    · simp
    · intro _
      exact ⟨a,fun _ _=>rfl,by simp [compile,HoldsBalances]⟩
  | cons r rs ih =>
    have tailWidth : ∀ q∈rs,3≤q.length := fun q qm=>width q (List.mem_cons_of_mem _ qm)
    have hereScope := scope r List.mem_cons_self
    have hereWidth := width r List.mem_cons_self
    let next := base+(r.length-3)
    have tailScope : ∀ q∈rs,∀ l∈q,l.1<next := by
      intro q qm l lm
      have h := scope q (List.mem_cons_of_mem _ qm) l lm
      unfold next
      omega
    constructor
    · rintro ⟨b,same,fit⟩
      have first := (row_at r b base hereWidth hereScope).mp ⟨b,fun _ _=>rfl,fit _ List.mem_cons_self⟩
      have tail := (ih next b tailWidth tailScope).mp
        ⟨b,fun _ _=>rfl,fun q qm=>fit q (List.mem_cons_of_mem _ qm)⟩
      intro q qm
      have that : Mixed b q := by
        rcases List.mem_cons.mp qm with rfl|qtail
        · exact first
        · exact tail q qtail
      exact (mixed_agree q b a (fun l lm=>same l.1 (scope q qm l lm))).mp that
    · intro all
      obtain ⟨b,same,fit⟩ := (row_at r a base hereWidth hereScope).mpr (all _ List.mem_cons_self)
      have tailMixed : ∀ q∈rs,Mixed b q := by
        intro q qm
        have h := all q (List.mem_cons_of_mem _ qm)
        exact (mixed_agree q b a (fun l lm=>same l.1 (scope q (List.mem_cons_of_mem _ qm) l lm))).mpr h
      obtain ⟨c,agree,tailFit⟩ := (ih next b tailWidth tailScope).mpr tailMixed
      refine ⟨c,fun x hx=>(agree x (by unfold next; omega)).trans (same x hx),?_⟩
      intro q qm
      rcases List.mem_cons.mp qm with rfl|rest
      · rw [Components.tally_agree c b (padded r base) (fun l lm=>agree l.1 (padded_scope r base hereScope l lm))]
        exact fit
      · exact tailFit q rest

theorem compile_count (rs : Balances) (base : Nat) : (compile base rs).length=rs.length := by
  induction rs generalizing base with
  | nil => rfl
  | cons r rs ih => simp [compile,ih]

def privateCount (rs : Balances) : Nat := (rs.map fun r=>r.length-3).sum
def literalMass (rs : Balances) : Nat := (rs.map List.length).sum

theorem private_count_bound (rs : Balances) : privateCount rs≤literalMass rs := by
  rw [privateCount,literalMass]
  apply List.sum_le_sum
  intro r _
  exact Nat.sub_le r.length 3

theorem compile_mass (rs : Balances) (base : Nat) :
    literalMass (compile base rs)=literalMass rs+privateCount rs := by
  induction rs generalizing base with
  | nil => rfl
  | cons r rs ih =>
    change (padded r base).length+literalMass (compile (base+(r.length-3)) rs)=
      r.length+literalMass rs+(r.length-3+privateCount rs)
    rw [ih]
    simp only [padded,List.length_append,helper_length]
    omega

theorem compile_scope (rs : Balances) (base : Nat) (scope : ∀ r∈rs,∀ l∈r,l.1<base)
    (q : Vertices) (qm : q∈compile base rs) (l : Vertex) (lm : l∈q) :
    l.1<base+privateCount rs := by
  induction rs generalizing base q with
  | nil => contradiction
  | cons r rs ih =>
    rw [compile] at qm
    rcases List.mem_cons.mp qm with rfl|tail
    · have h := padded_scope r base (scope r List.mem_cons_self) l lm
      simp only [privateCount,List.map_cons,List.sum_cons]
      omega
    · have h := ih (base+(r.length-3)) (fun r' rm l' lm'=>by
        have h := scope r' (List.mem_cons_of_mem _ rm) l' lm'
        omega) q tail lm
      simp only [privateCount,List.map_cons,List.sum_cons] at h ⊢
      omega

#print axioms row_at
#print axioms compile_exact
#print axioms compile_count
#print axioms private_count_bound
#print axioms compile_mass
#print axioms compile_scope

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.WidePortObstruction.Padding.Bank
