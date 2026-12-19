import ResidualNAEQuadraticParityCoreSignedCliqueConstraint

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def opposite (l : Vertex) : Vertex := (l.1,!l.2)

def sign (a : Nat→Bool) (l : Vertex) : Int := if l.eval a then 1 else -1

theorem tally_cons (a : Nat→Bool) (l : Vertex) (ls : Vertices) :
    tally a (l::ls)=sign a l+tally a ls := by
  unfold tally sign
  simp only [List.countP_cons,List.length_cons]
  cases l.eval a <;> simp <;> omega

theorem tally_append (a : Nat→Bool) (ls rs : Vertices) : tally a (ls++rs)=tally a ls+tally a rs := by
  induction ls with
  | nil => simp [tally]
  | cons l ls ih =>
    rw [List.cons_append,tally_cons,tally_cons,ih]
    omega

theorem sign_opposite (a : Nat→Bool) (l : Vertex) : sign a (opposite l)= -sign a l := by
  rcases l with ⟨x,s⟩
  cases s <;> cases h : a x <;> simp [sign,opposite,Literal.eval,h]

theorem tally_permuted (a : Nat→Bool) {ls rs : Vertices} (p : ls.Perm rs) :
    tally a ls=tally a rs := by
  unfold tally
  rw [p.countP_eq,p.length_eq]

theorem erase_tally (a : Nat→Bool) {ls : Vertices} {l : Vertex} (h : l∈ls) :
    tally a ls=sign a l+tally a (ls.erase l) := by
  rw [tally_permuted a (List.perm_cons_erase h),tally_cons]

def push (ls : Vertices) (l : Vertex) : Vertices :=
  if ls.contains (opposite l) then ls.erase (opposite l) else l::ls

def cancel (ls : Vertices) : Vertices := ls.foldl push []

theorem push_tally (a : Nat→Bool) (ls : Vertices) (l : Vertex) :
    tally a (push ls l)=tally a ls+sign a l := by
  by_cases h : opposite l∈ls
  · have eq := erase_tally a h
    rw [sign_opposite] at eq
    simp only [push,List.contains_iff_mem.mpr h,ite_true]
    omega
  · simp [push,h,tally_cons]
    omega

theorem push_length (ls : Vertices) (l : Vertex) : (push ls l).length≤ls.length+1 := by
  unfold push
  split
  · exact List.erase_sublist.length_le.trans (Nat.le_succ _)
  · simp

theorem push_names (ls : Vertices) (l : Vertex) : (push ls l).map Prod.fst⊆l.1::ls.map Prod.fst := by
  unfold push
  split
  · intro x hx
    obtain ⟨q,qm,rfl⟩ := List.mem_map.mp hx
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.erase_subset qm))
  · exact List.Subset.refl _

theorem cancel_tally (a : Nat→Bool) (ls : Vertices) : tally a (cancel ls)=tally a ls := by
  have inv (rs acc : Vertices) : tally a (rs.foldl push acc)=tally a acc+tally a rs := by
    induction rs generalizing acc with
    | nil => simp [tally]
    | cons l rs ih =>
      rw [List.foldl_cons,ih,push_tally,tally_cons]
      omega
  simpa [cancel,tally] using inv ls []

theorem cancel_length (ls : Vertices) : (cancel ls).length≤ls.length := by
  have inv (rs acc : Vertices) : (rs.foldl push acc).length≤acc.length+rs.length := by
    induction rs generalizing acc with
    | nil => simp
    | cons l rs ih =>
      rw [List.foldl_cons]
      have len := push_length acc l
      have tail := ih (push acc l)
      simp only [List.length_cons]
      omega
  simpa [cancel] using inv ls []

theorem cancel_names (ls : Vertices) : (cancel ls).map Prod.fst⊆ls.map Prod.fst := by
  have inv (rs acc : Vertices) : (rs.foldl push acc).map Prod.fst⊆acc.map Prod.fst++rs.map Prod.fst := by
    induction rs generalizing acc with
    | nil => simp
    | cons l rs ih =>
      intro x hx
      rcases List.mem_append.mp (ih (push acc l) hx) with head | tail
      · rcases List.mem_cons.mp (push_names acc l head) with e | used
        · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl e))
        · exact List.mem_append_left _ used
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ tail)
  simpa [cancel] using inv ls []

def flip (ls : Vertices) : Vertices := ls.map opposite

theorem flip_tally (a : Nat→Bool) (ls : Vertices) : tally a (flip ls)= -tally a ls := by
  induction ls with
  | nil => simp [flip,tally]
  | cons l ls ih =>
    change tally a (opposite l::flip ls)= -tally a (l::ls)
    rw [tally_cons,tally_cons,sign_opposite,ih]
    omega

theorem flip_names (ls : Vertices) : (flip ls).map Prod.fst=ls.map Prod.fst := by
  simp [flip,List.map_map,Function.comp_def,opposite]

theorem even_zero (a : Nat→Bool) (ls : Vertices) (h : ls.length%2=0)
    (b : |tally a ls|≤1) : tally a ls=0 := by
  rw [abs_le] at b
  unfold tally at *
  omega

def minus (r s : Vertices) : Vertices := cancel (s++flip r)
def plus (r s : Vertices) : Vertices := cancel (s++r)

theorem minus_tally (a : Nat→Bool) (r s : Vertices) :
    tally a (minus r s)=tally a s-tally a r := by
  rw [minus,cancel_tally,tally_append,flip_tally]
  omega

theorem plus_tally (a : Nat→Bool) (r s : Vertices) :
    tally a (plus r s)=tally a s+tally a r := by
  rw [plus,cancel_tally,tally_append]

/-- Replace a second row by a shorter signed sum or difference only when the
    first row is even and therefore its balanced tally must be zero. -/
def exchange (r s : Vertices) : Vertices :=
  if r.length%2=0 then
    let left := minus r s
    let right := plus r s
    if left.length<s.length && left.length≤right.length then left
    else if right.length<s.length then right else s
  else s

theorem exchange_exact (a : Nat→Bool) (r s : Vertices) (fit : |tally a r|≤1) :
    |tally a (exchange r s)|≤1↔|tally a s|≤1 := by
  unfold exchange
  split
  · rename_i even
    have zero := even_zero a r even fit
    dsimp only
    split
    · rw [minus_tally,zero,sub_zero]
    · split
      · rw [plus_tally,zero,add_zero]
      · rfl
  · rfl

theorem exchange_length (r s : Vertices) : (exchange r s).length ≤ s.length := by
  unfold exchange
  split
  · dsimp only
    split
    · rename_i h
      have h' := (Bool.and_eq_true_iff.mp h).1
      exact (of_decide_eq_true h').le
    · split
      · omega
      · exact le_rfl
  · exact le_rfl

theorem exchange_names (r s : Vertices) :
    (exchange r s).map Prod.fst⊆s.map Prod.fst++r.map Prod.fst := by
  unfold exchange
  split
  · dsimp only
    split
    · intro x hx
      have present := cancel_names (s++flip r) hx
      simpa [List.map_append,flip_names] using present
    · split
      · intro x hx
        have present := cancel_names (s++r) hx
        simpa [List.map_append] using present
      · exact fun _ h=>List.mem_append_left _ h
  · exact fun _ h=>List.mem_append_left _ h

#print axioms cancel_tally
#print axioms cancel_length
#print axioms even_zero
#print axioms exchange_exact
#print axioms exchange_length
#print axioms exchange_names

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange


