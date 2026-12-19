import ResidualNAEQuadraticSignedBalanceArticulationResources

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation.Closure

open Cslib.Logic.PL Cslib.Complexity
open Constraint (Balances HoldsBalances)
open Articulation (splitAt split_exact split_mass split_nonempty split_sublist mass)
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

abbrev Banks := List Balances

def useful (rs : Balances) (v : Nat) : Bool := decide (1<(splitAt v rs).length)

def findCut (rs : Balances) : Option Nat :=
  (CNF.distinctVars rs).find? (useful rs)

def refineBank (rs : Balances) : Banks :=
  match findCut rs with
  | none => [rs]
  | some v => splitAt v rs

def advance (ps : Banks) : Banks := ps.flatMap refineBank

def bankSat (ps : Banks) : Prop := ∀ p∈ps,∃ a : Nat→Bool,HoldsBalances a p

theorem refine_exact (rs : Balances) : bankSat (refineBank rs)↔∃ a : Nat→Bool,HoldsBalances a rs := by
  cases h : findCut rs with
  | none => simp [refineBank,h,bankSat]
  | some v => simpa [refineBank,h,bankSat] using (split_exact v rs).symm

theorem advance_exact (ps : Banks) : bankSat (advance ps)↔bankSat ps := by
  constructor
  · intro all p pm
    apply (refine_exact p).mp
    intro q qm
    exact all q (List.mem_flatMap.mpr ⟨p,pm,qm⟩)
  · intro all p pm
    obtain ⟨q,qm,h⟩ := List.mem_flatMap.mp pm
    exact (refine_exact q).mpr (all q qm) p h

theorem refine_mass (rs : Balances) : mass (refineBank rs)≤rs.length := by
  cases h : findCut rs with
  | none => simp [refineBank,h,mass]
  | some v => simpa [refineBank,h] using split_mass v rs

theorem advance_mass (ps : Banks) : mass (advance ps)≤mass ps := by
  induction ps with
  | nil => simp [advance,mass]
  | cons p ps ih =>
    have head := refine_mass p
    simp only [advance,List.flatMap_cons,mass,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at ih ⊢
    unfold mass at head
    omega

theorem refine_sublist (rs : Balances) {p : Balances} (pm : p∈refineBank rs) : p.Sublist rs := by
  cases h : findCut rs with
  | none =>
    have eq : p=rs := by simpa [refineBank,h] using pm
    subst p
    exact List.Sublist.refl _
  | some v => exact split_sublist v rs (by simpa [refineBank,h] using pm)

theorem refine_nonempty (rs : Balances) (nonempty : rs≠[]) {p : Balances} (pm : p∈refineBank rs) :
    p≠[] := by
  cases h : findCut rs with
  | none =>
    have eq : p=rs := by simpa [refineBank,h] using pm
    simpa [eq] using nonempty
  | some v => exact split_nonempty v rs (by simpa [refineBank,h] using pm)

theorem advance_membership (ps : Banks) {p : Balances} (pm : p∈advance ps) :
    ∃ q∈ps,p∈refineBank q := List.mem_flatMap.mp pm

theorem advance_nonempty (ps : Banks) (ne : ∀ p∈ps,p≠[]) :
    ∀ p∈advance ps,p≠[] := by
  intro p pm
  obtain ⟨q,qm,h⟩ := advance_membership ps pm
  exact refine_nonempty q (ne q qm) h

theorem count_le_mass (ps : Banks) (ne : ∀ p∈ps,p≠[]) : ps.length≤mass ps := by
  induction ps with
  | nil => simp [mass]
  | cons p ps ih =>
    have head : 1≤p.length := by
      have h := List.length_pos_iff.mpr (ne p List.mem_cons_self)
      omega
    have tail := ih (fun q qm=>ne q (List.mem_cons_of_mem _ qm))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons] at tail ⊢
    omega

theorem refine_count (rs : Balances) : 1≤(refineBank rs).length := by
  cases h : findCut rs with
  | none => simp [refineBank,h]
  | some v =>
    have hv : 1<(splitAt v rs).length := of_decide_eq_true (List.find?_some (p:=useful rs) h)
    simp only [refineBank,h]
    omega

theorem advance_count (ps : Banks) : ps.length≤(advance ps).length := by
  induction ps with
  | nil => simp [advance]
  | cons p ps ih =>
    have head := refine_count p
    simp only [advance,List.flatMap_cons,List.length_append,List.length_cons] at ih ⊢
    omega

theorem advance_strict (ps : Banks) (changed : advance ps≠ps) : ps.length<(advance ps).length := by
  induction ps with
  | nil => exact (changed rfl).elim
  | cons p ps ih =>
    cases h : findCut p with
    | none =>
      have tail : advance ps≠ps := by
        intro eq
        apply changed
        simp [advance,refineBank,h,show ps.flatMap refineBank=ps from eq]
      have progress := ih tail
      simp only [advance,List.flatMap_cons,refineBank,h,List.singleton_append,List.length_cons] at progress ⊢
      omega
    | some v =>
      have head : 1<(splitAt v p).length := of_decide_eq_true (List.find?_some (p:=useful p) h)
      have tail := advance_count ps
      simp only [advance,List.flatMap_cons,refineBank,h,List.length_append,List.length_cons] at tail ⊢
      omega

def start (rs : Balances) : Banks := if rs.isEmpty then [] else [rs]

theorem start_exact (rs : Balances) : bankSat (start rs)↔∃ a : Nat→Bool,HoldsBalances a rs := by
  cases rs <;> simp [start,bankSat,HoldsBalances]

theorem start_invariant (rs : Balances) :
    mass (start rs)≤rs.length ∧ ∀ p∈start rs,p≠[] ∧ p.Sublist rs := by
  cases rs with
  | nil => simp [start,mass]
  | cons r rs => simp [start,mass,List.Sublist.refl]

theorem reachable (rs : Balances) (n : Nat) :
    mass (advance^[n] (start rs))≤rs.length ∧
      ∀ p∈advance^[n] (start rs),p≠[] ∧ p.Sublist rs := by
  induction n with
  | zero => exact start_invariant rs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(advance_mass _).trans ih.1,?_⟩
    intro p pm
    obtain ⟨q,qm,h⟩ := advance_membership _ pm
    exact ⟨refine_nonempty q (ih.2 q qm).1 h,(refine_sublist q h).trans (ih.2 q qm).2⟩

theorem settle (ps : Banks) (m n : Nat) (size : mass ps≤m)
    (ne : ∀ p∈ps,p≠[]) (remaining : m-ps.length≤n) :
    advance (advance^[n] ps)=advance^[n] ps := by
  induction n generalizing ps with
  | zero =>
    change advance ps=ps
    by_contra changed
    have progress := advance_strict ps changed
    have upper := (count_le_mass _ (advance_nonempty ps ne)).trans ((advance_mass ps).trans size)
    omega
  | succ n ih =>
    by_cases stable : advance ps=ps
    · rw [Function.iterate_fixed stable _]
      exact stable
    · rw [Function.iterate_succ_apply]
      apply ih (advance ps) ((advance_mass ps).trans size) (advance_nonempty ps ne)
      have growth := advance_strict ps stable
      omega

theorem closure_fixed (rs : Balances) :
    advance (advance^[rs.length] (start rs))=advance^[rs.length] (start rs) := by
  apply settle (start rs) rs.length rs.length (start_invariant rs).1
    (fun p pm=>(start_invariant rs).2 p pm |>.1)
  omega

theorem advance_iterate_exact (ps : Banks) (n : Nat) :
    bankSat (advance^[n] ps)↔bankSat ps := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (advance_exact _).trans ih

abbrev Marked := Bool×Banks

def fastTick (p : Marked) : Marked :=
  if p.1 then p else let next:=advance p.2; (next==p.2,next)

theorem fast_step (p : Marked) (stable : p.1=true→advance p.2=p.2) :
    (fastTick p).2=advance p.2 ∧ ((fastTick p).1=true→advance (fastTick p).2=(fastTick p).2) := by
  rcases p with ⟨b,ps⟩
  cases b with
  | false =>
    simp only [fastTick,Bool.false_eq_true,ite_false]
    refine ⟨trivial,?_⟩
    intro eq
    have same := beq_iff_eq.mp eq
    rw [same]
    exact same
  | true => have h := stable rfl; simp [fastTick,h]

def close (rs : Balances) : Banks := ((fastTick^[rs.length] (false,start rs))).2

theorem fast_iterate (rs : Balances) (n : Nat) :
    ((fastTick^[n] (false,start rs))).2=advance^[n] (start rs) ∧
      (((fastTick^[n] (false,start rs))).1=true→
        advance ((fastTick^[n] (false,start rs))).2=((fastTick^[n] (false,start rs))).2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    have step := fast_step _ ih.2
    exact ⟨step.1.trans (congrArg advance ih.1),step.2⟩

theorem close_eq (rs : Balances) : close rs=advance^[rs.length] (start rs) := (fast_iterate rs rs.length).1

theorem close_fixed (rs : Balances) : advance (close rs)=close rs := by rw [close_eq]; exact closure_fixed rs

theorem close_exact (rs : Balances) : bankSat (close rs)↔∃ a : Nat→Bool,HoldsBalances a rs := by
  rw [close_eq]
  exact (advance_iterate_exact _ _).trans (start_exact rs)

#print axioms advance_exact
#print axioms reachable
#print axioms close_fixed
#print axioms close_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.Articulation.Closure
