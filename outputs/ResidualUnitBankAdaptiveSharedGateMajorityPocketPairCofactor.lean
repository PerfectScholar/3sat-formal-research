import ResidualUnitBankAdaptiveSharedGateMajorityPocketTernaryShorteningNative

/-! Refute a signed pair in the shortened cofactor of the whole formula.
Equal pair tests from different ternary rows share a single cofactor query. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor

open Cslib.Logic.PL Cslib.Complexity
open Shortening (Lit Binary)

set_option maxHeartbeats 620000

abbrev Pair := Lit × Lit

def key (a b : Lit) : Pair :=
  if decide (a.1 < b.1) || (a.1 == b.1 && (!a.2 || b.2)) then (a,b) else (b,a)

theorem key_comm (a b : Lit) : key a b = key b a := by
  obtain ⟨v,p⟩ := a
  obtain ⟨w,q⟩ := b
  rcases lt_trichotomy v w with lt | same | gt
  · simp [key,lt,show ¬ w < v from Nat.not_lt_of_ge lt.le,
      show w ≠ v from (Nat.ne_of_lt lt).symm]
  · subst w
    cases p <;> cases q <;> simp [key]
  · simp [key,gt,show ¬ v < w from Nat.not_lt_of_ge gt.le,
      show v ≠ w from (Nat.ne_of_lt gt).symm]

def pins (q : Pair) : Clause Nat := [q.1.negate,q.2.negate]

def cofactor (f : CNF Nat) (q : Pair) : CNF Nat := f.restrictList (pins q)

def core (f : CNF Nat) (q : Pair) : CNF Nat := CrossDenials.smallRows (Shortening.close (cofactor f q))

def rejects (f : CNF Nat) (q : Pair) : Bool := !TwoSAT.solve (core f q)

theorem rejects_iff_core (f : CNF Nat) (q : Pair) : rejects f q = true ↔ ¬ (core f q).Satisfiable := by
  have short : Binary (core f q) := fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  rw [← ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right short)),rejects]
  cases TwoSAT.solve (core f q) <;> decide

private theorem apply_same {ps : Clause Nat} {a : Nat → Bool} (agrees : ∀ l ∈ ps, a l.1 = l.2) :
    CNF.applyAssignList ps a = a := by
  induction ps with
  | nil => rfl
  | cons l rest ih =>
    rw [CNF.applyAssignList_cons,ih (fun v hv => agrees v (List.mem_cons_of_mem _ hv)),
      ← agrees l List.mem_cons_self,Function.update_eq_self]

theorem rejects_sound {f : CNF Nat} {q : Pair} (yes : rejects f q = true) {a : Nat → Bool}
    (model : f.eval a = true) : Clause.eval a [q.1,q.2] = true := by
  by_contra denied
  have both : q.1.eval a = false ∧ q.2.eval a = false := by
    have bad := Bool.eq_false_iff.mpr denied
    simpa only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_false_iff] using bad
  have flip (l : Lit) (off : l.eval a = false) : a l.negate.1 = l.negate.2 := by
    obtain ⟨v,b⟩ := l
    cases b <;> cases hv : a v <;> simp [Literal.eval,Std.Sat.Literal.negate,hv] at off ⊢
  have same : CNF.applyAssignList (pins q) a = a := apply_same (by
    intro l used
    simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · exact flip _ both.1
    · exact flip _ both.2)
  have reduced : (cofactor f q).eval a = true := by rw [cofactor,CNF.eval_restrictList,same,model]
  have shrunk : (Shortening.close (cofactor f q)).eval a = true := (Shortening.close_exact ..).trans reduced
  exact (rejects_iff_core f q).mp yes ⟨a,(CNF.eval_eq_true_iff ..).mpr
    fun r hr => (CNF.eval_eq_true_iff ..).mp shrunk r (List.mem_filter.mp hr).1⟩

theorem rejects_exact_of_binary {f : CNF Nat} {q : Pair}
    (short : Binary (Shortening.close (cofactor f q))) :
    rejects f q = true ↔ ¬ (cofactor f q).Satisfiable := by
  have all : core f q = Shortening.close (cofactor f q) :=
    List.filter_eq_self.mpr (fun r hr => decide_eq_true (short r hr))
  rw [rejects_iff_core,all,Shortening.close_sat]

def pairs : Clause Nat → List Pair
  | [a,b,c] => [key a b,key a c,key b c]
  | _ => []

def candidates (f : CNF Nat) : List Pair := (f.flatMap pairs).dedup

def learned (f : CNF Nat) : List Pair := (candidates f).filter (rejects f)

theorem learned_exact (f : CNF Nat) (q : Pair) :
    q ∈ learned f ↔ (∃ r ∈ f,q ∈ pairs r) ∧ rejects f q = true := by
  simp [learned,candidates,List.mem_flatMap]

theorem candidate_count (f : CNF Nat) : (candidates f).length ≤ 3 * f.length := by
  apply (List.dedup_sublist _).length_le.trans
  induction f with
  | nil => simp
  | cons r rs ih =>
    have each : (pairs r).length ≤ 3 := by
      rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,rest⟩⟩⟩⟩ <;> simp [pairs]
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

theorem candidates_nodup (f : CNF Nat) : (candidates f).Nodup :=
  List.nodup_dedup _

def cut (pool : List Pair) : Clause Nat → Clause Nat
  | [a,b,c] =>
    if pool.contains (key a b) then [a,b]
    else if pool.contains (key a c) then [a,c]
    else if pool.contains (key b c) then [b,c]
    else [a,b,c]
  | r => r

theorem cut_sublist (pool : List Pair) (r : Clause Nat) : (cut pool r).Sublist r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> try exact List.Sublist.refl _
  by_cases ab : key a b ∈ pool
  · simp [cut,ab]
  · by_cases ac : key a c ∈ pool
    · simp [cut,ab,ac]
    · by_cases bc : key b c ∈ pool <;> simp [cut,ab,ac,bc]

theorem cut_change_width (pool : List Pair) {r : Clause Nat} (changeRow : cut pool r ≠ r) :
    r.length = 3 ∧ (cut pool r).length = 2 := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,tail⟩⟩⟩⟩ <;> try exact (changeRow rfl).elim
  by_cases ab : key a b ∈ pool
  · simp [cut,ab]
  · by_cases ac : key a c ∈ pool
    · simp [cut,ab,ac]
    · by_cases bc : key b c ∈ pool
      · simp [cut,ab,ac,bc]
      · exact (changeRow (by simp [cut,ab,ac,bc])).elim

theorem cut_sound (f : CNF Nat) {r : Clause Nat} (used : r ∈ f) {a : Nat → Bool}
    (model : f.eval a = true) : (cut (learned f) r).eval a = true := by
  have original := (CNF.eval_eq_true_iff ..).mp model r used
  have selected (l r : Lit) (h : key l r ∈ learned f) : Clause.eval a [l,r] = true := by
    have hit := rejects_sound ((learned_exact f _).mp h).2 model
    unfold key at hit
    split at hit
    · exact hit
    · simpa [Clause.eval_cons,Literal.eval,or_comm] using hit
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,rest⟩⟩⟩⟩ <;> try exact original
  by_cases xy : key x y ∈ learned f
  · simpa [cut,xy] using selected x y xy
  · by_cases xz : key x z ∈ learned f
    · simpa [cut,xy,xz] using selected x z xz
    · by_cases yz : key y z ∈ learned f
      · simpa [cut,xy,xz,yz] using selected y z yz
      · simpa [cut,xy,xz,yz] using original

def step (f : CNF Nat) : CNF Nat :=
  let pool := learned f
  f.map (cut pool)

theorem step_exact (f : CNF Nat) (a : Nat → Bool) : (step f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro yes r used
    obtain ⟨l,hl,on⟩ := (Clause.eval_eq_true_iff ..).mp (yes _ (List.mem_map_of_mem used))
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,(cut_sublist _ r).subset hl,on⟩
  · intro yes r used
    obtain ⟨old,previous,rfl⟩ := List.mem_map.mp used
    exact cut_sound f previous ((CNF.eval_eq_true_iff ..).mpr yes)

def close (f : CNF Nat) : CNF Nat := step^[f.length] f

theorem close_exact (f : CNF Nat) (a : Nat → Bool) : (close f).eval a = f.eval a := by
  have go (n : Nat) : (step^[n] f).eval a = f.eval a := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',step_exact,ih]
  exact go f.length

theorem close_sat (f : CNF Nat) : (close f).Satisfiable ↔ f.Satisfiable := by
  simp only [CNF.Satisfiable,close_exact]

private def wideCount (f : CNF Nat) : Nat := (f.filter fun r => decide (2 < r.length)).length

private theorem wide_map (pool : List Pair) (f : CNF Nat) :
    wideCount (f.map (cut pool)) ≤ wideCount f ∧
      (f.map (cut pool) ≠ f → wideCount (f.map (cut pool)) < wideCount f) := by
  induction f with
  | nil => exact ⟨le_rfl,fun h => (h rfl).elim⟩
  | cons r rs ih =>
    by_cases same : cut pool r = r
    · by_cases long : 2 < r.length
      · simpa [wideCount,List.map_cons,same,long] using ih
      · simpa [wideCount,List.map_cons,same,long] using ih
    · obtain ⟨old,new⟩ := cut_change_width pool same
      have le := ih.1
      have drop : wideCount (List.map (cut pool) (r::rs)) < wideCount (r::rs) := by
        simp only [wideCount,List.map_cons,List.filter_cons,old,new] at le ⊢
        simp only [Nat.lt_irrefl,decide_false,Bool.false_eq_true,ite_false,
          show 2 < 3 by decide,decide_true,ite_true,List.length_cons]
        omega
      exact ⟨drop.le,fun _ => drop⟩

theorem close_fixed (f : CNF Nat) : step (close f) = close f := by
  have stop (n : Nat) (g : CNF Nat) (budget : wideCount g ≤ n) : step (step^[n] g) = step^[n] g := by
    induction n generalizing g with
    | zero =>
      change step g = g
      by_contra moved
      have drop := (wide_map _ g).2 moved
      omega
    | succ n ih =>
      by_cases stable : step g = g
      · simp only [Function.iterate_fixed stable,stable]
      · rw [Function.iterate_succ_apply]
        have drop : wideCount (step g) < wideCount g := (wide_map _ g).2 stable
        exact ih (step g) (by omega)
  exact stop f.length f (List.length_filter_le ..)

def run (f : CNF Nat) : Option Bool := (Shortening.run (close f)).orElse (fun _ => Shortening.run f)

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ h => (Shortening.run_exact h).trans (close_sat f))
    (fun _ h => Shortening.run_exact h) hit

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SharedGate.RelaxationClosure.MajorityPocket.Repair.Conflict.WidthGuard.PairCofactor
