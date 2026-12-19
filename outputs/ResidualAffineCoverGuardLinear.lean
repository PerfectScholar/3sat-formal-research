import ResidualAffineCoverGuard
import ResidualCoveredPivotLinear
import CslibFrontier.Logics.Propositional.CNF.Eval

/-! On linear ternary clauses, a pair envelope fixes only agreeing
shared literals in the coordinates relative to the common reference. -/
namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Linear

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open DistinctSupports (support support_mem)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (make relative make_exact)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

def pattern (c : Clause Nat) (v : Nat) : Bool :=
  !((c.find? (fun l => l.1 == v)).getD (v,false)).2

def Pins (s : Finset Nat) (bits a : Assignment) : Prop :=
  ∀ v ∈ s, relative a v = bits v

def patch (s : Finset Nat) (bits a : Assignment) : Assignment :=
  fun v => if v ∈ s then bits v + a 0 else a v

def shared (c d : Clause Nat) : Finset Nat :=
  (support c ∩ support d).filter fun v => pattern c v = pattern d v

theorem patch_reference {s : Finset Nat} (nz : 0 ∉ s) (bits a : Assignment) :
    patch s bits a 0 = a 0 := by simp [patch,nz]

theorem patch_relative {s : Finset Nat} (nz : 0 ∉ s) (bits a : Assignment) (v : Nat) :
    relative (patch s bits a) v = if v ∈ s then bits v else relative a v := by
  rw [relative,patch_reference nz]
  by_cases seen : v ∈ s
  · rw [ite_eq_left seen]
    simp only [patch,seen,ite_true,Bool.add_eq_xor]
    cases bits v <;> cases a 0 <;> rfl
  · simp [patch,seen,relative]

private theorem raw_of_relative {a b : Assignment} (root : a 0 = b 0) {v : Nat}
    (same : relative a v = relative b v) : a v = b v := by
  unfold relative at same
  rw [root] at same
  have cancel : ∀ x y g : Bool, (x ^^ g) = (y ^^ g) → x = y := by decide
  exact cancel _ _ _ same

private theorem literal_unique {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    {l m : Literal Nat} (hl : l ∈ c) (hm : m ∈ c) (same : l.1 = m.1) : l = m := by
  obtain ⟨x,y,z,rfl,xy,xz,yz⟩ := Clause.isExactThreeDistinct_iff.mp shape
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl hm
  rcases hl with rfl | rfl | rfl <;> rcases hm with rfl | rfl | rfl <;>
    first | rfl | contradiction | exact (xy same.symm).elim | exact (xz same.symm).elim | exact (yz same.symm).elim

private theorem pattern_exact {c : Clause Nat} (shape : c.IsExactThreeDistinct)
    {l : Literal Nat} (hl : l ∈ c) : pattern c l.1 = !l.2 := by
  let test := fun m : Literal Nat => m.1 == l.1
  cases found : c.find? test with
  | none =>
    have failed := List.find?_eq_none.mp found l hl
    simp [test] at failed
  | some m =>
    have good : test m = true := List.find?_some found
    have matchName : m.1 = l.1 := beq_iff_eq.mp good
    have eq := literal_unique shape (List.mem_of_find?_eq_some found) hl matchName
    subst m
    simp [pattern,← show test = (fun m : Literal Nat => m.1 == l.1) from rfl,found]

theorem make_pins {c : Clause Nat} (shape : c.IsExactThreeDistinct) (a : Assignment) :
    (make c).Holds a ↔ Pins (support c) (pattern c) a := by
  have eval : (make c).Holds a ↔ c.eval (relative a) = false := by
    rw [← Bool.not_eq_true,← make_exact shape a,not_not]
  rw [eval,Clause.eval_eq_false_iff]
  constructor
  · intro h v hv
    obtain ⟨l,used,rfl⟩ := support_mem.mp hv
    rw [pattern_exact shape used]
    exact h l used
  · intro h l used
    rw [← pattern_exact shape used]
    exact h _ (support_mem.mpr ⟨l,used,rfl⟩)

theorem pin_row (v : Nat) (b : Bool) (a : Assignment) :
    (⟨[0,v],b⟩ : Eqn).Holds a ↔ relative a v = b := by
  simp [AffineEquation.Holds,relative,Bool.add_eq_xor,Bool.zero_eq_false,Bool.xor_comm]

private theorem mix_right (s : Finset Nat) (bits a b : Assignment)
    (nz : 0 ∉ s) {f : Equations} (closed : ∀ p, Pins s bits p → f.Holds p)
    (on : f.Holds b) (root : b 0 = a 0)
    (same : ∀ v ∈ s,b v = a v) : f.Holds a := by
  let x := patch s bits a
  let y : Assignment := fun v => if v = 0 ∨ v ∈ s then x v else x v + a v + b v
  have xGood : Pins s bits x := fun v hv => by simp [x,patch_relative nz,hv]
  have yGood : Pins s bits y := by
    intro v hv
    have vr : y v = x v := ite_eq_left (Or.inr hv)
    have zr : y 0 = x 0 := ite_eq_left (Or.inl rfl)
    simpa only [relative,vr,zr] using (xGood v hv)
  have eq : (fun v => x v + y v + b v) = a := by
    funext v
    change x v + (if v = 0 ∨ v ∈ s then x v else x v + a v + b v) + b v = a v
    split
    · rename_i stays
      have equal : b v = a v := stays.elim (fun eq => eq.symm ▸ root) (same v)
      rw [equal]
      cases x v <;> cases a v <;> rfl
    · cases x v <;> cases a v <;> cases b v <;> rfl
  rw [← eq]
  exact AffineWidthTwo.mix3 (closed x xGood) (closed y yGood) on

theorem pair_into {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) (cnz : 0 ∉ support c) (dnz : 0 ∉ support d)
    (a : Assignment)
    (agrees : ∀ v ∈ support c ∩ support d, relative a v = pattern d v) :
    (guard [] (make c,make d)).Holds a := by
  let b := patch (support d) (pattern d) a
  have right : Pins (support d) (pattern d) b :=
    fun v hv => by simp [b,patch_relative dnz,hv]
  have sameRoot : b 0 = a 0 := patch_reference dnz _ _
  have same : ∀ v ∈ support c,b v = a v := by
    intro v hv
    refine raw_of_relative sameRoot ?_
    by_cases common : v ∈ support d
    · simpa [b,patch_relative dnz,common] using (agrees v (Finset.mem_inter.mpr ⟨hv,common⟩)).symm
    · simp [b,patch_relative dnz,common]
  have on : (guard [] (make c,make d)).Holds b :=
    guard_holds [] _ b (by simp [AffineSystem.Holds]) (Or.inr ((make_pins hd b).mpr right))
  exact mix_right (support c) (pattern c) a b cnz
    (fun p pins => guard_holds [] _ p (by simp [AffineSystem.Holds]) (Or.inl ((make_pins hc p).mpr pins)))
    on sameRoot same

theorem swapped_guard (base : Equations) (p : Pair) (a : Assignment) :
    (guard base (p.1,p.2)).Holds a ↔ (guard base (p.2,p.1)).Holds a :=
  ⟨guard_least base _ _ (fun b hb hp => guard_holds base _ b hb hp.symm) a,
    guard_least base _ _ (fun b hb hp => guard_holds base _ b hb hp.symm) a⟩

theorem pair_guard_exact {c d : Clause Nat} (hc : c.IsExactThreeDistinct)
    (hd : d.IsExactThreeDistinct) (cnz : 0 ∉ support c) (dnz : 0 ∉ support d)
    (small : (support c ∩ support d).card ≤ 1) (a : Assignment) :
    (guard [] (make c,make d)).Holds a ↔ Pins (shared c d) (pattern c) a := by
  constructor
  · intro on v hv
    obtain ⟨both,bit⟩ := Finset.mem_filter.mp hv
    obtain ⟨vc,vd⟩ := Finset.mem_inter.mp both
    let pin : Eqn := ⟨[0,v],pattern c v⟩
    have all := guard_least [] (make c,make d) [pin] (fun b _ hb => by
      intro e used
      obtain rfl : e = pin := List.mem_singleton.mp used
      apply (pin_row ..).mpr
      rcases hb with h | h
      · exact (make_pins hc b).mp h v vc
      · exact ((make_pins hd b).mp h v vd).trans bit.symm) a on
    exact (pin_row ..).mp (all pin (by simp))
  · intro pins
    by_cases right : ∀ v ∈ support c ∩ support d, relative a v = pattern d v
    · exact pair_into hc hd cnz dnz a right
    · classical
      obtain ⟨v,failed⟩ := not_forall.mp right
      obtain ⟨hv,miss⟩ := not_imp.mp failed
      have rightDiff : pattern c v ≠ pattern d v := fun same =>
        miss ((pins v (Finset.mem_filter.mpr ⟨hv,same⟩)).trans same)
      have left : relative a v = pattern c v := by
        have bit : ∀ a b c : Bool, a ≠ c → b ≠ c → a = b := by decide
        exact bit _ _ _ miss rightDiff
      apply (swapped_guard [] (make c,make d) a).mpr
      apply pair_into hd hc dnz cnz
      intro w hw
      have eq : w = v := by
        by_contra ne
        exact (Nat.not_lt_of_ge small) (Finset.one_lt_card.mpr ⟨w,by rwa [Finset.inter_comm],v,hv,ne⟩)
      simpa [eq] using left

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Linear
