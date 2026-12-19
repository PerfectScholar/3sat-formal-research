import ResidualChainResourceTicketQuotientAutarkyNative

/-! A four-row parity block protects each of its names from two-name reciprocal erasure. -/
namespace CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.ParityGuards

open Cslib.Logic.PL

set_option maxHeartbeats 540000

def row (x y z : Nat) (a b c : Bool) : Clause Nat := [(x,a),(y,b),(z,c)]

def block (x y z : Nat) : CNF Nat :=
  [row x y z false false false,row x y z false true true,
    row x y z true false true,row x y z true true false]

def base (v : Nat) : Nat := 3*v

def guard (v : Nat) : CNF Nat := block (base v) (base v+1) (base v+2)

def guarded (cap : Nat) (f : CNF Nat) : CNF Nat :=
  f.relabel base ++ (f.distinctVars ++ List.range (cap+1)).flatMap guard

theorem block_eval (a : Nat → Bool) (x y z : Nat) :
    (block x y z).eval a = true ↔ a z = (a x != a y) := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [block,row,CNF.eval_cons,Clause.eval_cons,Literal.eval,hx,hy,hz]

private theorem row_exact {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (a b c : Bool) :
    (row x y z a b c).IsExactThreeDistinct :=
  Clause.isExactThreeDistinct_iff.mpr ⟨_,_,_,rfl,xy,xz,yz⟩

private theorem guard_exact (v : Nat) : (guard v).IsExactThreeDistinct := by
  intro r hr
  simp only [guard,block,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact row_exact (by omega) (by omega) (by omega) _ _ _

theorem guarded_exact {cap : Nat} {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    (guarded cap f).IsExactThreeDistinct := by
  intro r hr
  rcases List.mem_append.mp hr with source | padding
  · obtain ⟨r,original,rfl⟩ := List.mem_map.mp source
    obtain ⟨l,m,n,rfl,lm,ln,mn⟩ := Clause.isExactThreeDistinct_iff.mp (shape r original)
    apply Clause.isExactThreeDistinct_iff.mpr
    refine ⟨_,_,_,rfl,?_,?_,?_⟩ <;> dsimp [base] <;> omega
  · obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp padding
    exact guard_exact v _ inside

theorem guarded_sat (cap : Nat) (f : CNF Nat) : (guarded cap f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a,yes⟩
    rw [guarded,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel] at yes
    exact ⟨a ∘ base,yes.1⟩
  · rintro ⟨a,yes⟩
    let extend (v : Nat) := if v % 3 = 2 then false else a (v/3)
    have root (v : Nat) : extend (base v) = a v := by
      have div : base v / 3 = v := by unfold base; omega
      have mod : base v % 3 ≠ 2 := by unfold base; omega
      simp [extend,div,mod]
    have middle (v : Nat) : extend (base v+1) = a v := by
      have div : (base v+1)/3 = v := by unfold base; omega
      have mod : (base v+1)%3 ≠ 2 := by unfold base; omega
      simp [extend,div,mod]
    have last (v : Nat) : extend (base v+2) = false := by
      have mod : (base v+2)%3 = 2 := by unfold base; omega
      simp [extend,mod]
    have same : extend ∘ base = a := funext root
    refine ⟨extend,?_⟩
    rw [guarded,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,same]
    refine ⟨yes,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨v,_,inside⟩ := List.mem_flatMap.mp hr
    have ok := (block_eval extend (base v) (base v+1) (base v+2)).mpr
      (by rw [root,middle,last]; simp)
    exact (CNF.eval_eq_true_iff ..).mp ok r inside

theorem guard_subset {cap : Nat} {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars ++ List.range (cap+1)) :
    guard v ⊆ guarded cap f := fun _ hr => List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,hv,hr⟩)

private theorem literal_live {f : CNF Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ f) (hl : l ∈ r) :
    l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨r,hr,l.2,by simpa only [Prod.eta] using hl⟩

private theorem block_names {x y z : Nat} {r : Clause Nat} {l : Literal Nat} (hr : r ∈ block x y z) (hl : l ∈ r) :
    l.1 = x ∨ l.1 = y ∨ l.1 = z := by
  have names : r.map Prod.fst = [x,y,z] := by
    simp only [block,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl
  have used := List.mem_map_of_mem (f := Prod.fst) hl
  simpa [names] using used

theorem live_has_guard {cap : Nat} {f : CNF Nat} {n : Nat} (live : n ∈ (guarded cap f).vars) :
    ∃ v ∈ f.distinctVars ++ List.range (cap+1), n = base v ∨ n = base v+1 ∨ n = base v+2 := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp live
  rcases List.mem_append.mp hr with source | padding
  · obtain ⟨r,original,rfl⟩ := List.mem_map.mp source
    obtain ⟨l,inside,name⟩ := List.mem_map.mp hl
    exact ⟨l.1,List.mem_append_left _ (CNF.mem_distinctVars.mpr (literal_live original inside)),
      .inl (congrArg Prod.fst name).symm⟩
  · obtain ⟨v,hv,inside⟩ := List.mem_flatMap.mp padding
    exact ⟨v,hv,block_names inside hl⟩

theorem root_live {cap : Nat} {f : CNF Nat} {v : Nat} (hv : v ≤ cap) : base v ∈ (guarded cap f).vars := by
  have inside : v ∈ f.distinctVars ++ List.range (cap+1) := List.mem_append_right _ (List.mem_range.mpr (by omega))
  exact CNF.mem_vars.mpr ⟨row (base v) (base v+1) (base v+2) false false false,
    guard_subset inside (by simp [guard,block]),false,by simp [row]⟩

private theorem opposite_rows {x y z : Nat} (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (l : Literal Nat) (used : l.1 = x ∨ l.1 = y ∨ l.1 = z) :
    ∃ r ∈ block x y z, ∃ s ∈ block x y z,
      l.negate ∈ r ∧ l.negate ∈ s ∧ l ∉ r ∧ l ∉ s ∧ ∀ p ∈ r,p ∈ s → p.1 = l.1 := by
  rcases l with ⟨v,b⟩
  rcases used with same | same | same
  · change v = x at same
    subst v
    refine ⟨row x y z (!b) false (!b),?_,row x y z (!b) true b,?_,?_,?_,?_,?_,?_⟩
    all_goals cases b <;> simp [block,row,Std.Sat.Literal.negate,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  · change v = y at same
    subst v
    refine ⟨row x y z false (!b) (!b),?_,row x y z true (!b) b,?_,?_,?_,?_,?_,?_⟩
    all_goals cases b <;> simp [block,row,Std.Sat.Literal.negate,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]
  · change v = z at same
    subst v
    refine ⟨row x y z false (!b) (!b),?_,row x y z true b (!b),?_,?_,?_,?_,?_,?_⟩
    all_goals cases b <;> simp [block,row,Std.Sat.Literal.negate,xy,xz,yz,Ne.symm xy,Ne.symm xz,Ne.symm yz]

theorem guarded_opposite_rows {cap : Nat} {f : CNF Nat} (l : Literal Nat) (live : l.1 ∈ (guarded cap f).vars) :
    ∃ r ∈ guarded cap f, ∃ s ∈ guarded cap f,
      l.negate ∈ r ∧ l.negate ∈ s ∧ l ∉ r ∧ l ∉ s ∧ ∀ p ∈ r,p ∈ s → p.1 = l.1 := by
  obtain ⟨v,hv,used⟩ := live_has_guard live
  obtain ⟨r,hr,s,hs,details⟩ := opposite_rows (by omega) (by omega) (by omega) l used
  exact ⟨r,guard_subset hv hr,s,guard_subset hv hs,details⟩

end CanonicalResidual.ChainMatching.Resources.Lifting.TicketQuotient.ParityGuards
