import ResidualAffineCoverGuardTrailBound

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Path

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Eqn Equations)
open AffineCoverLeaf (Query)
open AffineRelativeBasis (holds_append select_minimal)
open Linear (query Nonzero Pins pin_row)
open DistinctSupports (support support_mem support_triple)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (relative make make_exact)

set_option maxRecDepth 12100
set_option maxHeartbeats 2550000

def pad (i : Nat) : Nat := 2*i+1

def link (i : Nat) : Nat := 2*i+2

def rowAt (t i : Nat) : Clause Nat :=
  if i = 0 then [(pad 0,true),(pad (t+2),true),(link 0,true)]
  else if i ≤ t then [(link (i-1),false),(pad i,true),(link i,true)]
  else [(pad (t+1),true),(pad (t+3),true),(link t,false)]

def chain (t : Nat) : CNF Nat := (List.range (t+2)).map (rowAt t)

def seed (t : Nat) : Equations := pinList ((List.range (t+4)).map pad) (fun _ => false)

private theorem row_shape (t i : Nat) : (rowAt t i).IsExactThreeDistinct := by
  by_cases first : i = 0
  · rw [rowAt,ite_eq_left first]
    exact Clause.isExactThreeDistinct_iff.mpr
      ⟨_,_,_,rfl,by simp [pad],by simp [pad,link],by simp [pad,link]⟩
  · by_cases middle : i ≤ t
    · rw [rowAt,ite_eq_right first,ite_eq_left middle]
      exact Clause.isExactThreeDistinct_iff.mpr
        ⟨_,_,_,rfl,by dsimp [pad,link]; omega,by dsimp [link]; omega,by dsimp [pad,link]; omega⟩
    · rw [rowAt,ite_eq_right first,ite_eq_right middle]
      exact Clause.isExactThreeDistinct_iff.mpr
        ⟨_,_,_,rfl,by dsimp [pad]; omega,by dsimp [pad,link]; omega,by dsimp [pad,link]; omega⟩

theorem chain_shape (t : Nat) : (chain t).IsExactThreeDistinct := by
  intro c used
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  exact row_shape t i

theorem chain_nonzero (t : Nat) : Nonzero (chain t) := by
  intro c used zero
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
  by_cases first : i = 0 <;> by_cases middle : i ≤ t <;>
    simp only [rowAt,first,middle,ite_true,ite_false,support_triple,Finset.mem_insert,
      Finset.mem_singleton] at zero <;>
    rcases zero with a | b | c <;> simp [pad,link] at *

theorem seed_rank (t : Nat) : rank [] (seed t) = t+4 := by
  have inj : Function.Injective pad := by intro x y same; dsimp [pad] at same; omega
  have nd := (List.nodup_range (n := t+4)).map inj
  have nz : 0 ∉ (List.range (t+4)).map pad := by
    intro hit
    obtain ⟨i,hi,same⟩ := List.mem_map.mp hit
    simp [pad] at same
  unfold seed
  rw [pinList_rank _ _ nd nz,List.length_map,List.length_range]

theorem seed_live (t : Nat) : XORSAT.Satisfiable (seed t) :=
  ⟨fun _ => false,(pinList_exact ..).mpr (fun _ _ => rfl)⟩

private theorem seed_pins {t i : Nat} (hi : i < t+4) {a : Assignment} (on : (seed t).Holds a) :
    relative a (pad i) = false := by
  have used : pad i ∈ ((List.range (t+4)).map pad).toFinset :=
    List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_range.mpr hi))
  exact (pinList_exact ..).mp on _ used

theorem make_false_iff {r : Clause Nat} (well : r.IsExactThreeDistinct) (a : Assignment) :
    (make r).Holds a ↔ r.eval (relative a) = false := by
  rw [← Bool.not_eq_true,← make_exact well a,not_not]

private theorem stable_forces_last {f : CNF Nat} {b : Equations} {l r s : Literal Nat}
    (stable : AffineCoverClosure.Stable (query f).2 b)
    (used : [l,r,s] ∈ f) (well : Clause.IsExactThreeDistinct [l,r,s])
    (first : ∀ a : Assignment,b.Holds a → relative a l.1 = !l.2)
    (second : ∀ a : Assignment,b.Holds a → relative a r.1 = !r.2)
    {a : Assignment} (on : b.Holds a) : relative a s.1 = s.2 := by
  let pin : Eqn := ⟨[0,s.1],!s.2⟩
  have pres : AffineRelativeBasis.Presents b (make [l,r,s]) [pin] := by
    intro v base
    rw [make_false_iff well,Clause.eval_eq_false_iff]
    simp [AffineSystem.Holds,pin,pin_row,first v base,second v base]
  by_contra bad
  have other : relative a s.1 = !s.2 := by
    have flip : ∀ x y : Bool,x ≠ y → x = !y := by decide
    exact flip _ _ bad
  have pinned : AffineSystem.Holds [pin] a := by simp [AffineSystem.Holds,pin,pin_row,other]
  have compatible : XORSAT.Satisfiable (make [l,r,s] ++ b) :=
    ⟨a,(holds_append ..).mpr ⟨(pres a on).mp pinned,on⟩⟩
  have upper := select_minimal b (make [l,r,s]) [pin] compatible pres
  have lower := stable _ (List.mem_map_of_mem used) compatible
  simp only [List.length_singleton] at upper
  omega

private theorem row_used {t i : Nat} (hi : i < t+2) : rowAt t i ∈ chain t :=
  List.mem_map_of_mem (List.mem_range.mpr hi)

theorem chain_refuted (t : Nat) : impossible (query (chain t)) (seed t) = true := by
  let q : Query := (seed t,(query (chain t)).2)
  let b := (AffineCoverClosure.close q).1
  have stable : AffineCoverClosure.Stable (query (chain t)).2 b := AffineCoverClosure.close_stable q
  have pads (j : Nat) (small : j < t+4) (a : Assignment) (on : b.Holds a) :
      relative a (pad j) = false :=
    seed_pins small ((AffineCoverClosure.round_invariants q q.2.length).1 a on)
  have forward (i : Nat) (inside : i ≤ t) (a : Assignment) (on : b.Holds a) :
      relative a (link i) = true := by
    induction i generalizing a with
    | zero =>
      have start := row_used (t := t) (i := 0) (by omega)
      rw [rowAt,ite_eq_left rfl] at start
      exact stable_forces_last stable start (chain_shape t _ start)
        (pads 0 (by omega)) (pads (t+2) (by omega)) on
    | succ i ih =>
      have step := row_used (t := t) (i := i+1) (by omega)
      rw [rowAt,ite_eq_right (by omega),ite_eq_left inside,Nat.add_sub_cancel] at step
      exact stable_forces_last stable step (chain_shape t _ step)
        (fun b on => ih (by omega) b on) (pads (i+1) (by omega)) on
  have dead : ¬ XORSAT.Satisfiable b := by
    rintro ⟨a,on⟩
    have last := row_used (t := t) (i := t+1) (by omega)
    rw [rowAt,ite_eq_right (by omega),ite_eq_right (by omega)] at last
    have off := stable_forces_last stable last (chain_shape t _ last)
      (pads (t+1) (by omega)) (pads (t+3) (by omega)) on
    exact Bool.false_ne_true (off.symm.trans (forward t le_rfl a on))
  have no : XORSAT.solve b = false := Bool.eq_false_of_not_eq_true
    (fun yes => dead ((XORSAT.solve_eq_true_iff _).mp yes))
  unfold impossible
  change (!XORSAT.solve (AffineCoverClosure.close (seed t ++ [],q.2)).1) = true
  rw [List.append_nil]
  change (!XORSAT.solve b) = true
  simp [no]

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Path
