import ResidualCommonNeighborCirculant
import ResidualCommonNeighborPresentation

namespace CanonicalResidual.SettledCutBarriers.CommonNeighbors

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxRecDepth 22500
set_option maxHeartbeats 14000000

theorem root_triple {n : Nat} {r : Clause Nat} (used : r ∈ circulant n) :
    ∃ i < n, ∃ b : Bool, r = [(i,b),((i+1)%n,b),((i+3)%n,b)] := by
  rcases cofactor_rows used with ⟨i,hi,rfl⟩ | ⟨i,hi,_,rfl⟩
  · exact ⟨i,hi,true,by simp [trim,signed,span,offsets,Nat.mod_eq_of_lt hi]⟩
  · exact ⟨i,hi,false,by simp [signed,span,offsets,Nat.mod_eq_of_lt hi]⟩

theorem triangle_candidates {f : Formula} {r : Clause Nat} {x y z : Literal Nat}
    (listed : ∀ l, l ∈ r ↔ l = x ∨ l = y ∨ l = z)
    (xy : score f x.1 y.1 = 4) (xz : score f x.1 z.1 = 2) (yz : score f y.1 z.1 = 3)
    {p : LiteralPair × Nat} (hr : r ∈ f) (inScores : p ∈ scorePairs (scores f) r) :
    ((p.1 = (x,y) ∨ p.1 = (y,x)) ∧ p.2 = 4) ∨ p.2 < 4 := by
  obtain ⟨⟨a,b⟩,count⟩ := p
  obtain ⟨possible,measured⟩ := scorePairs_iff.mp inScores
  obtain ⟨ha,hb,distinct⟩ := candidates_iff.mp possible
  have exactValue := (candidate_belongs hr possible).symm.trans measured
  have revXY : score f y.1 x.1 = 4 := (score_symmetric ..).trans xy
  have revXZ : score f z.1 x.1 = 2 := (score_symmetric ..).trans xz
  have revYZ : score f z.1 y.1 = 3 := (score_symmetric ..).trans yz
  rcases (listed a).mp ha with rfl | rfl | rfl <;> rcases (listed b).mp hb with rfl | rfl | rfl
  all_goals
    first
    | exact (distinct rfl).elim
    | simp only [xy,xz,yz,revXY,revXZ,revYZ] at exactValue
      first
      | exact .inl ⟨.inl rfl,exactValue.symm⟩
      | exact .inl ⟨.inr rfl,exactValue.symm⟩
      | exact .inr (by omega)

theorem has_maximal_pair {f : Formula} {r : Clause Nat} {p : LiteralPair} (hr : r ∈ f)
    (occur : p ∈ candidates r) (large : score f p.1.1 p.2.1 = 4)
    (bound : ∀ x ∈ scorePairs (scores f) r, x.2 ≤ 4) :
    (p,4) ∈ winners (scorePairs (scores f) r) := by
  have seen : (p,4) ∈ scorePairs (scores f) r :=
    scorePairs_iff.mpr ⟨occur,(candidate_belongs hr occur).trans large⟩
  exact winners_iff.mpr ⟨seen,bound⟩

theorem circulant_presentation_probe {n : Nat} (wide : 14 ≤ n) (even : n%2 = 0)
    {ren : Nat ↪ Nat} {f : Formula} (layout : Presentation ren (circulant n) f) : probe f = some true := by
  classical
  let a (u : Nat) := Function.invFun ren u % 2 == 0
  have readValue (v : Nat) : a (ren v) = (v%2 == 0) := by
    simp [a,Function.leftInverse_invFun ren.injective v]
  have shape (r : Clause Nat) (hr : r ∈ f) :
      ∃ i < n, ∃ b : Bool,
        ([(ren i,b),(ren ((i+1)%n),b),(ren ((i+3)%n),b)] : Clause Nat).Perm r := by
    obtain ⟨s,hs,order⟩ := layout.backward r hr
    obtain ⟨i,hi,b,rfl⟩ := root_triple hs
    exact ⟨i,hi,b,order⟩
  apply probe_of_model (a := a)
  · intro r hr small
    obtain ⟨i,hi,b,order⟩ := shape r hr
    have len : r.length = 3 := order.length_eq.symm
    omega
  · intro r hr _
    obtain ⟨i,hi,b,order⟩ := shape r hr
    let j := (i+1)%n
    let k := (i+3)%n
    let x : Literal Nat := (ren i,b)
    let y : Literal Nat := (ren j,b)
    let z : Literal Nat := (ren k,b)
    have listed (l : Literal Nat) : l ∈ r ↔ l=x ∨ l=y ∨ l=z := by
      rw [← order.mem_iff]
      simp [x,y,z,j,k]
    have four : score f x.1 y.1 = 4 :=
      (layout.score_eq i j).trans (circular_forward_score wide hi (by decide) (by decide))
    have two : score f x.1 z.1 = 2 :=
      (layout.score_eq i k).trans (circular_forward_score wide hi (by decide) (by decide))
    have three : score f y.1 z.1 = 3 := by
      have wrap : (j+2)%n = k := by simp [j,k,Nat.mod_add_mod,Nat.add_assoc]
      have orig : score (circulant n) j ((j+2)%n) = 3 :=
        circular_forward_score wide (Nat.mod_lt _ (by omega)) (by decide) (by decide)
      exact (layout.score_eq j k).trans (wrap ▸ orig)
    have splitParity : i%2 ≠ j%2 := by
      dsimp [j]
      rw [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero even)]
      omega
    have different : x.1 ≠ y.1 := by
      intro eq
      exact splitParity (congrArg (·%2) (ren.injective eq))
    have candidate : (x,y) ∈ candidates r :=
      candidates_iff.mpr ⟨(listed x).mpr (.inl rfl),(listed y).mpr (.inr (.inl rfl)),different⟩
    have maxBound (p : LiteralPair × Nat) (inScores : p ∈ scorePairs (scores f) r) : p.2 ≤ 4 := by
      rcases triangle_candidates listed four two three hr inScores with ⟨_,eq⟩ | small <;> omega
    have maximum := has_maximal_pair hr candidate four maxBound
    have nonempty : (winners (scorePairs (scores f) r)).isEmpty = false := by
      apply Bool.eq_false_iff.mpr
      intro empty
      rw [List.isEmpty_iff.mp empty] at maximum
      exact List.not_mem_nil maximum
    refine ⟨nonempty,?_⟩
    have useful : (pairClause (x,y)).eval a = true := by
      have enough : a x.1 = b ∨ a y.1 = b := by
        change a (ren i) = b ∨ a (ren j) = b
        rw [readValue,readValue]
        cases b <;> simp <;> omega
      exact (Clause.eval_eq_true_iff ..).mpr (enough.elim
        (fun yes => ⟨x,List.mem_cons_self,yes⟩)
        (fun yes => ⟨y,List.mem_cons_of_mem _ List.mem_cons_self,yes⟩))
    intro p recomputed
    have hm := winners_iff.mp recomputed
    have lower : 4 ≤ p.2 := hm.2 _ (winners_iff.mp maximum).1
    rcases triangle_candidates listed four two three hr hm.1 with ⟨orient,_⟩ | small
    · rcases orient with h | h
      · simpa only [h] using useful
      · rw [h]
        obtain ⟨l,present,satisfied⟩ := (Clause.eval_eq_true_iff ..).mp useful
        refine (Clause.eval_eq_true_iff ..).mpr ⟨l,?_,satisfied⟩
        simpa [pairClause,or_comm] using present
    · omega

#print axioms circulant_presentation_probe

end CanonicalResidual.SettledCutBarriers.CommonNeighbors
