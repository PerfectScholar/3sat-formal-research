import ResidualGuardedParityDelayedSyndromeReduced

/-! Size accounting for the original and projected bodies retained by strict descent. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

open AffineRows (Equations Eqn)
open Cslib.Logic.PL Cslib.Complexity

def choiceCount (fs : Body) : Nat := (fs.map (fun f => f.2.length)).sum

def localRowCount (fs : Body) : Nat := (fs.map (fun f => (f.2.map List.length).sum)).sum

def scopeCount (fs : Body) : Nat := (fs.map (fun f => f.1.length)).sum

namespace SignatureImage

private theorem optionRows (G : Equations) (i : Nat) (f : Factor) (os : List Equations) :
    ((os.map (image G i f)).map List.length).sum ≤ (os.map List.length).sum + os.length*G.length := by
  induction os with
  | nil => simp
  | cons F os ih =>
    have head := image_length G i f F
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem product_counts (G : Equations) (fs : Body) (base : Nat) :
    (product G fs base).length = fs.length ∧
    choiceCount (product G fs base) = choiceCount fs ∧
    localRowCount (product G fs base) ≤ localRowCount fs + choiceCount fs * G.length ∧
    scopeCount (product G fs base) = fs.length * G.length := by
  induction fs generalizing base with
  | nil => simp [product,choiceCount,localRowCount,scopeCount]
  | cons f fs ih =>
    obtain ⟨size,choices,rows,scope⟩ := ih (base+1)
    refine ⟨by simp [product],?_,?_,?_⟩
    · change (factor G base f).2.length + choiceCount (product G fs (base+1)) = f.2.length + choiceCount fs
      simp only [factor,List.length_map,choices]
    · change ((f.2.map (image G base f)).map List.length).sum + localRowCount (product G fs (base+1)) ≤
          ((f.2.map List.length).sum + localRowCount fs) + (f.2.length + choiceCount fs)*G.length
      rw [Nat.add_mul]
      have head := optionRows G base f f.2
      omega
    · change (names G base).length + scopeCount (product G fs (base+1)) = (fs.length+1)*G.length
      simp only [names,List.length_map,List.length_range,scope,Nat.succ_mul]
      omega

theorem compile_counts (G : Equations) (fs : Body) :
    (compile G fs).2.length = fs.length+1 ∧ choiceCount (compile G fs).2 = choiceCount fs+1 ∧
    localRowCount (compile G fs).2 ≤ localRowCount fs + (choiceCount fs+1)*G.length ∧
    scopeCount (compile G fs).2 = (fs.length+1)*G.length := by
  obtain ⟨size,choices,rows,scope⟩ := product_counts G (complete G fs) 0
  have count : choiceCount (complete G fs) = choiceCount fs+1 := by
    simp [complete,choiceCount,free]
  have localRows : localRowCount (complete G fs) = localRowCount fs := by
    simp [complete,localRowCount,free]
  have factors : (complete G fs).length = fs.length+1 := by simp [complete]
  exact ⟨size.trans factors,choices.trans count,by simpa only [compile,count,localRows] using rows,
    by simpa only [compile,factors] using scope⟩

theorem image_row_width (G : Equations) (i : Nat) (f : Factor) {F : Equations} (listed : F ∈ f.2)
    {e : Eqn} (row : e ∈ image G i f F) : e.vars.length ≤ G.length := by
  have haveOption : image G i f F ∈ (factor G i f).2 := List.mem_map_of_mem listed
  have covered : e.vars ⊆ names G i := factor_scoped G i f _ haveOption e row
  have distinct : e.vars.Nodup := (XORSAT.nodup_labels _).sublist (AffineRows.project_board _ _ e row)
  simpa only [names,List.length_map,List.length_range] using distinct.length_le_of_subset covered

end SignatureImage

private theorem select_counts (p : BlockPacket) :
    (selectBlock p.1 p.2).2.length ≤ p.2.length+1 ∧
    choiceCount (selectBlock p.1 p.2).2 ≤ choiceCount p.2+1 ∧
    localRowCount (selectBlock p.1 p.2).2 ≤ localRowCount p.2 + (choiceCount p.2+1)*p.1.length ∧
    scopeCount (selectBlock p.1 p.2).2 ≤ max (scopeCount p.2) ((p.2.length+1)*p.1.length) := by
  have unchanged : p.2.length ≤ p.2.length+1 ∧ choiceCount p.2 ≤ choiceCount p.2+1 ∧
      localRowCount p.2 ≤ localRowCount p.2+(choiceCount p.2+1)*p.1.length ∧
      scopeCount p.2 ≤ max (scopeCount p.2) ((p.2.length+1)*p.1.length) :=
    ⟨Nat.le_succ _,Nat.le_succ _,Nat.le_add_right _ _,le_max_left _ _⟩
  unfold selectBlock
  dsimp only
  split
  · exact unchanged
  · split
    · obtain ⟨f,c,r,s⟩ := SignatureImage.compile_counts p.1 p.2
      exact ⟨f.le,c.le,r,s.le.trans (le_max_right _ _)⟩
    · exact unchanged

theorem Descent.sizeBounds {p q : BlockPacket} {k : Nat} (path : Descent p k q) :
    q.2.length ≤ p.2.length+k ∧ choiceCount q.2 ≤ choiceCount p.2+k ∧
    localRowCount q.2 ≤ localRowCount p.2 + k*(choiceCount p.2+k)*p.1.length ∧
    scopeCount q.2 ≤ max (scopeCount p.2) ((p.2.length+k)*p.1.length) := by
  induction path with
  | fixed => simp
  | @step p shorter k q tail ih =>
    let x := selectBlock p.1 p.2
    have width : x.1.length ≤ p.1.length := Nat.le_of_lt shorter
    obtain ⟨initF,initC,initR,initS⟩ := select_counts p
    obtain ⟨endF,endC,endR,endS⟩ := ih
    have sumF : x.2.length+k ≤ p.2.length+(k+1) := by dsimp only [x]; omega
    have sumC : choiceCount x.2+k ≤ choiceCount p.2+(k+1) := by dsimp only [x]; omega
    have oneC : choiceCount p.2+1 ≤ choiceCount p.2+(k+1) := by omega
    have firstPart := Nat.mul_le_mul_right p.1.length oneC
    have nextPart := Nat.mul_le_mul (Nat.mul_le_mul_left k sumC) width
    have distribute (r : Nat) : (k+1)*r*p.1.length = k*r*p.1.length + r*p.1.length := by
      rw [Nat.succ_mul,Nat.add_mul]
    have previousBodies : (p.2.length+1)*p.1.length ≤ (p.2.length+(k+1))*p.1.length :=
      Nat.mul_le_mul_right _ (by omega)
    refine ⟨endF.trans sumF,endC.trans sumC,?_,?_⟩
    · calc
        localRowCount q.2 ≤ localRowCount x.2 + k*(choiceCount x.2+k)*x.1.length := endR
        _ ≤ (localRowCount p.2 + (choiceCount p.2+1)*p.1.length) +
              k*(choiceCount p.2+(k+1))*p.1.length := Nat.add_le_add initR nextPart
        _ ≤ localRowCount p.2 + (k+1)*(choiceCount p.2+(k+1))*p.1.length := by
          rw [distribute]
          omega
    · refine endS.trans (max_le ?_ ?_)
      · exact initS.trans (max_le_max_left _ previousBodies)
      · exact (Nat.mul_le_mul sumF width).trans (le_max_right _ _)

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Descent.sizeBounds
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.SignatureImage.image_row_width
