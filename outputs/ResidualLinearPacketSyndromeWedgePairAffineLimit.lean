import ResidualLinearPacketSyndromeWedgePairFusion

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion

set_option maxHeartbeats 1200000

private theorem two_guards_full :
    ∀ s t u v x y z target : Bool, (x || y || z) = true →
      ∃ g h k : Bool, (g ≠ s ∨ h ≠ t) ∧ (g ≠ u ∨ k ≠ v) ∧
        ((x && g) ^^ (y && h) ^^ (z && k)) = target := by
  decide +kernel

theorem distinct_petals_all_parities {a b c d : Nat} (fresh : ([a,b,c,d] : List Nat).Nodup)
    (s t u v x y z target : Bool) (nonzero : (x || y || z) = true) :
    ∃ p : Potential, Accepts ((a,b,c),(s,t)) p ∧ Accepts ((a,b,d),(u,v)) p ∧
      ((x && edgeBit p (a,b)) ^^ (y && edgeBit p (a,c)) ^^ (z && edgeBit p (a,d))) = target := by
  obtain ⟨g,h,k,first,last,value⟩ := two_guards_full s t u v x y z target nonzero
  have distinct : (a ≠ b ∧ a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) ∧ c ≠ d := by
    simpa [List.nodup_cons,not_or,and_assoc] using fresh
  obtain ⟨⟨ab,ac,ad⟩,⟨bc,bd⟩,cd⟩ := distinct
  let p : Potential := fun w => if w = b then g else if w = c then h else if w = d then k else false
  have ra : p a = false := by simp [p,ab,ac,ad]
  have rb : p b = g := by simp [p]
  have rc : p c = h := by simp [p,Ne.symm bc]
  have rd : p d = k := by simp [p,Ne.symm bd,Ne.symm cd]
  refine ⟨p,?_⟩
  simpa only [Accepts,edgeBit,ra,rb,rc,rd,Bool.false_xor] using And.intro first (And.intro last value)

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion
