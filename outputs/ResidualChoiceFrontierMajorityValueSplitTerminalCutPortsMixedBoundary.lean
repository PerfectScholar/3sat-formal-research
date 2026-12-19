import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsMixedExterior
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsWideInterfaceLower

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form Source)

theorem phase_value {k : Nat} (a : Phase (k+1)) (i : Fin (k+1)) :
    a i = ((Fin.cons false (tailPhase a) : Phase (k+1)) i ^^ a 0) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · cases x : a j.succ <;> cases z : a 0 <;> simp [tailPhase,x,z]

private theorem zero_cons (k : Nat) : (Fin.cons false (fun _ : Fin k => false)) = (fun _ => false) := by
  funext i
  exact Fin.cases (by simp) (fun j => by simp) i

theorem tail_zero_iff {k : Nat} (a : Phase (k+1)) :
    tailPhase a = (fun _ => false) ↔ ∀ i, a i = a 0 := by
  constructor
  · intro h i
    simpa [h,zero_cons] using phase_value a i
  · intro fixed
    funext i
    simp [tailPhase,fixed i.succ]

theorem phase_mixed_iff {k : Nat} (a : Phase (k+1)) :
    Both (List.range (k+1)) (lift a) ↔ tailPhase a ≠ (fun _ => false) := by
  constructor
  · rintro ⟨⟨x,hx,yes⟩,⟨y,hy,no⟩⟩ flat
    let i : Fin (k+1) := ⟨x,List.mem_range.mp hx⟩
    let j : Fin (k+1) := ⟨y,List.mem_range.mp hy⟩
    have same := ((tail_zero_iff a).mp flat i).trans (((tail_zero_iff a).mp flat j).symm)
    have hi : a i = true := (lift_value a i).symm.trans yes
    have lo : a j = false := (lift_value a j).symm.trans no
    exact Bool.noConfusion (hi.symm.trans (same.trans lo))
  · intro nonconstant
    have unequal : ∃ i, a i ≠ a 0 := by
      by_contra! fixed
      exact nonconstant ((tail_zero_iff a).mpr fixed)
    obtain ⟨i,different⟩ := unequal
    have a0In : (0 : Nat) ∈ List.range (k+1) := List.mem_range.mpr (Nat.succ_pos _)
    have iIn : i.val ∈ List.range (k+1) := List.mem_range.mpr i.isLt
    have a0 : lift a 0 = a 0 := lift_value a 0
    have vi := lift_value a i
    cases bit : a 0
    · have hi : a i = true := by cases hi : a i <;> simp_all
      exact ⟨⟨_,iIn,vi.trans hi⟩,⟨_,a0In,a0.trans bit⟩⟩
    · have lo : a i = false := by cases lo : a i <;> simp_all
      exact ⟨⟨_,a0In,a0.trans bit⟩,⟨_,iIn,vi.trans lo⟩⟩

private theorem both_congr {k : Nat} {a b : Nat → Bool} (same : ∀ x < k, a x = b x) :
    Both (List.range k) a ↔ Both (List.range k) b := by
  constructor <;> rintro ⟨⟨x,hx,hix⟩,⟨y,hy,loy⟩⟩
  · exact ⟨⟨x,hx,(same x (List.mem_range.mp hx)).symm.trans hix⟩,⟨y,hy,(same y (List.mem_range.mp hy)).symm.trans loy⟩⟩
  · exact ⟨⟨x,hx,(same x (List.mem_range.mp hx)).trans hix⟩,⟨y,hy,(same y (List.mem_range.mp hy)).trans loy⟩⟩

theorem represented_mixed {k : Nat} {f : Form} {bits : Optional k → Bool}
    (spec : Represents f bits) :
    Mixed f (List.range (k+1)) ↔ ∃ w, bits w = true := by
  classical
  constructor
  · rintro ⟨a,model,hasBoth⟩
    let p : Phase (k+1) := fun i => a i.val
    have agrees (x : Nat) (hx : x < k+1) : a x = lift p x := by simp [lift,p,hx]
    have mixed := (phase_mixed_iff p).mp ((both_congr agrees).mp hasBoth)
    have allowed := (spec p).mp ⟨a,model,agrees⟩
    exact ⟨⟨tailPhase p,mixed⟩,by simpa [relation,mixed] using allowed⟩
  · rintro ⟨w,seen⟩
    let p : Phase (k+1) := Fin.cons false w.val
    have chosen : relation bits p = true := (relation_independent bits w).trans seen
    have nzero : tailPhase p ≠ (fun _ => false) := by
      have tail : tailPhase p = w.val := by
        funext i
        simp [p,tailPhase]
      rw [tail]
      exact w.property
    obtain ⟨a,model,agrees⟩ := (spec p).mpr chosen
    exact ⟨a,model,(both_congr agrees).mpr ((phase_mixed_iff p).mpr nzero)⟩

theorem represented_query_exact {k : Nat} {f : Form} {bits : Optional k → Bool} {base : Nat}
    (fits : k+1 ≤ base) (small : ∀ r ∈ f, ∀ x ∈ Pivot.rowNames r, x < base)
    (spec : Represents f bits) :
    Pinned (withMixed f (List.range (k+1)) base) ↔ ∃ w, bits w = true := by
  have nonempty : List.range (k+1) ≠ [] := by simp
  have visible (x : Nat) (hx : x ∈ List.range (k+1)) : x < base := (List.mem_range.mp hx).trans_le fits
  exact (withMixed_exact nonempty visible small).trans (represented_mixed spec)

theorem all_visible_interface {k : Nat} {f : Form}
    (small : ∀ r ∈ f, ∀ x ∈ Pivot.rowNames r, x < k) (a : Phase k) :
    Interface f a ↔ Source f (lift a) := by
  constructor
  · rintro ⟨b,bWorks,keep⟩ r hr
    exact (Ports.row_congr (fun x hx => keep x (small r hr x hx))).mp (bWorks r hr)
  · exact fun h => ⟨lift a,h,fun _ _ => rfl⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
