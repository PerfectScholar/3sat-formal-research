import ResidualChoiceFrontierMajorityValueSplitTerminalCutIncidentEqualityStaticNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage

open SignedSharing (Form Triple Source complement_source)
open Ports.Closure (cleanStep cleaned equalityRow tautology)

abbrev Names := Pivot.rowNames

def Linear (f : Form) : Prop :=
  (∀ r ∈ f, (Names r).Nodup) ∧
    ∀ r ∈ f, ∀ s ∈ f, ∀ p ∈ Names r, ∀ t ∈ Names r,
      p ≠ t → p ∈ Names s → t ∈ Names s → r = s

private theorem name_of_mention {r : Triple} {p : Nat} (hit : Pivot.mentions r p = true) :
    p ∈ Names r := by
  simp only [Names,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false]
  exact ((Pivot.mentions_exact r p).mp hit).imp Eq.symm (fun h => h.imp Eq.symm Eq.symm)

theorem row_distinct {f : Form} (shape : Linear f) {x y z : Nat} (used : (x,y,z) ∈ f) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  simpa [Names,Pivot.rowNames,List.nodup_cons,not_or, and_assoc] using shape.1 _ used

theorem separates_incident {f : Form} (shape : Linear f) {p t : Nat} (apart : p ≠ t) :
    ∃ a, Source (Pivot.incident f p) a ∧ a p = false ∧ a t = true := by
  classical
  by_cases special : ∃ r ∈ f, r.1 = t ∧ p ∈ Names r
  · obtain ⟨r,used,center,pIn⟩ := special
    let a (n : Nat) : Bool := Decidable.decide (n ≠ p ∧ n ∈ Names r)
    have pFalse : a p = false := by simp [a]
    have tIn : t ∈ Names r := by simp [Names,Pivot.rowNames,← center]
    have tTrue : a t = true := by simp [a,Ne.symm apart,tIn]
    refine ⟨a,?_,pFalse,tTrue⟩
    intro s live
    obtain ⟨sIn,sp⟩ := List.mem_filter.mp live
    have pInS := name_of_mention sp
    by_cases same : s = r
    · subst s
      obtain ⟨x,y,z⟩ := r
      obtain ⟨_,_,ends⟩ := row_distinct shape used
      change x = t at center
      change a x = a y ∨ a x = a z
      rw [center,tTrue]
      by_cases test : y = p
      · have right : z ≠ p := fun eq => ends (test.trans eq.symm)
        exact Or.inr (by simp [a,right,Names,Pivot.rowNames])
      · exact Or.inl (by simp [a,test,Names,Pivot.rowNames])
    · have off (n : Nat) (ls : n ∈ Names s) : a n = false := by
        apply Bool.eq_false_iff.mpr
        intro lit
        obtain ⟨np,nr⟩ : n ≠ p ∧ n ∈ Names r := of_decide_eq_true lit
        exact same (shape.2 s sIn r used p pInS n ls np.symm pIn nr)
      obtain ⟨x,y,z⟩ := s
      exact Or.inl ((off x (by simp [Names,Pivot.rowNames])).trans
        (off y (by simp [Names,Pivot.rowNames])).symm)
  · let a (n : Nat) : Bool := n == t
    have pFalse : a p = false := by simp [a,apart]
    have tTrue : a t = true := by simp [a]
    refine ⟨a,?_,pFalse,tTrue⟩
    rintro ⟨x,y,z⟩ live
    obtain ⟨used,hit⟩ := List.mem_filter.mp live
    have center : x ≠ t := fun same =>
      special ⟨(x,y,z),used,same,name_of_mention hit⟩
    have off : a x = false := by simp [a,center]
    by_cases left : y = t
    · have right : z ≠ t := fun same => (row_distinct shape used).2.2 (left.trans same.symm)
      exact Or.inr (off.trans (show a z = false by simp [a,right]).symm)
    · exact Or.inl (off.trans (show a y = false by simp [a,left]).symm)

theorem distinct_clean {f : Form} (shape : Linear f) : cleaned f = f := by
  apply List.filter_eq_self.mpr
  intro r used
  obtain ⟨x,y,z⟩ := r
  obtain ⟨a,b,_⟩ := row_distinct shape used
  simp [tautology,a,b]

theorem no_unit {f : Form} (shape : Linear f) : f.find? equalityRow = none := by
  apply List.find?_eq_none.mpr
  rintro ⟨x,y,z⟩ used
  simp [equalityRow,(row_distinct shape used).2.2]

theorem no_recognition {f : Form} (shape : Linear f) {p t : Nat} (apart : p ≠ t) :
    recognizes f p t = false := by
  obtain ⟨a,model,low,high⟩ := separates_incident shape apart
  apply Bool.eq_false_iff.mpr
  intro hit
  have forced := (recognizes_fixed f p t).mp hit a model low
  exact Bool.noConfusion (high.symm.trans forced)

theorem select_none_of_linear {q : Query} (shape : Linear q.1) : IncidentEquality.select q = none := by
  apply (IncidentEquality.select_none _).mpr
  refine ⟨?_,(first_none q.1).mpr (fun _ _ _ _ apart => no_recognition shape apart)⟩
  simp [cleanStep,distinct_clean shape,no_unit shape]

theorem core_eq_of_linear {q : Query} (shape : Linear q.1) : IncidentEquality.core q = q := by
  have fixed : IncidentEquality.step q = q := by simp [IncidentEquality.step,select_none_of_linear shape]
  exact Function.iterate_fixed fixed _

theorem static_eq_of_linear {q : Query} (shape : Linear q.1) : Static.Ground.run q = q := by
  rw [Static.Ground.run_exact,core_eq_of_linear shape]

def gadgetRows : Form := [(0,2,6),(4,5,0),(1,2,4),(6,1,5),(2,3,5),(3,4,6)]

def controlRows : Form := [(2,6,0),(4,5,0),(1,2,4),(6,1,5),(2,3,5),(3,4,6)]

theorem gadget_linear : Linear gadgetRows := by
  unfold Linear
  decide +kernel

theorem gadget_support_control :
    gadgetRows.map (fun r => (Names r).toFinset) = controlRows.map (fun r => (Names r).toFinset) := by
  decide +kernel

private theorem gadget_opposite {a : Nat → Bool} (model : Source gadgetRows a)
    (yes : a 0 = true) (no : a 1 = false) : False := by
  have hA : a 0 = a 2 ∨ a 0 = a 6 := model (0,2,6) (by decide)
  have hB : a 4 = a 5 ∨ a 4 = a 0 := model (4,5,0) (by decide)
  have hC : a 1 = a 2 ∨ a 1 = a 4 := model (1,2,4) (by decide)
  have hD : a 6 = a 1 ∨ a 6 = a 5 := model (6,1,5) (by decide)
  have hE : a 2 = a 3 ∨ a 2 = a 5 := model (2,3,5) (by decide)
  have hF : a 3 = a 4 ∨ a 3 = a 6 := model (3,4,6) (by decide)
  cases value : a 2
  · have e6 := hA.resolve_left fun e => Bool.noConfusion (yes.symm.trans (e.trans value))
    have h6 : a 6 = true := e6.symm.trans yes
    have e5 := hD.resolve_left fun e => Bool.noConfusion (h6.symm.trans (e.trans no))
    have h5 : a 5 = true := e5.symm.trans h6
    have h4 : a 4 = true := hB.elim (fun e => e.trans h5) (fun e => e.trans yes)
    have h3 : a 3 = true := hF.elim (fun e => e.trans h4) (fun e => e.trans h6)
    simp [value,h3,h5] at hE
  · have e4 := hC.resolve_left fun e => Bool.noConfusion (no.symm.trans (e.trans value))
    have h4 : a 4 = false := e4.symm.trans no
    have e5 := hB.resolve_right fun e => Bool.noConfusion (h4.symm.trans (e.trans yes))
    have h5 : a 5 = false := e5.symm.trans h4
    have h6 : a 6 = false := hD.elim (fun e => e.trans no) (fun e => e.trans h5)
    have e3 := hE.resolve_right fun e => Bool.noConfusion (value.symm.trans (e.trans h5))
    have h3 : a 3 = true := e3.symm.trans value
    simp [h3,h4,h6] at hF

theorem gadget_forces_ends {a : Nat → Bool} (model : Source gadgetRows a) : a 0 = a 1 := by
  cases h0 : a 0 <;> cases h1 : a 1
  · rfl
  · exact (gadget_opposite (complement_source model) (by simp [h0]) (by simp [h1])).elim
  · exact (gadget_opposite model h0 h1).elim
  · rfl

theorem gadget_pinned_no : ¬ Pinned (gadgetRows,0,1) := by
  rintro ⟨a,model,yes,no⟩
  exact Bool.noConfusion (yes.symm.trans ((gadget_forces_ends model).trans no))

theorem control_pinned_yes : Pinned (controlRows,0,1) := by
  let a (n : Nat) : Bool := n == 0 || n == 3 || n == 4
  refine ⟨a,?_,rfl,rfl⟩
  intro r live
  simp only [controlRows,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem control_linear : Linear controlRows := by
  unfold Linear
  decide +kernel

theorem pair_survives_static :
    Static.Ground.run (gadgetRows,0,1) = (gadgetRows,0,1) ∧
      Static.Ground.run (controlRows,0,1) = (controlRows,0,1) :=
  ⟨static_eq_of_linear gadget_linear,static_eq_of_linear control_linear⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.LinearImage
