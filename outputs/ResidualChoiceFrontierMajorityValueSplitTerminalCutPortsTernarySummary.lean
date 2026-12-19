import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsBoundedFreeNative
import ResidualThreePortEdges

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary

open SignedSharing (Form Triple Source rowHolds complement_source)

abbrev Phase := ThreePortEdges.Phase

def oddFirst : Phase := (true,false,false)
def oddSecond : Phase := (false,true,false)
def oddThird : Phase := (false,false,true)

def opposite (p : Phase) : Phase := (!p.1,!p.2.1,!p.2.2)

def Fiber (f : Form) (p : Triple) (v : Phase) : Prop :=
  ∃ a, Source f a ∧ ThreePortEdges.view p a = v

def accepts (bits v : Phase) : Bool :=
  (v.1 == v.2.1 || v.1 == v.2.2 || bits.1) &&
  (v.2.1 == v.1 || v.2.1 == v.2.2 || bits.2.1) &&
  (v.2.2 == v.1 || v.2.2 == v.2.1 || bits.2.2)

def equality (x y : Nat) : Triple := (x,y,y)

/-- Keep the remaining relation in the original row language. Two rejected singleton
phases combine into one equality. Three rejections combine into two equalities. -/
def summary (p : Triple) (bits : Phase) : Form :=
  if bits.1 then
    if bits.2.1 then
      if bits.2.2 then [] else [(p.2.2,p.1,p.2.1)]
    else
      if bits.2.2 then [(p.2.1,p.1,p.2.2)] else [equality p.2.1 p.2.2]
  else
    if bits.2.1 then
      if bits.2.2 then [p] else [equality p.1 p.2.2]
    else
      if bits.2.2 then [equality p.1 p.2.1] else [equality p.1 p.2.1,equality p.1 p.2.2]

theorem summary_count (p : Triple) (bits : Phase) : (summary p bits).length ≤ 2 := by
  obtain ⟨u,v,w⟩ := bits
  cases u <;> cases v <;> cases w <;> simp [summary]

theorem summary_names {p : Triple} {bits : Phase} {r : Triple} (used : r ∈ summary p bits) :
    Pivot.rowNames r ⊆ ThreePortEdges.names p := by
  obtain ⟨u,v,w⟩ := bits
  cases u <;> cases v <;> cases w <;> simp only [summary,Bool.false_eq_true,
    ite_false,ite_true,List.mem_cons,List.not_mem_nil,or_false] at used <;>
    rcases used with rfl | rfl <;> simp [equality,Pivot.rowNames,ThreePortEdges.names,List.subset_def]

theorem summary_table (p : Triple) (bits : Phase) (a : Nat → Bool) :
    Source (summary p bits) a ↔ accepts bits (ThreePortEdges.view p a) = true := by
  obtain ⟨x,y,z⟩ := p
  obtain ⟨i,j,k⟩ := bits
  cases i <;> cases j <;> cases k <;> cases xVal : a x <;> cases yVal : a y <;> cases zVal : a z <;>
    simp [summary,equality,Source,rowHolds,accepts,ThreePortEdges.view,xVal,yVal,zVal]

theorem constant_fiber (f : Form) (p : Triple) (v : Bool) : Fiber f p (v,v,v) :=
  ⟨fun _ => v,fun _ _ => .inl rfl,rfl⟩

theorem fiber_opposite (f : Form) (p : Triple) (v : Phase) :
    Fiber f p (opposite v) ↔ Fiber f p v := by
  have swap (w : Phase) : Fiber f p w → Fiber f p (opposite w) := by
    rintro ⟨a,works,values⟩
    exact ⟨fun x => !(a x),complement_source works,congrArg opposite values⟩
  have twice : opposite (opposite v) = v := by
    rcases v with ⟨i,j,k⟩
    simp [opposite]
  exact ⟨fun h => twice ▸ swap (opposite v) h,swap v⟩

def Exact (f : Form) (p : Triple) (bits : Phase) : Prop :=
  (bits.1 = true ↔ Fiber f p oddFirst) ∧
  (bits.2.1 = true ↔ Fiber f p oddSecond) ∧
  (bits.2.2 = true ↔ Fiber f p oddThird)

theorem accepts_exact {f : Form} {p : Triple} {bits : Phase}
    (table : Exact f p bits) (v : Phase) : accepts bits v = true ↔ Fiber f p v := by
  obtain ⟨first,second,third⟩ := table
  have a : Fiber f p (false,true,true) ↔ Fiber f p oddFirst := fiber_opposite f p oddFirst
  have b : Fiber f p (true,false,true) ↔ Fiber f p oddSecond := fiber_opposite f p oddSecond
  have c : Fiber f p (true,true,false) ↔ Fiber f p oddThird := fiber_opposite f p oddThird
  have z := constant_fiber f p false
  have o := constant_fiber f p true
  rcases v with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k <;> simp [accepts,z,o]
  · exact third
  · exact second
  · exact first.trans a.symm
  · exact first
  · exact second.trans b.symm
  · exact third.trans c.symm

theorem summary_exact {f : Form} {p : Triple} {bits : Phase}
    (table : Exact f p bits) (a : Nat → Bool) :
    Source (summary p bits) a ↔ Fiber f p (ThreePortEdges.view p a) :=
  (summary_table ..).trans (accepts_exact table _)

/-- With one rejected pair of phases, each pair of distinct positions can still
disagree in an accepted phase. -/
theorem single_rejection_keeps_pair_choices :
    (accepts (false,true,true) oddSecond = true ∧ (oddSecond.1 ≠ oddSecond.2.1)) ∧
    (accepts (false,true,true) oddThird = true ∧ (oddThird.1 ≠ oddThird.2.2)) ∧
    (accepts (false,true,true) oddSecond = true ∧ (oddSecond.2.1 ≠ oddSecond.2.2)) ∧
    accepts (false,true,true) oddFirst = false := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary
