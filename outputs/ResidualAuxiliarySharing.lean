import ResidualAuxiliaryFixing

/-! Individually minimal encodings of independent boundaries cannot be shared by identification. -/
namespace CanonicalResidual.WideAuxiliary

open Cslib.Logic.PL

def exteriorVars (f : CNF Nat) (aux : Finset Nat) : Finset Nat := f.vars.toFinset \ aux

private theorem eval_of_agreement {f : CNF Nat} {a b : Nat → Bool}
    (same : ∀ v ∈ f.vars, a v = b v) (model : f.eval a = true) : f.eval b = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro row used
  obtain ⟨l,inRow,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model row used)
  have inFormula : l.1 ∈ f.vars := CNF.mem_vars.mpr ⟨row,used,l.2,by simpa using inRow⟩
  exact (Clause.eval_eq_true_iff ..).mpr ⟨l,inRow,(same _ inFormula).symm.trans on⟩

private theorem retarget_model {f : CNF Nat} {aux : Finset Nat} {a b : Nat → Bool}
    (same : ∀ v ∈ exteriorVars f aux, b v = a v) (model : f.eval b = true) :
    ∃ c, (∀ v ∉ aux, c v = a v) ∧ (∀ v ∈ aux, c v = b v) ∧ f.eval c = true := by
  let c (v : Nat) := if v ∈ aux then b v else a v
  refine ⟨c,fun v outside => by simp [c,outside],fun v used => by simp [c,used],?_⟩
  apply eval_of_agreement _ model
  intro v used
  by_cases inside : v ∈ aux
  · simp [c,inside]
  · have visible : v ∈ exteriorVars f aux := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr used,inside⟩
    simpa [c,inside] using same v visible

theorem append_extensions_iff {f g : CNF Nat} {xs ys : Finset Nat} {a : Nat → Bool}
    (leftNoCapture : Disjoint (exteriorVars f xs) ys) (rightNoCapture : Disjoint (exteriorVars g ys) xs) :
    ExtendsBy (f ++ g) (xs ∪ ys) a ↔ ∃ b c : Nat → Bool,
      (∀ v ∉ xs, b v = a v) ∧ f.eval b = true ∧
      (∀ v ∉ ys, c v = a v) ∧ g.eval c = true ∧ (∀ v ∈ xs ∩ ys, b v = c v) := by
  constructor
  · rintro ⟨m,agrees,model⟩
    rw [CNF.eval_append,Bool.and_eq_true] at model
    have left (v : Nat) (used : v ∈ exteriorVars f xs) : m v = a v :=
      agrees v (by
        rw [Finset.mem_union]
        exact not_or.mpr ⟨(Finset.mem_sdiff.mp used).2,fun h => Finset.disjoint_left.mp leftNoCapture used h⟩)
    have right (v : Nat) (used : v ∈ exteriorVars g ys) : m v = a v :=
      agrees v (by
        rw [Finset.mem_union]
        exact not_or.mpr ⟨fun h => Finset.disjoint_left.mp rightNoCapture used h,(Finset.mem_sdiff.mp used).2⟩)
    obtain ⟨b,leftOutside,leftInside,leftModel⟩ := retarget_model left model.1
    obtain ⟨c,rightOutside,rightInside,rightModel⟩ := retarget_model right model.2
    refine ⟨b,c,leftOutside,leftModel,rightOutside,rightModel,?_⟩
    intro v shared
    obtain ⟨inX,inY⟩ := Finset.mem_inter.mp shared
    exact (leftInside v inX).trans (rightInside v inY).symm
  · rintro ⟨b,c,leftOutside,leftModel,rightOutside,rightModel,shared⟩
    let m (v : Nat) := if v ∈ xs then b v else if v ∈ ys then c v else a v
    refine ⟨m,fun v outside => ?_,?_⟩
    · have neither := not_or.mp (mt Finset.mem_union.mpr outside)
      simp [m,neither.1,neither.2]
    · rw [CNF.eval_append,Bool.and_eq_true]
      refine ⟨eval_of_agreement ?_ leftModel,eval_of_agreement ?_ rightModel⟩
      · intro v seen
        by_cases inX : v ∈ xs
        · simp [m,inX]
        · have visible : v ∈ exteriorVars f xs := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr seen,inX⟩
          have notY : v ∉ ys := fun inY => Finset.disjoint_left.mp leftNoCapture visible inY
          simpa [m,inX,notY] using leftOutside v inX
      · intro v seen
        by_cases inY : v ∈ ys
        · by_cases inX : v ∈ xs
          · simpa [m,inX] using (shared v (Finset.mem_inter.mpr ⟨inX,inY⟩)).symm
          · simp [m,inX,inY]
        · have visible : v ∈ exteriorVars g ys := Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr seen,inY⟩
          have notX : v ∉ xs := fun inX => Finset.disjoint_left.mp rightNoCapture visible inX
          simpa [m,notX,inY] using rightOutside v inY

theorem opposite_forcing_breaks_append {f g : CNF Nat} {xs ys : Finset Nat} {left right : Clause Nat}
    {x : Nat} (inX : x ∈ xs) (inY : x ∈ ys)
    (exactF : Represents f xs left) (exactG : Represents g ys right)
    (independent : Disjoint (exteriorVars f xs) (exteriorVars g ys))
    (leftNoCapture : Disjoint (exteriorVars f xs) ys) (rightNoCapture : Disjoint (exteriorVars g ys) xs)
    (leftCannot : ¬ Represents (f.restrict x false) (xs.erase x) left)
    (rightCannot : ¬ Represents (g.restrict x true) (ys.erase x) right) :
    ∃ a, Clause.eval a left = true ∧ Clause.eval a right = true ∧ ¬ ExtendsBy (f ++ g) (xs ∪ ys) a := by
  obtain ⟨u,uYes,forcesF⟩ := failure_to_fix_forces inX exactF (bit := true) leftCannot
  obtain ⟨v,vYes,forcesG⟩ := failure_to_fix_forces inY exactG (bit := false) rightCannot
  let a (w : Nat) := if w ∈ exteriorVars f xs then u w else v w
  have agreesF (w : Nat) (seen : w ∈ exteriorVars f xs) : a w = u w := by simp [a,seen]
  have agreesG (w : Nat) (seen : w ∈ exteriorVars g ys) : a w = v w := by
    have off : w ∉ exteriorVars f xs := fun inF => Finset.disjoint_left.mp independent inF seen
    simp [a,off]
  obtain ⟨bu,sameU,modelU⟩ := (exactF u).mpr uYes
  obtain ⟨bv,sameV,modelV⟩ := (exactG v).mpr vYes
  obtain ⟨cu,outerU,_,newU⟩ := retarget_model
    (fun w seen => (sameU w (Finset.mem_sdiff.mp seen).2).trans (agreesF w seen).symm) modelU
  obtain ⟨cv,outerV,_,newV⟩ := retarget_model
    (fun w seen => (sameV w (Finset.mem_sdiff.mp seen).2).trans (agreesG w seen).symm) modelV
  refine ⟨a,(exactF a).mp ⟨cu,outerU,newU⟩,(exactG a).mp ⟨cv,outerV,newV⟩,?_⟩
  intro joint
  obtain ⟨b,c,leftOutside,leftModel,rightOutside,rightModel,shared⟩ :=
    (append_extensions_iff leftNoCapture rightNoCapture).mp joint
  obtain ⟨d,atU,keepsF,validF⟩ := retarget_model
    (fun w seen => (leftOutside w (Finset.mem_sdiff.mp seen).2).trans (agreesF w seen)) leftModel
  obtain ⟨e,atV,keepsG,validG⟩ := retarget_model
    (fun w seen => (rightOutside w (Finset.mem_sdiff.mp seen).2).trans (agreesG w seen)) rightModel
  have forcedTrue := (keepsF x inX).symm.trans (forcesF d atU validF)
  have forcedFalse := (keepsG x inY).symm.trans (forcesG e atV validG)
  have clash := shared x (Finset.mem_inter.mpr ⟨inX,inY⟩)
  simp [forcedTrue,forcedFalse] at clash

end CanonicalResidual.WideAuxiliary

#print axioms CanonicalResidual.WideAuxiliary.append_extensions_iff
#print axioms CanonicalResidual.WideAuxiliary.opposite_forcing_breaks_append
