import ResidualColourTwoPortProjection
import CslibFrontier.Foundations.Data.List.ListsUpTo

namespace CanonicalResidual.ColourApexFold.TwoPortProjection

abbrev Proposal := Graph × Edge × List Nat

def insideBoundary (p : Proposal) (v : Nat) : Bool :=
  v == p.2.1.1 || v == p.2.1.2 || p.2.2.contains v

def closedCheck (p : Proposal) : Bool :=
  let (g,ports,r) := p
  (g.1.contains ports.1 && g.1.contains ports.2 && ports.1 != ports.2) &&
    ((!r.contains ports.1 && !r.contains ports.2) && r.all g.1.contains) &&
    r.all fun x => g.1.all fun y => !adjacent g x y || insideBoundary p y

theorem closedCheck_exact (p : Proposal) : closedCheck p = true ↔ Enclosed p.1 p.2.1 p.2.2 := by
  rcases p with ⟨g,ports,r⟩
  have absent (v : Nat) : (!r.contains v) = true ↔ v ∉ r := by
    rw [Bool.not_eq_true',Bool.eq_false_iff]
    exact not_congr List.contains_iff_mem
  have closure (x y : Nat) : (!adjacent g x y || insideBoundary (g,ports,r) y) = true ↔
      (adjacent g x y = true → y = ports.1 ∨ y = ports.2 ∨ y ∈ r) := by
    simp only [insideBoundary,Bool.or_eq_true_iff,Bool.not_eq_true',Bool.eq_false_iff,
      beq_iff_eq,List.contains_iff_mem,or_assoc]
    by_cases link : adjacent g x y = true <;> simp [link]
  simp only [closedCheck,Bool.and_eq_true_iff,List.contains_iff_mem,bne_iff_ne,absent,
    List.all_eq_true,closure]
  exact ⟨fun ⟨⟨⟨⟨u,v⟩,dist⟩,⟨⟨ru,rv⟩,scope⟩⟩,hr⟩ => ⟨u,v,dist,scope,ru,rv,hr⟩,
    fun h => ⟨⟨⟨⟨h.primary,h.secondary⟩,h.distinct⟩,
      ⟨⟨h.primaryOutside,h.secondaryOutside⟩,fun _ hi => h.contained hi⟩⟩,h.isolated⟩⟩

def paletteWords (cap : Nat) : List (List Nat) := ([0,1,2] : List Nat).listsUpTo cap

def indexedColour (ports : Edge) (same : Bool) (labels : List Edge) (v : Nat) : Nat :=
  if v == ports.1 then 0
  else if v == ports.2 then (if same then 0 else 1)
  else ((labels.find? fun e => e.1 == v).getD (0,0)).2 % 3

def indexedPaint (ports : Edge) (same : Bool) (labels : List Edge) (v : Nat) : Fin 3 :=
  ⟨indexedColour ports same labels v,by
    by_cases first : v = ports.1
    · simp [indexedColour,first]
    by_cases last : v = ports.2
    · rw [indexedColour,ite_eq_right (fun h => first (beq_iff_eq.mp h)),ite_eq_left (beq_iff_eq.mpr last)]
      cases same <;> decide
    · simp only [indexedColour,beq_iff_eq,first,last,ite_false]
      exact Nat.mod_lt _ (by decide)⟩

theorem indexedPaint_last {ports : Edge} (distinct : ports.1 ≠ ports.2) (same : Bool)
    (labels : List Edge) : indexedPaint ports same labels ports.2 = phaseColour same := by
  apply Fin.ext
  cases same <;> simp [indexedPaint,indexedColour,phaseColour,distinct.symm]

theorem lookup_zip (f : Nat → Fin 3) {r : List Nat} {v : Nat} (used : v ∈ r) :
    ((r.zip (r.map fun x => (f x).val)).find? fun e => e.1 == v).getD (0,0) = (v,(f v).val) := by
  induction r with
  | nil => simp at used
  | cons a tail ih =>
    by_cases eq : a = v
    · subst a
      simp
    · have stays : v ∈ tail := (List.mem_cons.mp used).resolve_left (Ne.symm eq)
      simpa [List.find?_cons,eq] using ih stays

private theorem indexedPaint_agrees {p : Proposal} (closed : Enclosed p.1 p.2.1 p.2.2)
    {same : Bool} {f : Nat → Fin 3} (first : f p.2.1.1 = 0) (last : f p.2.1.2 = phaseColour same)
    {x : Nat} (used : x ∈ (interior p.1 p.2.1 p.2.2).1) :
    indexedPaint p.2.1 same (p.2.2.zip (p.2.2.map fun v => (f v).val)) x = f x := by
  rcases interior_member.mp used with eq | eq | hr
  · subst x
    apply Fin.ext
    simp [indexedPaint,indexedColour,first]
  · subst x
    exact (indexedPaint_last closed.distinct _ _).trans last.symm
  · have a : x ≠ p.2.1.1 := fun e => closed.primaryOutside (e ▸ hr)
    have b : x ≠ p.2.1.2 := fun e => closed.secondaryOutside (e ▸ hr)
    apply Fin.ext
    simp only [indexedPaint,indexedColour,beq_iff_eq,a,b,ite_false,lookup_zip f hr,
      Nat.mod_eq_of_lt (f x).isLt]

def properIndexed (data : (Graph × Edge × Bool) × List Edge) : Bool :=
  let ((g,ports,same),labels) := data
  g.2.all fun e => indexedColour ports same labels e.1 != indexedColour ports same labels e.2

theorem properIndexed_exact {g : Graph} {ports : Edge} {same : Bool} {labels : List Edge}
    (scope : PairQuotient.ScopedEdges g) :
    properIndexed ((g,ports,same),labels) = true ↔ Proper g (indexedPaint ports same labels) := by
  simp only [properIndexed,List.all_eq_true,bne_iff_ne]
  constructor
  · intro pass x _ y _ link samePaint
    have value := congrArg Fin.val samePaint
    rcases adjacent_iff.mp link with xy | yx
    · exact pass (x,y) xy value
    · exact pass (y,x) yx value.symm
  · intro pass e used sameCode
    exact pass e.1 (scope e used).1 e.2 (scope e used).2 (adjacent_iff.mpr (Or.inl used))
      (Fin.ext sameCode)

def checkWord (p : Proposal × Bool) (word : List Nat) : Bool :=
  let ((g,ports,r),same) := p
  properIndexed ((g,ports,same),r.zip word)

def localProblem (p : Proposal) : Proposal := (interior p.1 p.2.1 p.2.2,p.2)

def checkInterior (cap : Nat) (p : Proposal × Bool) : Bool := (paletteWords cap).any (checkWord p)

def phaseCheck (cap : Nat) (p : Proposal × Bool) : Bool := checkInterior cap (localProblem p.1,p.2)

theorem phaseCheck_exact {p : Proposal} (closed : Enclosed p.1 p.2.1 p.2.2) {cap : Nat}
    (small : p.2.2.length ≤ cap) (same : Bool) :
    phaseCheck cap (p,same) = true ↔ Phase p.1 p.2.1 p.2.2 same := by
  have scope : PairQuotient.ScopedEdges (interior p.1 p.2.1 p.2.2) := by
    intro e used
    have stays := Bool.and_eq_true_iff.mp (List.mem_filter.mp used).2
    exact ⟨List.contains_iff_mem.mp stays.1,List.contains_iff_mem.mp stays.2⟩
  rw [phaseCheck,checkInterior,List.any_eq_true]
  constructor
  · rintro ⟨word,_,pass⟩
    let labels := p.2.2.zip word
    have proper := (properIndexed_exact scope).mp pass
    exact ⟨indexedPaint p.2.1 same labels,proper,by apply Fin.ext; simp [indexedPaint,indexedColour],
      indexedPaint_last closed.distinct same labels⟩
  · rintro ⟨f,proper,first,last⟩
    let word := p.2.2.map fun v => (f v).val
    refine ⟨word,List.mem_listsUpTo.mpr ⟨by simpa [word] using small,?_⟩,?_⟩
    · intro c hc
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hc
      have bound := (f x).isLt
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · apply (properIndexed_exact scope).mpr
      intro x hx y hy link
      rw [indexedPaint_agrees closed first last hx,indexedPaint_agrees closed first last hy]
      exact proper x hx y hy link

def eligibleRegion (cap : Nat) (p : Proposal) : Bool :=
  !p.2.2.isEmpty && decide (p.2.2.length ≤ cap) && closedCheck p

def project (cap : Nat) (p : Proposal) : Option (Option Graph) :=
  if eligibleRegion cap p then
    let inside := localProblem p
    some (rewrite p.1 p.2.1 p.2.2 (checkInterior cap (inside,true)) (checkInterior cap (inside,false)))
  else none

theorem project_eq (cap : Nat) (p : Proposal) : project cap p =
    if eligibleRegion cap p then
      some (rewrite p.1 p.2.1 p.2.2 (phaseCheck cap (p,true)) (phaseCheck cap (p,false))) else none := rfl

theorem project_exact {cap : Nat} {p : Proposal} {out : Option Graph} (used : project cap p = some out) :
    PairQuotient.Feasible out ↔ Colourable p.1 3 := by
  rw [project_eq] at used
  split at used
  · rename_i eligible
    obtain ⟨bounds,closed⟩ := Bool.and_eq_true_iff.mp eligible
    have small := (Bool.and_eq_true_iff.mp bounds).2
    have h := closedCheck_exact p |>.mp closed
    cases used
    exact rewrite_exact h (phaseCheck_exact h (of_decide_eq_true small) true)
      (phaseCheck_exact h (of_decide_eq_true small) false)
  · contradiction

end CanonicalResidual.ColourApexFold.TwoPortProjection
