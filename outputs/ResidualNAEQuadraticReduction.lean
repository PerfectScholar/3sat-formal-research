import ResidualNAEQuadraticEnergy

namespace CanonicalResidual.NAE.QuadraticStar

open Cslib.Logic.PL

set_option maxHeartbeats 1400000

abbrev Spoke := Nat × Int
abbrev Four := (Spoke × Spoke) × (Spoke × Spoke)
abbrev Patch := Four × Quadratic
abbrev Reduction := List Coupling × Patch

def touches (v : Nat) (e : Coupling) : Bool :=
  e.1.1 != e.1.2 && (e.1.1 == v || e.1.2 == v)

def other (v : Nat) (e : Coupling) : Nat := if e.1.1 == v then e.1.2 else e.1.1

def spokes (v : Nat) (es : List Coupling) : List Spoke :=
  (es.filter (touches v)).map (fun e => (other v e,e.2))

def kept (v : Nat) (es : List Coupling) : List Coupling := es.filter (fun e => !(touches v e))

def spokeRead (a : Nat → Bool) (e : Spoke) : ℚ := (e.2 : ℚ) * spin (a e.1)

def amplitude (a : Nat → Bool) (es : List Spoke) : ℚ := (es.map (spokeRead a)).sum

def readFour (a : Nat → Bool) (q : Four) : ℚ :=
  spokeRead a q.1.1 + spokeRead a q.1.2 + spokeRead a q.2.1 + spokeRead a q.2.2

def patchValue (a : Nat → Bool) (p : Patch) : ℚ :=
  p.2.eval (a p.1.1.1.1) (a p.1.1.2.1) (a p.1.2.1.1) (a p.1.2.2.1)

def smallPatch (q : Four) : Patch :=
  (q,degreeThree q.1.1.2 q.1.2.2 q.2.1.2)

def largePatch (q : Four) : Patch :=
  (q,dominantShape q.1.1.2 q.1.2.2 q.2.1.2 q.2.2.2)

def suitable (q : Four) : Bool := dominant q.1.1.2 q.1.2.2 q.2.1.2 q.2.2.2

def orders (q : Four) : List Four :=
  let ((p,r),(s,t)) := q
  [q,((r,p),(s,t)),((s,r),(p,t)),((t,r),(s,p))]

def atFour (es : List Spoke) : Four :=
  ((es.getD 0 (0,0),es.getD 1 (0,0)),(es.getD 2 (0,0),es.getD 3 (0,0)))

def locate (es : List Spoke) : Option Patch :=
  let q := atFour es
  if es.length ≤ 3 then some (smallPatch q)
  else if es.length = 4 then ((orders q).find? suitable).map largePatch
  else none

def reduce (v : Nat) (es : List Coupling) : Option Reduction :=
  (locate (spokes v es)).map (fun patch => (kept v es,patch))

def reducedCost (a : Nat → Bool) (r : Reduction) : ℚ := energyCost a r.1 - patchValue a r.2

private theorem smallPatch_exact (a : Nat → Bool) (q : Four) (h : q.2.2.2 = 0) :
    patchValue a (smallPatch q) = |readFour a q| := by
  unfold patchValue smallPatch
  rw [degreeThree_exact]
  simp [star,readFour,spokeRead,h]

private theorem largePatch_exact (a : Nat → Bool) (q : Four) (h : suitable q = true) :
    patchValue a (largePatch q) = |readFour a q| := by
  unfold patchValue largePatch
  rw [dominant_exact _ _ _ _ _ _ _ _ h]
  rfl

private theorem ordering_invariant (a : Nat → Bool) (q r : Four) (h : r ∈ orders q) :
    readFour a r = readFour a q := by
  obtain ⟨⟨u,v⟩,w,z⟩ := q
  simp only [orders,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rfl
  · unfold readFour
    ring
  · unfold readFour
    ring
  · unfold readFour
    ring

private theorem read_atFour (a : Nat → Bool) (es : List Spoke) (h : es.length ≤ 4) :
    readFour a (atFour es) = amplitude a es := by
  obtain _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,_ | ⟨y,tail⟩⟩⟩⟩⟩ := es
  all_goals simp [atFour,readFour,spokeRead,amplitude] at h ⊢
  all_goals first | omega | ring

private theorem fourth_zero (es : List Spoke) (h : es.length ≤ 3) : (atFour es).2.2.2 = 0 := by
  obtain _ | ⟨u,_ | ⟨v,_ | ⟨w,_ | ⟨x,tail⟩⟩⟩⟩ := es <;> simp [atFour] at h ⊢
  omega

theorem locate_exact (a : Nat → Bool) {es : List Spoke} {p : Patch} (h : locate es = some p) :
    patchValue a p = |amplitude a es| := by
  by_cases short : es.length ≤ 3
  · have eq : smallPatch (atFour es) = p := by simpa [locate,short] using h
    rw [← eq,smallPatch_exact a _ (fourth_zero es short),read_atFour a es (by omega)]
  by_cases four : es.length = 4
  · cases eq : (orders (atFour es)).find? suitable with
    | none => simp [locate,four,eq] at h
    | some r =>
      have answer : largePatch r = p := by simpa [locate,short,four,eq] using h
      rw [← answer,largePatch_exact a r (List.find?_some eq),
        ordering_invariant a _ r (List.mem_of_find?_eq_some eq),read_atFour a es (by omega)]
  · simp [locate,short,four] at h

private theorem cost_update (a : Nat → Bool) (v : Nat) (b : Bool) (es : List Coupling) :
    energyCost (Function.update a v b) es =
      energyCost a (kept v es) + spin b * amplitude a (spokes v es) := by
  induction es with
  | nil => simp [energyCost,kept,spokes,amplitude]
  | cons e es ih =>
    obtain ⟨⟨x,y⟩,k⟩ := e
    change couplingCost (Function.update a v b) ((x,y),k) + energyCost (Function.update a v b) es = _
    rw [ih]
    have keep (hx : x = y ∨ x ≠ v ∧ y ≠ v) :
        touches v ((x,y),k) = false ∧ couplingCost (Function.update a v b) ((x,y),k) =
          couplingCost a ((x,y),k) := by
      rcases hx with rfl | ⟨hx,hy⟩
      · simp [touches,couplingCost,product,spin_sq]
      · simp [touches,couplingCost,product,Function.update_of_ne,hx,hy]
    have remove (hx : x ≠ y) (incident : x = v ∨ y = v) :
        touches v ((x,y),k) = true ∧
          couplingCost (Function.update a v b) ((x,y),k) = spin b * spokeRead a (other v ((x,y),k),k) := by
      rcases incident with rfl | rfl
      · simp [touches,couplingCost,product,other,spokeRead,hx,Ne.symm hx,Function.update_of_ne]
        ring
      · simp [touches,couplingCost,product,other,spokeRead,hx,Function.update_of_ne]
        ring
    by_cases incident : x ≠ y ∧ (x = v ∨ y = v)
    · obtain ⟨hit,cost⟩ := remove incident.1 incident.2
      rw [cost]
      simp only [kept,spokes,hit,Bool.not_true,List.filter_cons_of_neg,Bool.false_eq_true,not_false_eq_true,
        List.filter_cons_of_pos,List.map_cons,List.sum_cons,amplitude]
      unfold amplitude at *
      ring
    · have whereAt : x = y ∨ x ≠ v ∧ y ≠ v := by
        push Not at incident
        by_cases same : x = y
        · exact .inl same
        · exact .inr (incident same)
      obtain ⟨miss,cost⟩ := keep whereAt
      rw [cost]
      simp only [kept,spokes,miss,Bool.not_false,List.filter_cons_of_neg,Bool.false_eq_true,not_false_eq_true,
        List.filter_cons_of_pos,List.map_cons,List.sum_cons,energyCost]
      ring

theorem reduce_exact (a : Nat → Bool) {v : Nat} {es : List Coupling} {r : Reduction} (h : reduce v es = some r) :
    reducedCost a r = min (energyCost (Function.update a v false) es) (energyCost (Function.update a v true) es) := by
  cases found : locate (spokes v es) with
  | none => simp [reduce,found] at h
  | some p =>
    have same : (kept v es,p) = r := by simpa [reduce,found] using h
    subst r
    rw [reducedCost,locate_exact a found,cost_update,cost_update,← add_min]
    let q := amplitude a (spokes v es)
    change energyCost a (kept v es) - |q| = energyCost a (kept v es) + min (-1*q) (1*q)
    rw [neg_one_mul,one_mul]
    by_cases sign : 0 ≤ q
    · rw [abs_of_nonneg sign,min_eq_left (by linarith),sub_eq_add_neg]
    · rw [abs_of_neg (lt_of_not_ge sign),min_eq_right (by linarith),sub_neg_eq_add]

def rawStep (f : CNF Nat) (v : Nat) : Option (Int × Reduction) := do
  let e ← compile f
  let r ← reduce v e.2
  return (e.1,r)

theorem rawStep_projection (a : Nat → Bool) {f : CNF Nat} {v : Nat} {t : Int} {r : Reduction}
    (h : rawStep f v = some (t,r)) :
    reducedCost a r ≤ (t : ℚ) ↔ ∃ b : Bool, f.eval (Function.update a v b) = true := by
  cases entered : compile f with
  | none => simp [rawStep,entered] at h
  | some e =>
    cases found : reduce v e.2 with
    | none => simp [rawStep,entered,found] at h
    | some g =>
      have fields : e.1 = t ∧ g = r := by simpa [rawStep,entered,found] using h
      obtain ⟨rfl,rfl⟩ := fields
      rw [reduce_exact a found,min_le_iff,(compile_exact (Function.update a v false) entered).2,
        (compile_exact (Function.update a v true) entered).2]
      constructor
      · rintro (left | right)
        · exact ⟨false,left⟩
        · exact ⟨true,right⟩
      · rintro ⟨_ | _,ok⟩
        · exact Or.inl ok
        · exact Or.inr ok

#print axioms locate_exact
#print axioms reduce_exact
#print axioms rawStep_projection

end CanonicalResidual.NAE.QuadraticStar
