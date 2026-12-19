import ResidualNAEQuadraticCliqueOddTriples

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples

open Iteration (Feasible)

set_option maxHeartbeats 4000000

def anchorMark (r : Coupling) : Bool := (r.1.1 % 3 == 0) && (r.1.2 % 3 == 0)

def creditMark (r : Coupling) : Bool :=
  (r.1.1 % 3 == 0) && (r.1.2 % 3 == 1) && (r.1.1 / 3 == r.1.2 / 3)

def lowerRow (r : Coupling) : Coupling := ((r.1.1 / 3,r.1.2 / 3),r.2)

def readAnchors (es : List Coupling) : List Coupling := (es.filter anchorMark).map lowerRow

def readCredit (es : List Coupling) : Int := (es.map fun r => if creditMark r then r.2 else 0).sum

def retract (e : Energy) : Energy := (e.1 + readCredit e.2,readAnchors e.2)

def imageCheck (e : Energy) : Bool := expand (retract e) == e

def ImageFeasible : Set Energy := {e | imageCheck e = true ∧ Feasible e}

theorem internal_rows (v : Nat) (w : Int) :
    uniform (copies v) w = [((3*v,3*v+1),w),((3*v,3*v+2),w),((3*v+1,3*v+2),w)] := by
  change [uniformRow w (3*v,3*v+1),uniformRow w (3*v,3*v+2),uniformRow w (3*v+1,3*v+2)] = _
  simp [uniformRow,edge,show 3*v ≤ 3*v+1 by omega,show 3*v ≤ 3*v+2 by omega,
    show 3*v+1 ≤ 3*v+2 by omega]

private theorem copies_map (v : Nat) : copies v = ([0,1,2].map fun i => 3*v+i) := rfl

theorem crossing_rows {u v : Nat} (order : u < v) (w : Int) :
    TwoClasses.crossing (copies u) (copies v) w =
      [0,1,2].flatMap fun i => [0,1,2].map fun j => ((3*u+i,3*v+j),w) := by
  simp only [TwoClasses.crossing,copies_map,List.flatMap_map,List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro i hi
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
  have sorted : 3*u+i ≤ 3*v+j := by omega
  simp [uniformRow,edge,sorted]

@[simp] private theorem mod0 (v : Nat) : (3*v)%3 = 0 := by omega
@[simp] private theorem mod1 (v : Nat) : (3*v+1)%3 = 1 := by omega
@[simp] private theorem mod2 (v : Nat) : (3*v+2)%3 = 2 := by omega
@[simp] private theorem div0 (v : Nat) : (3*v)/3 = v := by omega
@[simp] private theorem div1 (v : Nat) : (3*v+1)/3 = v := by omega
@[simp] private theorem div2 (v : Nat) : (3*v+2)/3 = v := by omega

private theorem anchors_append (as bs : List Coupling) :
    readAnchors (as ++ bs) = readAnchors as ++ readAnchors bs := by
  simp [readAnchors]

private theorem credits_append (as bs : List Coupling) :
    readCredit (as ++ bs) = readCredit as + readCredit bs := by
  simp [readCredit]

private theorem anchors_internal (es : List Coupling) (ns : List Nat) : readAnchors (internal es ns) = [] := by
  induction ns with
  | nil => rfl
  | cons v vs ih =>
    change readAnchors (uniform (copies v) (diagonalWeight es v) ++ internal es vs) = []
    rw [anchors_append,ih,internal_rows]
    simp [readAnchors,anchorMark]

private theorem credits_internal (es : List Coupling) (ns : List Nat) :
    readCredit (internal es ns) = charge es ns := by
  induction ns with
  | nil => rfl
  | cons v vs ih =>
    change readCredit (uniform (copies v) (diagonalWeight es v) ++ internal es vs) = _
    rw [credits_append,ih,internal_rows]
    simp [charge,readCredit,creditMark]

private theorem anchors_across (es : List Coupling) (sorted : ∀ r ∈ es, r.1.1 < r.1.2) :
    readAnchors (across es) = es := by
  induction es with
  | nil => rfl
  | cons r rs ih =>
    have order := sorted r List.mem_cons_self
    change readAnchors (TwoClasses.crossing (copies r.1.1) (copies r.1.2) r.2 ++ across rs) = _
    rw [anchors_append,ih (fun p hp => sorted p (List.mem_cons_of_mem r hp)),
      crossing_rows order]
    simp [readAnchors,anchorMark,lowerRow]

private theorem credits_across (es : List Coupling) (sorted : ∀ r ∈ es, r.1.1 < r.1.2) :
    readCredit (across es) = 0 := by
  induction es with
  | nil => rfl
  | cons r rs ih =>
    have order := sorted r List.mem_cons_self
    change readCredit (TwoClasses.crossing (copies r.1.1) (copies r.1.2) r.2 ++ across rs) = 0
    rw [credits_append,ih (fun p hp => sorted p (List.mem_cons_of_mem r hp)),
      crossing_rows order]
    simp [readCredit,creditMark,order.ne]

theorem retract_core (e : Energy) (canon : Fixed.Canonical e.2) : retract (expandCore e) = e := by
  have sorted : ∀ r ∈ e.2, r.1.1 < r.1.2 := fun r h => (canon.2 r h).1
  simp only [retract,expandCore,anchors_append,credits_append,credits_internal,credits_across _ sorted,
    anchors_internal,anchors_across _ sorted,List.nil_append,add_zero,sub_add_cancel]

theorem retract_expand (e : Energy) : retract (expand e) = Budget.normalize e :=
  retract_core _ (Fixed.normalize_canonical e)

theorem image_check_exact (e : Energy) : imageCheck e = true ↔ ∃ q, expand q = e := by
  constructor
  · intro h
    exact ⟨retract e,beq_iff_eq.mp h⟩
  · rintro ⟨q,rfl⟩
    have canon := Fixed.normalize_canonical q
    have again : Budget.normalize (Budget.normalize q) = Budget.normalize q := Fixed.normalize_id canon
    simp only [imageCheck,retract_expand,beq_iff_eq]
    exact congrArg expandCore again

theorem image_expand_exact (e : Energy) : expand e ∈ ImageFeasible ↔ Feasible e := by
  have guard := (image_check_exact (expand e)).mpr ⟨e,rfl⟩
  exact (and_iff_right guard).trans (expand_exact e)

theorem image_retract_exact {e : Energy} (guard : imageCheck e = true) :
    Feasible e ↔ Feasible (retract e) := by
  have round : expand (retract e) = e := beq_iff_eq.mp guard
  calc
    Feasible e ↔ Feasible (expand (retract e)) := by rw [round]
    _ ↔ Feasible (retract e) := expand_exact _

#print axioms retract_core
#print axioms retract_expand
#print axioms image_check_exact
#print axioms image_expand_exact
#print axioms image_retract_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient.OddTriples
