import ResidualImplicationSyndromeScaffoldCounting

/-! Replace an exact-one row by the vertex rows of a seven-vertex matching cell.
The Boolean port relation survives, while the modular ports become independent. -/
namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell

open Cslib.Logic.PL
open Barrier (Triple render)
open ModThreeDense (F)

set_option maxHeartbeats 5600000
set_option maxRecDepth 18000

def Holds (x y z : F) (e : Fin 9 → F) : Prop :=
  e 0 + e 1 + e 2 = 1 ∧
  x + e 0 + e 3 = 1 ∧ y + e 1 + e 4 = 1 ∧ z + e 2 + e 5 = 1 ∧
  e 3 + e 6 + e 8 = 1 ∧ e 4 + e 6 + e 7 = 1 ∧ e 5 + e 7 + e 8 = 1

private theorem finite_boolean_sound : ∀ x y z a b c d e f g h i : Bool,
    fromBool a + fromBool b + fromBool c = 1 ∧
    fromBool x + fromBool a + fromBool d = 1 ∧
    fromBool y + fromBool b + fromBool e = 1 ∧
    fromBool z + fromBool c + fromBool f = 1 ∧
    fromBool d + fromBool g + fromBool i = 1 ∧
    fromBool e + fromBool g + fromBool h = 1 ∧
    fromBool f + fromBool h + fromBool i = 1 →
      fromBool x + fromBool y + fromBool z = 1 := by decide +kernel

theorem boolean_sound {x y z : Bool} {e : Fin 9 → Bool}
    (h : Holds (fromBool x) (fromBool y) (fromBool z) (fromBool ∘ e)) :
    fromBool x + fromBool y + fromBool z = 1 :=
  finite_boolean_sound x y z (e 0) (e 1) (e 2) (e 3) (e 4) (e 5) (e 6) (e 7) (e 8) h

def matching (x y : Bool) (i : Fin 9) : Bool :=
  if x then i == 1 || i == 5 || i == 6
  else if y then i == 2 || i == 3 || i == 7
  else i == 0 || i == 4 || i == 8

theorem matching_valid (x y z : Bool) :
    fromBool x + fromBool y + fromBool z = 1 →
      Holds (fromBool x) (fromBool y) (fromBool z) (fromBool ∘ matching x y) := by
  unfold Holds
  cases x <;> cases y <;> cases z <;> decide +kernel

/-- Every port triple is possible over F₃. The two center-edge values are free. -/
def localValues (x y z p q : F) (i : Fin 9) : F :=
  ![p,q,1-p-q,1-x-p,1-y-q,p+q-z,1-x-y+z+p+q,x-y-z-1-p,y-x-z-1-q] i

theorem localValues_valid (x y z p q : F) : Holds x y z (localValues x y z p q) := by
  have three : (3 : F) = 0 := by decide +kernel
  unfold Holds
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> simp [localValues]
  · ring
  · linear_combination -x * three
  · linear_combination -y * three
  · linear_combination -(z+1) * three

theorem local_single_free (x y z : F) (i : Fin 9) (d : F) :
    ∃ p q,localValues x y z p q i = d := by
  fin_cases i
  · exact ⟨d,0,rfl⟩
  · exact ⟨0,d,rfl⟩
  · exact ⟨1-d,0,by simp [localValues]⟩
  · exact ⟨1-x-d,0,by simp [localValues]⟩
  · exact ⟨0,1-y-d,by simp [localValues]⟩
  · exact ⟨d+z,0,by simp [localValues]⟩
  · exact ⟨d-(1-x-y+z),0,by simp [localValues]⟩
  · exact ⟨x-y-z-1-d,0,by simp [localValues]⟩
  · exact ⟨0,y-x-z-1-d,by simp [localValues]⟩

def privateCoefficients (a b c d e f g : F) : List F :=
  [a+b,a+c,a+d,b+e,c+f,d+g,e+f,f+g,e+g]

def nonzeroCount (word : List F) : Nat := (word.filter (· != 0)).length

/-- A nonzero cell combination exposes at least two private edges. A combination
on at most three names uses at most one vertex row, so its homogeneous case is zero. -/
theorem rowCombination_stable : ∀ a b c d e f g : F,
    let privateWord := privateCoefficients a b c d e f g
    let rows := [a,b,c,d,e,f,g]
    let zero := rows.all (· == 0) = true
    (nonzeroCount privateWord < 2 → zero) ∧
    (nonzeroCount (privateWord ++ [b,c,d]) ≤ 3 → nonzeroCount rows ≤ 1) ∧
    (nonzeroCount (privateWord ++ [b,c,d]) ≤ 3 →
      a+b+c+d+e+f+g = 0 → zero) := by decide +kernel

abbrev Label := Nat ⊕ (Nat × Fin 9)

def port (v : Nat) : Nat := 2*v

def edge (i : Nat) (j : Fin 9) : Nat := 18*i+2*j.val+1

def name : Label → Nat
  | .inl v => port v
  | .inr (i,j) => edge i j

theorem name_injective : Function.Injective name := by
  intro p q h
  rcases p with u | ⟨i,j⟩ <;> rcases q with v | ⟨k,l⟩
  · change 2*u = 2*v at h
    congr 1
    omega
  · change 2*u = 18*k+2*l.val+1 at h
    omega
  · change 18*i+2*j.val+1 = 2*v at h
    omega
  · change 18*i+2*j.val+1 = 18*k+2*l.val+1 at h
    have hj := j.isLt
    have hl := l.isLt
    have idx : i = k := by omega
    subst k
    have same : j = l := Fin.ext (by omega)
    simp [same]

def cell (t : Triple) (i : Nat) : List Triple :=
  let e := edge i
  [(e 0,e 1,e 2),(port t.1,e 0,e 3),(port t.2.1,e 1,e 4),(port t.2.2,e 2,e 5),
    (e 3,e 6,e 8),(e 4,e 6,e 7),(e 5,e 7,e 8)]

def expand (ts : List Triple) : List Triple := ts.zipIdx.flatMap fun p => cell p.1 p.2

theorem models_cell (t : Triple) (i : Nat) (a : Nat → F) :
    Models (cell t i) a ↔ Holds (a (port t.1)) (a (port t.2.1)) (a (port t.2.2)) (a ∘ edge i) := by
  simp [Models,cell,sumAt,Holds]

theorem models_expand (ts : List Triple) (a : Nat → F) :
    Models (expand ts) a ↔ ∀ t i, (t,i) ∈ ts.zipIdx → Models (cell t i) a := by
  simp only [Models,expand,List.forall_mem_flatMap,Prod.forall]

theorem indexed_value {ts : List Triple} {t : Triple} {i : Nat} (hi : (t,i) ∈ ts.zipIdx) :
    ts[i]?.getD (0,0,0) = t := by rw [List.mk_mem_zipIdx_iff_getElem?.mp hi]; rfl

theorem modular_model (ts : List Triple) (ports : Nat → F) (p q : Nat → F) :
    ∃ a,Models (expand ts) a ∧ (∀ v,a (port v) = ports v) ∧
      ∀ t i, (t,i) ∈ ts.zipIdx → ∀ j, a (edge i j) =
        localValues (ports t.1) (ports t.2.1) (ports t.2.2) (p i) (q i) j := by
  classical
  let values : Label → F := fun v => match v with
    | .inl x => ports x
    | .inr (i,j) =>
      let t := ts[i]?.getD (0,0,0)
      localValues (ports t.1) (ports t.2.1) (ports t.2.2) (p i) (q i) j
  let a := Function.extend name values (fun _ => 0)
  have eval (k : Label) : a (name k) = values k := name_injective.extend_apply _ _ k
  have portsExact (x : Nat) : a (port x) = ports x := eval (.inl x)
  have edgesExact (t : Triple) (i : Nat) (hi : (t,i) ∈ ts.zipIdx) (j : Fin 9) :
      a (edge i j) = localValues (ports t.1) (ports t.2.1) (ports t.2.2) (p i) (q i) j := by
    exact (eval (.inr (i,j))).trans (by simp [values,indexed_value hi])
  refine ⟨a,(models_expand ts a).mpr ?_,portsExact,edgesExact⟩
  intro t i hi
  apply (models_cell t i a).mpr
  rw [portsExact,portsExact,portsExact]
  have edgesFun : a ∘ edge i =
      localValues (ports t.1) (ports t.2.1) (ports t.2.2) (p i) (q i) := funext (edgesExact t i hi)
  exact edgesFun ▸ localValues_valid (ports t.1) (ports t.2.1) (ports t.2.2) (p i) (q i)

theorem expand_compatible (ts : List Triple) : compatible (expand ts) = true := by
  obtain ⟨a,ha,_⟩ := modular_model ts (fun _ => 0) (fun _ => 0) (fun _ => 0)
  exact (compatible_exact _).mpr ⟨a,ha⟩

theorem expand_distinct (ts : List Triple) : Barrier.Distinct (expand ts) := by
  intro w used
  obtain ⟨⟨t,i⟩,_,inside⟩ := List.mem_flatMap.mp used
  simp only [cell,List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Barrier.names,edge,port] <;> omega

theorem expand_exact (ts : List Triple) : (render (expand ts)).Satisfiable ↔ (render ts).Satisfiable := by
  constructor
  · rintro ⟨a,model⟩
    have pieces := (models_expand _ _).mp ((boolean_exact _ _).mp model)
    refine ⟨a ∘ port,(boolean_exact _ _).mpr ?_⟩
    intro t ht
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ht
    have localFit := (models_cell t i (fromBool ∘ a)).mp
      (pieces t i (List.mk_mem_zipIdx_iff_getElem?.mpr hi))
    exact boolean_sound (e := a ∘ edge i) localFit
  · rintro ⟨a,model⟩
    let source : Label → Bool := fun label => match label with
      | .inl v => a v
      | .inr (i,j) =>
        let t := ts[i]?.getD (0,0,0)
        matching (a t.1) (a t.2.1) j
    let b := Function.extend name source (fun _ => false)
    have atName (label : Label) : b (name label) = source label := name_injective.extend_apply _ _ label
    have atPort (v : Nat) : b (port v) = a v := atName (.inl v)
    refine ⟨b,(boolean_exact _ _).mpr ((models_expand _ _).mpr ?_)⟩
    intro t i hi
    have present : t ∈ ts := List.mem_iff_getElem?.mpr ⟨i,List.mk_mem_zipIdx_iff_getElem?.mp hi⟩
    have h := (boolean_exact ts a).mp model t present
    have eAt (j : Fin 9) : (fromBool ∘ b ∘ edge i) j = (fromBool ∘ matching (a t.1) (a t.2.1)) j := by
      have eq := atName (.inr (i,j))
      change b (edge i j) = _ at eq
      simp [Function.comp_apply,eq,source,indexed_value hi]
    apply (models_cell _ _ _).mpr
    have edgesFun := funext eAt
    simpa only [Function.comp_apply,atPort,show (fromBool ∘ b) ∘ edge i =
      fromBool ∘ matching (a t.1) (a t.2.1) from edgesFun] using
      matching_valid (a t.1) (a t.2.1) (a t.2.2) h

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.TriangleCell
