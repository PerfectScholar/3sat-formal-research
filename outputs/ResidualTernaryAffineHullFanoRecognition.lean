import ResidualTernaryAffineHullFanoThreshold

/-! Recognize all consequences of a selected Fano block by matching its omitted rows. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano)

def unitOptions : List (Literal Nat) := activeNames.flatMap fun v => [(v,false),(v,true)]

private theorem unitOptions_mem {l : Literal Nat} : l ∈ unitOptions ↔ l.1 ∈ activeNames := by
  rcases l with ⟨v,b⟩
  cases b <;> simp [unitOptions,List.mem_flatMap]

def signatures : List (Literal Nat × Form) :=
  unitOptions.map fun l => (l,incident l.1 l.2)

def recognize (todo : Form) : List (Literal Nat) :=
  (signatures.filter fun s => omitted todo == s.2).map Prod.fst

theorem recognize_mem {todo : Form} {l : Literal Nat} :
    l ∈ recognize todo ↔ l.1 ∈ activeNames ∧ omitted todo = incident l.1 l.2 := by
  constructor
  · intro used
    obtain ⟨p,found,same⟩ := List.mem_map.mp used
    obtain ⟨listed,matched⟩ := List.mem_filter.mp found
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp listed
    change k = l at same
    subst k
    exact ⟨unitOptions_mem.mp hk,beq_iff_eq.mp matched⟩
  · rintro ⟨seen,matched⟩
    exact List.mem_map.mpr ⟨(l,incident l.1 l.2),
      List.mem_filter.mpr ⟨List.mem_map_of_mem (unitOptions_mem.mpr seen),beq_iff_eq.mpr matched⟩,rfl⟩

theorem recognize_sound {todo : Form} {l : Literal Nat} (found : l ∈ recognize todo)
    (a : Assignment) (model : todo.eval a = true) : a l.1 = l.2 := by
  obtain ⟨_,same⟩ := recognize_mem.mp found
  apply blockFor_forces l.1 l.2
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  have ⟨inside,excluded⟩ := List.mem_filter.mp used
  apply (CNF.eval_eq_true_iff ..).mp model r
  by_contra missing
  have off : r ∈ incident l.1 l.2 := same ▸ omitted_mem.mpr ⟨inside,missing⟩
  have cannotContain : (l.1,!l.2) ∉ r := by simpa using excluded
  exact cannotContain (incident_mem.mp off).2

theorem recognize_affine_exact {todo : Form} (subset : todo ⊆ fano) (size : todo.length ≤ 11)
    (e : Eqn) :
    (∀ a : Assignment, todo.eval a = true → e.Holds a) ↔
      ∀ a : Assignment, (∀ l ∈ recognize todo, a l.1 = l.2) → e.Holds a := by
  constructor
  · intro implies a units
    by_cases plain : ∀ t : Assignment, e.Holds t
    · exact plain a
    obtain ⟨_,v,hv,scope,omissions⟩ := classification subset size implies plain
    have first : (v,e.rhs) ∈ recognize todo := recognize_mem.mpr ⟨hv,omissions⟩
    have value := units (v,e.rhs) first
    apply (reducedEquation_exact e a).mp
    change ((reducedEquation e).vars.map a).sum = e.rhs
    simpa only [scope,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] using value
  · intro implies a model
    exact implies a (fun _ found => recognize_sound found a model)

theorem omitted_blockFor (v : Nat) (b : Bool) : omitted (blockFor v b) = incident v b := by
  unfold omitted incident
  apply List.filter_congr
  intro r hr
  apply Bool.eq_iff_iff.mpr
  simp [blockFor,hr]

theorem recognition_sharp {v : Nat} (active : v ∈ activeNames) (b : Bool) :
    (v,b) ∈ recognize (blockFor v b) :=
  recognize_mem.mpr ⟨active,omitted_blockFor v b⟩

def fits (todo : Form) : Bool := decide (todo.length ≤ 11) && todo.all (fano.contains ·)

def recognizeChecked (todo : Form) : Option (List (Literal Nat)) :=
  if fits todo then some (recognize todo) else none

theorem fits_exact (todo : Form) : fits todo = true ↔ todo.length ≤ 11 ∧ todo ⊆ fano := by
  rw [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  exact ⟨fun ⟨size,src⟩ => ⟨size,fun _ h => List.contains_iff_mem.mp (src _ h)⟩,
    fun ⟨size,src⟩ => ⟨size,fun _ h => List.contains_iff_mem.mpr (src h)⟩⟩

theorem recognizeChecked_exact {todo : Form} {units : List (Literal Nat)}
    (hit : recognizeChecked todo = some units) (e : Eqn) :
    (∀ a : Assignment, todo.eval a = true → e.Holds a) ↔
      ∀ a : Assignment, (∀ l ∈ units, a l.1 = l.2) → e.Holds a := by
  cases accept : fits todo
  · simp [recognizeChecked,accept] at hit
  have rows : recognize todo = units := by simpa [recognizeChecked,accept] using hit
  obtain ⟨size,subset⟩ := (fits_exact _).mp accept
  rw [← rows]
  exact recognize_affine_exact subset size e

open Turing.MultiTapeTM ComputableInPolyTime

private abbrev F := encCNF
private abbrev C := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev S := encPair L F

private theorem omitted_poly : ComputableInPolyTime omitted F F :=
  filterWithInput (test := fun (todo : Form) r => !(todo.contains r)) (const fano)
    (bool_not.comp (contains (fst F C) (snd F C)))

theorem recognize_poly : ComputableInPolyTime recognize F (encList L) := by
  let test := beq (omitted_poly.comp (fst F S)) (snd F S).snd'
  let keep := filterWithInput (test := fun (todo : Form) s => omitted todo == s.2)
    (const (encOut := encList S) signatures) test
  exact (map (fst L F)).comp keep

theorem recognizeChecked_poly : ComputableInPolyTime recognizeChecked F (encOption (encList L)) := by
  let size := unary_le' (length_list C) (const 11)
  let source := allWithInput (test := fun (_ : Form) r => fano.contains r) id'
    (contains (const (encOut := F) fano) (snd F C))
  exact (bool_and' size source).ite ((optionSome (encList L)).comp recognize_poly) (const none)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits.HomogeneousHull.Saturation.FanoClauseBlocks
