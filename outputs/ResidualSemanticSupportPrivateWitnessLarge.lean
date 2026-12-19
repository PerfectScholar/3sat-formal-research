import ResidualSemanticSupportPrivateWitnessPhasesNative
import ResidualHornOrientationNative
import ResidualBinaryFrameParity

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Names localRows outsideRows mem_outside)
open PhaseJoin.Cofactor.HornBlock.Orientation (checks checks_width checks_exact Renamable)
open PairProjectionSupport (masks masks_capture)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500

def orient (f : CNF Nat) : Option Names :=
  let obligations := checks f
  let candidate := BinaryFrameMonomials.center obligations
  if obligations.eval candidate.contains then some candidate else none

theorem orient_complete (f : CNF Nat) : (orient f).isSome = true ↔ Renamable f := by
  unfold orient
  have character : (checks f).eval (BinaryFrameMonomials.center (checks f)).contains = true ↔ Renamable f := by
    constructor
    · intro good
      exact ⟨_,(checks_exact ..).mp good⟩
    · rintro ⟨a,horn⟩
      rw [BinaryFrameMonomials.center_reads]
      exact TwoSAT.eval_assignment_of_satisfiable (checks_width f) ⟨a,(checks_exact ..).mpr horn⟩
  dsimp only
  split <;> rename_i h
  · exact ⟨fun _ => character.mp h,fun _ => rfl⟩
  · exact ⟨fun no => Bool.noConfusion no,fun yes => (h (character.mpr yes)).elim⟩

theorem orient_sound {f : CNF Nat} {mask : Names} (hit : orient f = some mask) :
    (PolarityChange.formula mask.contains f).IsHorn := by
  unfold orient at hit
  dsimp only at hit
  split at hit
  · rename_i yes
    cases Option.some.inj hit
    exact (checks_exact ..).mp yes
  · contradiction

def paint (mask : Names) (g : CNF Nat) : CNF Nat := PolarityChange.formula mask.contains g

def maskWord (mask : Names) (g : CNF Nat) : Names :=
  let colored := paint mask g
  let truths := HornSAT.forced colored (colored.numVars + 1)
  g.distinctVars.filter (PolarityChange.assignment mask.contains truths.contains)

def hornPick (mask : Names) (g : CNF Nat) : Option Names :=
  let word := maskWord mask g
  if g.eval word.contains then some word else none

def binaryPick (g : CNF Nat) : Option Names :=
  let word := BinaryFrameMonomials.center g
  if g.eval word.contains then some word else none

def binary (g : CNF Nat) : Bool := g.all (fun r => decide (r.length ≤ 2))

theorem binary_width {g : CNF Nat} (ok : binary g = true) : ∀ r ∈ g,r.length ≤ 2 :=
  fun r hr => of_decide_eq_true (List.all_eq_true.mp ok r hr)

def Correct (g : CNF Nat) : Option Names → Prop
  | none => ¬ g.Satisfiable
  | some word => g.eval word.contains = true

theorem correct_iff_sat {g : CNF Nat} {w : Option Names} (ok : Correct g w) :
    w.isSome = true ↔ g.Satisfiable := by
  cases w with
  | none => simp [Correct] at ok; simp [ok]
  | some m => exact ⟨fun _ => ⟨m.contains,ok⟩,fun _ => rfl⟩

theorem horn_pick_correct {g : CNF Nat} {mask : Names}
    (safe : (paint mask g).IsHorn) : Correct g (hornPick mask g) := by
  unfold hornPick
  dsimp only
  split
  · exact ‹g.eval (maskWord mask g).contains = true›
  · rename_i no
    intro sat
    have oriented := HornSAT.eval_assignment_of_satisfiable safe ((PolarityChange.formula_sat ..).mpr sat)
    change (PolarityChange.formula mask.contains g).eval (HornSAT.assignment (paint mask g)) = true at oriented
    rw [PolarityChange.formula_eval] at oriented
    have agree : g.eval (maskWord mask g).contains = g.eval
        (PolarityChange.assignment mask.contains (HornSAT.assignment (paint mask g))) := by
      apply CNF.eval_congr
      intro v hv
      apply Bool.eq_iff_iff.mpr
      simp [maskWord,CNF.mem_distinctVars.mpr hv]
      rfl
    exact no (agree.trans oriented)

theorem binary_pick_correct {g : CNF Nat} (safe : binary g = true) : Correct g (binaryPick g) := by
  unfold binaryPick
  dsimp only
  split
  · exact ‹g.eval (BinaryFrameMonomials.center g).contains = true›
  · rename_i no
    intro sat
    apply no
    rw [BinaryFrameMonomials.center_reads]
    exact TwoSAT.eval_assignment_of_satisfiable (binary_width safe) sat

private theorem bounded_pick_correct {k : Nat} {g : CNF Nat} (cap : g.distinctVars.length ≤ k) :
    Correct g (pick k g) := by
  cases h : pick k g with
  | none =>
    intro sat
    have yes := (pick_complete cap).mpr sat
    simp [h] at yes
  | some word => exact pick_sound h

def localQuery (k : Nat) (g : CNF Nat) : Option (Option Names) :=
  if binary g then some (binaryPick g)
  else match orient g with
  | some mask => some (hornPick mask g)
  | none => if g.distinctVars.length ≤ k then some (pick k g) else none

theorem local_query_correct {k : Nat} {g : CNF Nat} {w : Option Names}
    (h : localQuery k g = some w) : Correct g w := by
  by_cases small : binary g = true
  · have same : binaryPick g = w := by simpa [localQuery,small] using h
    exact same ▸ binary_pick_correct small
  · cases ren : orient g with
    | some mask =>
      have same : hornPick mask g = w := by simpa [localQuery,small,ren] using h
      exact same ▸ horn_pick_correct (orient_sound ren)
    | none =>
      by_cases few : g.distinctVars.length ≤ k
      · have same : pick k g = w := by simpa [localQuery,small,ren,few] using h
        exact same ▸ bounded_pick_correct few
      · simp [localQuery,small,ren,few] at h

def dispatch (k : Nat) (shared : Option Names) (g : CNF Nat) : Option (Option Names) :=
  match shared with
  | some mask => some (hornPick mask g)
  | none => localQuery k g

def save (k : Nat) (shared : Option Names) (fs : List (CNF Nat)) : Cache :=
  fs.flatMap (fun f => ((dispatch k shared f).map (fun word => (f,word))).toList)

theorem save_keys (k : Nat) (shared : Option Names) (fs : List (CNF Nat)) :
    (save k shared fs).map Prod.fst = fs.filter (fun f => (dispatch k shared f).isSome) := by
  induction fs with
  | nil => rfl
  | cons g tail ih =>
    have unfoldSave : save k shared (g::tail) =
        ((dispatch k shared g).map (fun word => (g,word))).toList ++ save k shared tail := rfl
    rw [unfoldSave,List.map_append,ih]
    cases hit : dispatch k shared g <;> simp [hit]

def make (k : Nat) (req : TableInput) : Option Profile :=
  let fs := keys req
  let kept := save k (orient fs.flatten) fs
  if kept.length = fs.length then some (req,kept) else none

theorem make_input {k : Nat} {req : TableInput} {p : Profile} (hit : make k req = some p) : p.1 = req := by
  unfold make at hit
  dsimp only at hit
  split at hit
  · cases Option.some.inj hit; rfl
  · contradiction

private theorem save_sound {k : Nat} {fs : List (CNF Nat)} {g : CNF Nat} {w : Option Names}
    (used : (g,w) ∈ save k (orient fs.flatten) fs) : Correct g w := by
  obtain ⟨f,hf,selected⟩ := List.mem_flatMap.mp used
  cases h : dispatch k (orient fs.flatten) f with
  | none => simp [h] at selected
  | some model =>
    have equal : g = f ∧ w = model := by simpa [h] using selected
    rcases equal with ⟨rfl,rfl⟩
    cases oriented : orient fs.flatten with
    | none => exact local_query_correct (by simpa [dispatch,oriented] using h)
    | some m =>
      have horn := orient_sound oriented
      have hornForKey : (PolarityChange.formula m.contains g).IsHorn := by
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        exact horn _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨g,hf,hs⟩))
      have eq : hornPick m g = w := by simpa [dispatch,oriented] using h
      exact eq ▸ horn_pick_correct hornForKey

theorem make_lookup {k : Nat} {req : TableInput} {p : Profile}
    (hit : make k req = some p) {g : CNF Nat} (key : g ∈ keys req) :
    Correct g (lookup p.2 g) := by
  let fs := keys req
  let shared := orient fs.flatten
  let kept := save k shared fs
  change (if kept.length = fs.length then some (req,kept) else none) = some p at hit
  split at hit
  · rename_i full
    cases Option.some.inj hit
    have equal : (kept.map Prod.fst) = fs := by
      rw [save_keys]
      apply List.filter_sublist.eq_of_length
      rw [← save_keys,List.length_map,full]
    have occurs : g ∈ kept.map Prod.fst := equal.symm ▸ key
    unfold lookup
    cases cached : kept.find? (fun r => r.1 == g) with
    | none =>
      obtain ⟨r,hr,eq⟩ := List.mem_map.mp occurs
      have impossible := List.find?_eq_none.mp cached r hr
      simp [eq] at impossible
    | some r =>
      have same := beq_iff_eq.mp (List.find?_some (p := fun (r : Key × Option Names) => r.1 == g) cached)
      obtain ⟨j,w⟩ := r
      change j = g at same
      subst j
      exact save_sound (List.mem_of_find?_eq_some cached)
  · contradiction

theorem common_orientation_success {k : Nat} {req : TableInput} {mask : Names}
    (known : orient (keys req).flatten = some mask) : (make k req).isSome = true := by
  unfold make
  dsimp only
  have full : (save k (orient (keys req).flatten) (keys req)).length = (keys req).length := by
    rw [← List.length_map (f := Prod.fst),save_keys]
    simp [dispatch,known]
  simp [full]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Large
