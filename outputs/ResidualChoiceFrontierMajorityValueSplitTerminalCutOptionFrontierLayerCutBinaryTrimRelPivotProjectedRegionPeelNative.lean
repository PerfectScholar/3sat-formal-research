import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRegionPeelCoverage
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRunNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel

open SignedSharing (Form encForm encTriple)
open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Ports (Ends Names)

set_option maxHeartbeats 1800000

private abbrev N := encNat
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev Q := encQuery
private abbrev F := encForm
private abbrev C := encCNF
private abbrev V := encList N
private abbrev S := encPair C F
private abbrev H := encPair S V
private abbrev P := encPair S E
private abbrev O := encOption V
private abbrev U := encList O

theorem boardClear_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => boardClear p.1 p.2) (encPair C V) B := by
  let x := fst (encPair C V) N
  let used := (CNF.computableInPolyTime_distinctVars N).comp (fst C V)
  exact allWithInput (test := fun (p : CNF Nat × Names) v => !p.2.contains v) used
    (bool_not.comp (contains x.snd' (snd (encPair C V) N)))

theorem portPairs_poly : ComputableInPolyTime portPairs V (encList E) := by
  let head := fst (encPair V N) N
  let tail := snd (encPair V N) N
  have rest := mapWithInput (f := fun (p : Names × Nat) b => (p.2,b)) (fst V N) (head.snd'.prod tail)
  exact flatMapWithInput (f := fun (xs : Names) a => xs.map (a,·)) id' rest

private theorem qualifies_poly (limit : Nat) :
    ComputableInPolyTime (fun p : (State × Ends) × Names => qualifies limit p.1.1 p.1.2 p.2)
      (encPair P V) B := by
  let input := fst P V
  let state := input.fst'
  let ports := input.snd'
  let inside := snd P V
  let clear := boardClear_poly.comp (state.fst'.prod inside)
  let test := (Ports.BoundedPhase.inspect_poly limit).comp (((state.snd'.prod ports).prod ports).prod inside)
  exact bool_and' clear (beq test (const (some true)))

theorem pairScope_poly (limit : Nat) :
    ComputableInPolyTime (fun p : State × Ends => pairScope limit p.1 p.2) P O := by
  let data := fst S E
  let pair := data.snd'.prod (snd S E)
  let scopes := Ports.parts_poly.comp pair
  exact findWithInput (test := fun (p : State × Ends) inside => qualifies limit p.1 p.2 inside)
    scopes (qualifies_poly limit)

theorem pick_poly (limit : Nat) : ComputableInPolyTime (pick limit) H O := by
  let menu := portPairs_poly.comp (snd S V)
  let result := (pairScope_poly limit).comp ((fst H E).fst'.prod (snd H E))
  let all := mapWithInput (f := fun (j : Job) p => pairScope limit j.1 p) menu result
  let active := findWithInput (test := fun (_ : List (Option Names)) v => v.isSome)
    (id' (encIn := U)) (optionIsSome (snd U O))
  let first := optionElimWithInput (body := fun (_ : List (Option Names)) p => p)
    active (const none) (snd U O)
  have same (xs : List Ends) (visit : Ends → Option Names) :
      ((xs.map visit).find? Option.isSome).elim none id = xs.findSome? visit := by
    induction xs with
    | nil => rfl
    | cons p rest ih =>
      cases h : visit p with
      | none => simpa [h] using ih
      | some region => simp [h]
  exact (first.comp all).of_enc_eq (fun j => congrArg O (same _ _).symm)

theorem tick_poly (limit : Nat) : ComputableInPolyTime (tick limit) H H := by
  let job := fst H V
  let inside := snd H V
  let state := job.fst'
  let preserve := Ports.exterior_poly.comp (state.snd'.prod inside)
  let change := (state.fst'.prod preserve).prod job.snd'
  have run := optionElimWithInput (body := fun (j : Job) inside => (eraseScope j.1 inside,j.2))
    (pick_poly limit) id' change
  exact run.of_enc_eq (fun j => by cases h : pick limit j <;> simp [tick,h])

theorem tick_bits (limit : Nat) (j : Job) : (H (tick limit j)).length ≤ (H j).length := by
  have sameBoard := tick_frame limit j
  have smaller := length_encList_sublist encTriple (tick_rows limit j)
  have sameBook : (tick limit j).2 = j.2 := rfl
  simp only [H,S,length_encPair,sameBoard,sameBook]
  change (F (tick limit j).1.2).length ≤ (F j.1.2).length at smaller
  omega

theorem core_poly (limit : Nat) : ComputableInPolyTime (core limit) S S := by
  let length := (length_list encTriple).comp (snd C F)
  have run := iterate_of_bounded_growth length (id'.prod Projected.keys_poly) (tick_poly limit)
    (growth := 0) (fun j => by simpa only [Nat.add_zero] using tick_bits limit j)
  exact run.fst'

def normalize (limit : Nat) (q : Query) : State := core limit (Projected.normalize q).1

def solve (limit cap : Nat) (q : Query) : Option Bool :=
  let s := normalize limit q
  if s.2.isEmpty then some (TwoSAT.solve s.1) else Projected.solve cap q

attribute [local irreducible] core Projected.normalize Projected.solve

theorem normalize_exact (limit : Nat) (q : Query) :
    Sat (normalize limit q) ↔ Pinned q :=
  (core_sat limit _).trans ((core_sat' q).trans (initial_sat q))
where
  core_sat' (q : Query) : Sat (Projected.normalize q).1 ↔ Sat (initial q) := by
    unfold Projected.normalize
    exact Projected.core_sat (initial_width q)

theorem solve_sound {limit cap : Nat} {q : Query} {b : Bool} (answer : solve limit cap q = some b) :
    b = true ↔ Pinned q := by
  cases h : (normalize limit q).2 with
  | nil =>
    have width : ∀ c ∈ (normalize limit q).1,List.length c ≤ 2 := by
      unfold normalize
      rw [core_frame,Projected.normalize]
      exact core_width (initial_width q)
    have hit : TwoSAT.solve (normalize limit q).1 = b := by simpa [solve,h] using answer
    rw [←hit,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right width]
    have same : (normalize limit q).1.Satisfiable ↔ Sat (normalize limit q) := by
      simp [CNF.Satisfiable,Sat,Model,SignedSharing.Source,h]
    exact same.trans (normalize_exact limit q)
  | cons r tail => exact Projected.solve_sound (by simpa [solve,h] using answer)

theorem solve_retains {limit cap : Nat} {q : Query} {b : Bool} (old : Projected.solve cap q = some b) :
    solve limit cap q = some b := by
  cases h : (normalize limit q).2 with
  | nil =>
    have yes : solve limit cap q = some (TwoSAT.solve (normalize limit q).1) := by simp [solve,h]
    have same := Bool.eq_iff_iff.mpr ((solve_sound yes).trans (Projected.solve_sound old).symm)
    simpa only [same] using yes
  | cons r tail => simpa [solve,h] using old

theorem normalize_poly (limit : Nat) : ComputableInPolyTime (normalize limit) Q S :=
  (core_poly limit).comp Projected.normalize_poly.fst'

theorem solve_poly (limit cap : Nat) : ComputableInPolyTime (solve limit cap) Q (encOption B) := by
  let s := normalize_poly limit
  let empty := (listIsEmpty' encTriple).comp s.snd'
  let finish := (optionSome B).comp (TwoSAT.computableInPolyTime_solve.comp s.fst')
  exact empty.ite finish (Projected.solve_poly cap)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.RegionPeel
