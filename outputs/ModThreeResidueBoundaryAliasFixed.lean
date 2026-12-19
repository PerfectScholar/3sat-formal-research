import ModThreeResidueBoundaryAliasSolveNative

/-! Repeat public-coordinate contraction to a genuine fixed point.
Every changing round removes a name and cannot reintroduce it. -/
namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Fixed

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ColourApexFold.PaletteBoundary.SharedWitness.GatePhase

set_option maxHeartbeats 4100000
set_option maxRecDepth 20500

def budget (cs : List Cell) : Nat := (labels cs).dedup.length

def productive (cs : List Cell) : Bool :=
  cs.any fun c => !(c.x == c.y && c.x == c.z) && cs.any (matched c)

theorem normalized_labels (cs : List Cell) :
    labels (normalize cs) = (labels cs).map (fun i => root (frame cs,i)) := by
  unfold labels normalize
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro c _
  rfl

theorem normalized_length (cs : List Cell) : (normalize cs).length = cs.length :=
  List.length_map _

theorem root_live {cs : List Cell} {i : Nat} (used : i ∈ labels cs) :
    root (frame cs,i) ∈ labels cs := by
  change ((labels cs).find? (fun y => Backbone.related (frame cs).1 i (y,true))).getD i ∈ labels cs
  cases h : (labels cs).find? (fun y => Backbone.related (frame cs).1 i (y,true)) with
  | none => exact used
  | some y => exact List.mem_of_find?_eq_some h

theorem root_idempotent {cs : List Cell} {i : Nat} (used : i ∈ labels cs) :
    root (frame cs,root (frame cs,i)) = root (frame cs,i) :=
  root_same (root_live used) (fun _ model => root_semantics model i)

theorem normalized_support (cs : List Cell) : labels (normalize cs) ⊆ labels cs := by
  intro i hit
  rw [normalized_labels] at hit
  obtain ⟨j,used,rfl⟩ := List.mem_map.mp hit
  exact root_live used

private theorem normalize_of_fixed_roots {cs : List Cell}
    (h : ∀ i ∈ labels cs,root (frame cs,i) = i) : normalize cs = cs := by
  unfold normalize
  have same : cs.map (remap (frame cs)) = cs.map id := by
    apply List.map_congr_left
    intro c hc
    have port (i : Nat) (used : i ∈ ports c) : root (frame cs,i) = i :=
      h i (List.mem_flatMap.mpr ⟨c,hc,used⟩)
    cases c with
    | mk x y z p =>
      have xEq := port x (by simp [ports])
      have yEq := port y (by simp [ports])
      have zEq := port z (by simp [ports])
      change (⟨root (frame cs,x),root (frame cs,y),root (frame cs,z),p⟩ : Cell) = ⟨x,y,z,p⟩
      rw [xEq,yEq,zEq]
  simpa using same

theorem budget_card (cs : List Cell) : budget cs = (labels cs).toFinset.card := by
  unfold budget
  rw [← List.toFinset_card_of_nodup (List.nodup_dedup (labels cs)),List.toFinset_dedup]

theorem budget_drops {cs : List Cell} (change : normalize cs ≠ cs) :
    budget (normalize cs) < budget cs := by
  have moved : ∃ i ∈ labels cs,root (frame cs,i) ≠ i := by
    by_contra! no
    exact change (normalize_of_fixed_roots no)
  obtain ⟨i,used,ne⟩ := moved
  have lost : i ∉ labels (normalize cs) := by
    rw [normalized_labels]
    intro back
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp back
    exact ne (eq ▸ root_idempotent hj)
  have sub : (labels (normalize cs)).toFinset ⊆ (labels cs).toFinset := by
    intro v hv
    exact List.mem_toFinset.mpr (normalized_support cs (List.mem_toFinset.mp hv))
  rw [budget_card,budget_card]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset sub).mpr
    ⟨i,List.mem_toFinset.mpr used,fun h => lost (List.mem_toFinset.mp h)⟩)

theorem stable_exact (cs : List Cell) :
    normalize cs = cs ↔
      ∀ c ∈ cs,∀ d ∈ cs,matched c d = true → c.x = c.y ∧ c.x = c.z := by
  constructor
  · intro fix c hc d hd pair
    have same : cs.map (remap (frame cs)) = cs.map id := by simpa [normalize] using fix
    have keep : remap (frame cs) c = c := (List.map_inj_left.mp same) c hc
    simpa only [keep] using matched_contracted hc hd pair
  · intro check
    have anyModel (a : Nat → Bool) : (core cs).eval a = true := by
      apply (CNF.eval_flatMap_eq_true_iff _ _ _).mpr
      intro c hc
      by_cases seen : cs.any (matched c) = true
      · obtain ⟨d,hd,hit⟩ := List.any_eq_true.mp seen
        obtain ⟨xy,xz⟩ := check c hc d hd hit
        simp [ties,seen,link_exact,xy,xy.symm.trans xz]
      · simp [ties,seen]
    apply normalize_of_fixed_roots
    intro i _
    let a (j : Nat) := j == i
    have x := root_semantics (anyModel a) i
    simpa [a] using x

theorem productive_exact (cs : List Cell) : productive cs = false ↔ normalize cs = cs := by
  rw [stable_exact]
  constructor
  · intro off c hc d hd pair
    by_contra h
    have disagree : !(c.x == c.y && c.x == c.z) = true := by
      by_cases xy : c.x = c.y
      · have yz : c.y ≠ c.z := fun eq => h ⟨xy,xy.trans eq⟩
        simp [xy,yz]
      · simp [xy]
    have yes := List.any_eq_true.mpr ⟨d,hd,pair⟩
    have on : productive cs = true :=
      List.any_eq_true.mpr ⟨c,hc,Bool.and_eq_true_iff.mpr ⟨disagree,yes⟩⟩
    exact Bool.noConfusion (off.symm.trans on)
  · intro closed
    cases got : productive cs
    · rfl
    · obtain ⟨c,hc,both⟩ := List.any_eq_true.mp got
      obtain ⟨difference,paired⟩ := Bool.and_eq_true_iff.mp both
      obtain ⟨d,hd,pair⟩ := List.any_eq_true.mp paired
      obtain ⟨xy,xz⟩ := closed c hc d hd pair
      simp [xy,xy.symm.trans xz] at difference

private theorem repeat_fixed {cs : List Cell} (fix : normalize cs = cs) (k : Nat) :
    normalize^[k] cs = cs := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply,fix,ih]

theorem fixed_after_budget (cs : List Cell) (k : Nat) (enough : budget cs ≤ k) :
    normalize (normalize^[k] cs) = normalize^[k] cs := by
  induction k generalizing cs with
  | zero =>
    change normalize cs = cs
    by_contra h
    have strict := budget_drops h
    omega
  | succ n ih =>
    by_cases fix : normalize cs = cs
    · rw [repeat_fixed fix,fix]
    · have strict := budget_drops fix
      simpa only [Function.iterate_succ_apply] using ih (normalize cs) (by omega)

abbrev State := List Cell × Bool

def step (st : State) : State :=
  if st.2 && productive st.1 then (normalize st.1,true) else (st.1,false)

private def Settled (st : State) : Prop := st.2 = false → normalize st.1 = st.1

private theorem step_spec {st : State} (ready : Settled st) :
    (step st).1 = normalize st.1 ∧ Settled (step st) := by
  cases status : st.2
  · have fixed := ready status
    simp [step,status,Settled,fixed]
  · cases test : productive st.1
    · have fixed := (productive_exact _).mp test
      simp [step,status,test,Settled,fixed]
    · simp [step,status,test,Settled]

theorem run_first (cs : List Cell) (n : Nat) :
    ((step^[n]) (cs,true)).1 = normalize^[n] cs := by
  suffices both : ((step^[n]) (cs,true)).1 = normalize^[n] cs ∧ Settled ((step^[n]) (cs,true)) from both.1
  induction n with
  | zero => simp [Settled]
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    obtain ⟨agree,ready⟩ := step_spec ih.2
    exact ⟨agree.trans (congrArg normalize ih.1),ready⟩

def saturate (cs : List Cell) : List Cell := ((step^[budget cs]) (cs,true)).1

theorem saturate_eq (cs : List Cell) : saturate cs = normalize^[budget cs] cs :=
  run_first cs (budget cs)

theorem saturate_fixed (cs : List Cell) : normalize (saturate cs) = saturate cs := by
  rw [saturate_eq]
  exact fixed_after_budget cs _ (Nat.le_refl _)

theorem saturate_idempotent (cs : List Cell) : saturate (saturate cs) = saturate cs := by
  rw [saturate_eq (saturate cs)]
  exact repeat_fixed (saturate_fixed cs) _

theorem step_shape (st : State) :
    (step st).1.length = st.1.length ∧ labels (step st).1 ⊆ labels st.1 := by
  unfold step
  split
  · exact ⟨normalized_length _,normalized_support _⟩
  · exact ⟨rfl,fun _ h => h⟩

theorem normalize_satisfiable (cs : List Cell) :
    (∃ a : Nat → Bool,Models (normalize cs) a) ↔ ∃ a : Nat → Bool,Models cs a := by
  constructor
  · rintro ⟨a,fit⟩
    exact ⟨_,(normalize_exact cs a).mp fit⟩
  · rintro ⟨a,fit⟩
    refine ⟨a,(normalize_exact cs a).mpr ?_⟩
    have same : a ∘ (fun i => root (frame cs,i)) = a := funext (root_semantics (core_sound fit))
    rwa [same]

theorem iterate_satisfiable (cs : List Cell) (n : Nat) :
    (∃ a : Nat → Bool,Models (normalize^[n] cs) a) ↔ ∃ a : Nat → Bool,Models cs a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (normalize_satisfiable _).trans ih

def finish (cs : List Cell) : Option Bool :=
  decideBinary ((saturate cs).flatMap emit)

theorem finish_routes (cs : List Cell) : finish cs = Alias.solve (saturate cs) := by
  unfold finish Alias.solve residual
  rw [saturate_fixed]

theorem finish_available (cs : List Cell) :
    (finish cs).isSome = true ↔ ∀ r ∈ (saturate cs).flatMap emit,r.length ≤ 2 := by
  rw [finish_routes,solve_available,residual,saturate_fixed]

theorem finish_exact {cs : List Cell} {b : Bool} (found : finish cs = some b) :
    b = true ↔ ∃ a : Nat → Bool,accepts cs a := by
  rw [finish_routes] at found
  have translated := (solve_exact found).trans (exists_congr (models_accepts (saturate cs))).symm
  rw [saturate_eq] at translated
  exact translated.trans ((iterate_satisfiable cs _).trans (exists_congr (models_accepts cs)))

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Glue.Alias.Fixed
