import ResidualSignedTableDenseGeometry

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.DenseSigned

open Cslib.Logic.PL
open SignedPropagationSubstitution (signedValue tautology rewrite)
open PropagationRepair (opposite)

set_option maxHeartbeats 1100000

theorem dense_extension_exact (f : CNF Nat) (a : Nat → Bool) :
    f.eval a = true ↔ ∃ b : Nat → Bool,
      (∀ v,b (Padding.home v) = a v) ∧ (dense f).eval b = true := by
  constructor
  · intro ha
    let b := onHub (fun v => a (v - 6)) true
    have agrees (v : Nat) : b (Padding.home v) = a v := by
      have far : ¬ Padding.home v < 6 := by unfold Padding.home; omega
      simp [b,onHub,Padding.home,show ¬ v + 6 < 6 by omega]
    refine ⟨b,agrees,?_⟩
    rw [dense,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,show b ∘ Padding.home = a from funext agrees]
    exact ⟨ha,attachment_eval f _ _⟩
  · rintro ⟨b,agrees,hb⟩
    rw [dense,CNF.eval_append,Bool.and_eq_true,CNF.eval_relabel,show b ∘ Padding.home = a from funext agrees] at hb
    exact hb.1

set_option maxRecDepth 4096 in
theorem dense_count (f : CNF Nat) :
    (dense f).length = f.length + 480 + 60 * f.numVars := by
  have hubs : hub.length = 480 := rfl
  have count (names : List Nat) :
      (names.flatMap fun v => Padding.pairs.flatMap fun t => link (Padding.home v) t.1 t.2).length =
        60 * names.length := by
    induction names with
    | nil => rfl
    | cons v tail ih =>
      have block : (Padding.pairs.flatMap fun t => link (Padding.home v) t.1 t.2).length = 60 := rfl
      simp only [List.flatMap_cons,List.length_append,List.length_cons,block,ih,Nat.mul_succ]
      omega
  have copy : (f.relabel Padding.home).length = f.length := List.length_map _
  rw [dense,List.length_append,copy,List.length_append,hubs,bridges,count,CNF.length_distinctVars]
  omega

private theorem hub_agreement {f : CNF Nat} {a : Nat → Bool} (model : (board (dense f)).eval a = true)
    {x : Nat} (small : x < 6) :
    PolarityChange.assignment mask a 0 = PolarityChange.assignment mask a x := by
  by_cases zero : x = 0
  · simp [zero]
  by_cases one : x = 1
  · subst x
    have trip : (0,1,2) ∈ Padding.triples := Padding.triple_iff.mpr
      ⟨Padding.pair_iff.mpr (by decide),by decide⟩
    exact (board_lock trip model (by decide)).1
  · have trip : (0,1,x) ∈ Padding.triples := Padding.triple_iff.mpr
      ⟨Padding.pair_iff.mpr (by decide),small,zero,one⟩
    exact (board_lock trip model (by omega)).2

private theorem orientation (vx vy mx my : Bool) :
    signedValue vx mx = signedValue vy my ↔ vx = signedValue vy (mx != my) := by
  cases vx <;> cases vy <;> cases mx <;> cases my <;> decide

private theorem forces_occurrence {g : CNF Nat} {x y : Nat} (live : g.Satisfiable)
    (apart : x ≠ y) (rel : SignedQuotient.Related g x y) : x ∈ g.vars := by
  by_contra absent
  obtain ⟨a,ha⟩ := live
  obtain ⟨b,law⟩ := rel
  let z := Function.update a x (!signedValue (a y) b)
  have evalSame : g.eval z = g.eval a := CNF.eval_congr (by
    intro v hv
    have off : v ≠ x := fun same => absent (same ▸ hv)
    exact Function.update_of_ne off _ _)
  have kept := evalSame.trans ha
  have falseEq := law z kept
  change Function.update a x (!signedValue (a y) b) x =
    signedValue (Function.update a x (!signedValue (a y) b) y) b at falseEq
  rw [Function.update_self,Function.update_of_ne (Ne.symm apart)] at falseEq
  exact (show ∀ b : Bool, (!b) ≠ b by decide) _ falseEq

private theorem hubs_related (f : CNF Nat) {x y : Nat} (hx : x < 6) (hy : y < 6) :
    SignedQuotient.Related (board (dense f)) x y :=
  ⟨mask x != mask y,fun _ ha => (orientation ..).mp
    ((hub_agreement ha hx).symm.trans (hub_agreement ha hy))⟩

private theorem hub_keys {f : CNF Nat} (sat : (board (dense f)).Satisfiable) {v : Nat} (small : v < 6) :
    v ∈ Projected.keys (context (dense f)) := by
  let w := if v = 0 then 1 else 0
  have size : w < 6 := by dsimp [w]; split <;> decide
  have diff : v ≠ w := by dsimp [w]; split <;> omega
  exact List.mem_dedup.mpr (List.mem_append_left _ (CNF.mem_distinctVars.mpr
    (forces_occurrence sat diff (hubs_related f small size))))

private theorem opposed_signs : ∀ base sx sy mx my b : Bool,
    signedValue (signedValue base sx) mx = signedValue (signedValue base sy) my →
    signedValue (signedValue (!b) my) sy = !signedValue (signedValue b mx) sx := by
  decide +kernel

theorem renames_opposed {f : CNF Nat} (sat : (board (dense f)).Satisfiable)
    {x y : Nat} (hx : x < 6) (hy : y < 6) (b : Bool) :
    let s := SignedQuotient.substitution (context (dense f))
    SignedPropagationSubstitution.rename s (y,signedValue (!b) (mask y)) =
      opposite (SignedPropagationSubstitution.rename s (x,signedValue b (mask x))) := by
  let s := SignedQuotient.substitution (context (dense f))
  have width : Width (context (dense f)) := board_width (dense f)
  have labelX := hub_keys sat hx
  have labelY := hub_keys sat hy
  have rep : (s x).1 = (s y).1 :=
    (SignedQuotient.class_exact width labelX labelY).mpr (hubs_related f hx hy)
  obtain ⟨a,model⟩ := sat
  have valX : a x = signedValue (a (s x).1) (s x).2 := SignedQuotient.board_restores width model labelX
  have valY : a y = signedValue (a (s y).1) (s y).2 := SignedQuotient.board_restores width model labelY
  have equal := (hub_agreement model hx).symm.trans (hub_agreement model hy)
  change signedValue (a x) (mask x) = signedValue (a y) (mask y) at equal
  rw [valX,valY,← rep] at equal
  apply Prod.ext
  · exact rep.symm
  · exact opposed_signs _ _ _ _ _ _ equal

private theorem aux_tautology {f : CNF Nat} (sat : (board (dense f)).Satisfiable)
    {r : Row} {x y : Nat} (hx : x < 6) (hy : y < 6) (b : Bool)
    (pos : (x,signedValue b (mask x)) ∈ r) (neg : (y,signedValue (!b) (mask y)) ∈ r) :
    tautology (r.map (SignedPropagationSubstitution.rename (SignedQuotient.substitution (context (dense f))))) = true := by
  let s := SignedQuotient.substitution (context (dense f))
  apply List.any_eq_true.mpr
  refine ⟨SignedPropagationSubstitution.rename s (x,signedValue b (mask x)),List.mem_map_of_mem pos,?_⟩
  apply List.contains_iff_mem.mpr
  rw [← renames_opposed sat hx hy b]
  exact List.mem_map_of_mem neg

theorem removes_attachment {f : CNF Nat} (sat : (board (dense f)).Satisfiable)
    {r : Row} (extra : r ∈ hub ++ bridges f) :
    tautology (r.map (SignedPropagationSubstitution.rename (SignedQuotient.substitution (context (dense f))))) = true := by
  rcases List.mem_append.mp extra with onHub | onBridge
  · obtain ⟨x,y,z,listed,hr⟩ := hub_origin onHub
    obtain ⟨pair,_,_,_⟩ := Padding.triple_iff.mp listed
    obtain ⟨hx,hy,_⟩ := Padding.pair_iff.mp pair
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl | rfl
    · exact aux_tautology sat hx hy false List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact aux_tautology sat hx hy false List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact aux_tautology sat hx hy true List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact aux_tautology sat hx hy true List.mem_cons_self
        (List.mem_cons_of_mem _ List.mem_cons_self)
  · obtain ⟨v,_,y,z,listed,hr⟩ := bridge_origin onBridge
    obtain ⟨hy,hz,_⟩ := Padding.pair_iff.mp listed
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> exact aux_tautology sat hy hz true
      (List.mem_cons_of_mem _ List.mem_cons_self)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem contracts_to_source {f : CNF Nat} (sat : (board (dense f)).Satisfiable) :
    normal (dense f) =
      SignedQuotient.contract (SignedQuotient.buildPlan (context (dense f))) (f.relabel Padding.home) := by
  let s := SignedQuotient.substitution (context (dense f))
  have removed : rewrite s (hub ++ bridges f) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr kept
    obtain ⟨old,listed,rfl⟩ := List.mem_map.mp hr
    have gone := removes_attachment sat listed
    rw [gone] at kept
    contradiction
  have append : rewrite s (dense f) =
      rewrite s (f.relabel Padding.home) ++ rewrite s (hub ++ bridges f) := by
    simp only [dense,rewrite,List.map_append,List.filter_append]
  change HornPair.clean (rewrite s (dense f)) = HornPair.clean (rewrite s (f.relabel Padding.home))
  rw [append,removed,List.append_nil]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.DenseSigned

