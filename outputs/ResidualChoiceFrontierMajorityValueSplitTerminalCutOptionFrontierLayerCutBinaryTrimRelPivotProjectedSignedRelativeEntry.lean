import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientHardImage
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedReachableNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.RelativeEntry

open Cslib.Logic.PL
open SignedSharing (Triple Form Source)
open CommonQuotient (rows rows_eval)
open SignedPropagationSubstitution (signedValue)

set_option maxHeartbeats 1650000

def high (q : Query) : Nat := (Reachable.payload q).2.1
def low (q : Query) : Nat := (Reachable.payload q).2.2

def frame (q : Query) : CNF Nat := rows (high q) (low q) true

def added (q : Query) : Form := [(15,high q,low q),(7,high q,low q)]

def encode (q : Query) : Query := ((Reachable.payload q).1 ++ added q,7,15)

theorem frame_exact (q : Query) (a : Nat → Bool) :
    (frame q).eval a = true ↔ a (high q) = !(a (low q)) := rows_eval a .. 

private theorem reports {q : Query} (apart : q.2.1 ≠ q.2.2) :
    Separator.GroundRows.rowReport (7,15) (7,high q,low q) = some [[(high q,true),(low q,true)]] ∧
    Separator.GroundRows.rowReport (7,15) (15,high q,low q) = some [[(high q,false),(low q,false)]] := by
  obtain ⟨⟨h7,h15⟩,⟨l7,l15⟩⟩ := Reachable.payload_endpoints_away q
  change high q ≠ 7 at h7
  change high q ≠ 15 at h15
  change low q ≠ 7 at l7
  change low q ≠ 15 at l15
  have distinct : high q ≠ low q := Reachable.payload_pins_apart apart
  let a := Separator.GroundRows.anchorState (7,15)
  have hi : Anchors.colour a 7 = some true := by decide
  have lo : Anchors.colour a 15 = some false := by decide
  have cH : Anchors.colour a (high q) = none := by
    simp [a,Separator.GroundRows.anchorState,Anchors.colour,Anchors.empty_connected,Ne.symm h7,Ne.symm h15]
  have cL : Anchors.colour a (low q) = none := by
    simp [a,Separator.GroundRows.anchorState,Anchors.colour,Anchors.empty_connected,Ne.symm l7,Ne.symm l15]
  have off (p : Nat) (hx : p ≠ high q) (hy : p ≠ low q) :
      Anchors.implied a (p,high q,low q) = false := by
    change (Merge.connected [] p (high q) || Merge.connected [] p (low q)) = false
    simp [Bool.or_eq_true,Bool.eq_false_iff,Anchors.empty_connected,hx,hy]
  have reportH : Separator.GroundRows.rowFormula (7,15) (7,high q,low q) = [[(high q,true),(low q,true)]] := by
    change ((Anchors.rowResidual a (7,high q,low q)).map List.dedup) = _
    simp [Anchors.rowResidual,off 7 h7.symm l7.symm,Anchors.rowCNF,Anchors.clauseResidual,hi,cH,cL,distinct]
  have reportL : Separator.GroundRows.rowFormula (7,15) (15,high q,low q) = [[(high q,false),(low q,false)]] := by
    change ((Anchors.rowResidual a (15,high q,low q)).map List.dedup) = _
    simp [Anchors.rowResidual,off 15 h15.symm l15.symm,Anchors.rowCNF,Anchors.clauseResidual,lo,cH,cL,distinct]
  exact ⟨by rw [Separator.GroundRows.rowReport,reportH]; rfl,
    by rw [Separator.GroundRows.rowReport,reportL]; rfl⟩

private theorem old_seed (q : Query) : (Reachable.payload q).1.flatMap (rowSeed (7,15)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c used
  obtain ⟨t,listed,wrote⟩ := List.mem_flatMap.mp used
  rcases Reachable.payload_reports listed with no | ⟨no,_⟩ <;> simp [rowSeed,no] at wrote

theorem initial_rows {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (initial (encode q)).2 = Reachable.keptRows q := by
  change ((Reachable.payload q).1 ++ added q).filter (fun r => (Separator.GroundRows.rowReport (7,15) r).isNone) = _
  simp [Reachable.keptRows,added,List.filter_append,(reports apart).1,(reports apart).2]

theorem initial_frame {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (initial (encode q)).1 = Separator.PatternGuard.units [7,15] [true,false] ++ frame q := by
  change seed (encode q) = _
  simp [seed,encode,added,List.flatMap_append,old_seed,rowSeed,(reports apart).1,(reports apart).2,frame,rows]

private theorem initial_eval {q : Query} (apart : q.2.1 ≠ q.2.2) (a : Nat → Bool) :
    (initial (encode q)).1.eval a = true ↔ (a 7 = true ∧ a 15 = false) ∧ (frame q).eval a = true := by
  rw [initial_frame apart,CNF.eval_append,Bool.and_eq_true,Separator.PatternGuard.units_exact a rfl]
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  exact and_congr (and_congr eq_comm eq_comm) Iff.rfl

private theorem outside_pin {q : Query} {t : Triple} (used : t ∈ Reachable.keptRows q)
    {p : Nat} (fresh : p = 7 ∨ p = 15) : Pivot.mentions t p = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have inRow : p ∈ Pivot.rowNames t := by
    simpa [Pivot.rowNames,eq_comm] using (Pivot.mentions_exact t p).mp hit
  have away := Reachable.away_from_pins (List.mem_flatMap.mpr ⟨t,(List.mem_filter.mp used).1,inRow⟩)
  exact fresh.elim away.1 away.2

private theorem erase_pin {q : Query} {p : Nat} (fresh : p = 7 ∨ p = 15) :
    Pivot.erase (Reachable.keptRows q) p = Reachable.keptRows q :=
  List.filter_eq_self.mpr fun _ used => by simp [outside_pin used fresh]

private theorem can_erase_pin {q : Query} {s : State} (data : s.2 = Reachable.keptRows q)
    {p : Nat} (fresh : p = 7 ∨ p = 15) : CanErase s p := by
  rintro a ⟨v,model⟩
  refine ⟨v,model,fun t h => ?_⟩
  rw [data] at h
  obtain ⟨used,hit⟩ := List.mem_filter.mp h
  simp [outside_pin used fresh] at hit

def afterHigh (q : Query) : State := advance (initial (encode q)) 7
def afterPins (q : Query) : State := advance (afterHigh q) 15

private theorem afterHigh_rows {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (afterHigh q).2 = Reachable.keptRows q := by
  change Pivot.erase (initial (encode q)).2 7 = _
  rw [initial_rows apart,erase_pin (Or.inl rfl)]

private theorem afterPins_rows {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (afterPins q).2 = Reachable.keptRows q := by
  change Pivot.erase (afterHigh q).2 15 = _
  rw [afterHigh_rows apart,erase_pin (Or.inr rfl)]

private theorem afterPins_eval {q : Query} (apart : q.2.1 ≠ q.2.2) (a : Nat → Bool) :
    (afterPins q).1.eval a = true ↔ (frame q).eval a = true := by
  change (project (project (initial (encode q)).1 7) 15).eval a = true ↔ _
  obtain ⟨⟨h7,h15⟩,⟨l7,l15⟩⟩ := Reachable.payload_endpoints_away q
  simp only [project_exact,initial_eval apart,frame_exact,Function.update_self,
    Function.update_of_ne (by decide : (15 : Nat) ≠ 7)]
  change (∃ x y, (y = true ∧ x = false) ∧
    Function.update (Function.update a 15 x) 7 y (high q) =
      !(Function.update (Function.update a 15 x) 7 y (low q))) ↔ _
  simp only [high,low,Function.update_of_ne h7,Function.update_of_ne h15,
    Function.update_of_ne l7,Function.update_of_ne l15]
  exact ⟨fun ⟨_,_,_,ok⟩ => ok,fun ok => ⟨false,true,⟨rfl,rfl⟩,ok⟩⟩

private theorem fresh_listed {q : Query} (apart : q.2.1 ≠ q.2.2) {p : Nat}
    (fresh : p = 7 ∨ p = 15) : p ∈ keys (initial (encode q)) := by
  apply List.mem_dedup.mpr
  apply List.mem_append_left
  apply CNF.mem_distinctVars.mpr
  rw [initial_frame apart]
  rcases fresh with rfl | rfl
  · exact CNF.mem_vars.mpr ⟨[(7,true)],List.mem_append_left _ (by decide),true,by simp⟩
  · exact CNF.mem_vars.mpr ⟨[(15,false)],List.mem_append_left _ (by decide),false,by simp⟩

private theorem pins_history {q : Query} (apart : q.2.1 ≠ q.2.2) :
    History (initial (encode q)) (keys (initial (encode q))).toFinset {15,7} (afterPins q) := by
  have hi : History (initial (encode q)) (keys (initial (encode q))).toFinset {7} (afterHigh q) := by
    rw [afterHigh,← Finset.insert_empty]
    exact History.choose (p := 7) History.start (List.mem_toFinset.mpr (fresh_listed apart (.inl rfl)))
      (Finset.notMem_empty 7) (can_erase_pin (initial_rows apart) (.inl rfl))
  rw [afterPins]
  exact History.choose (p := 15) hi (List.mem_toFinset.mpr (fresh_listed apart (.inr rfl)))
    (by decide) (can_erase_pin (afterHigh_rows apart) (.inr rfl))

private theorem kept_eq (q : Query) (p : Nat) (a : Nat → Bool) :
    Source (Pivot.incident (Reachable.keptRows q) p) a ↔ Source (Pivot.incident (Reachable.payload q).1 p) a := by
  constructor
  · intro model t used
    obtain ⟨listed,hit⟩ := List.mem_filter.mp used
    rcases Reachable.payload_reports listed with wide | ⟨_,taut⟩
    · exact model t (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨listed,by simp [wide]⟩,hit⟩)
    · exact taut a
  · intro model t used
    obtain ⟨listed,hit⟩ := List.mem_filter.mp used
    exact model t (List.mem_filter.mpr ⟨(List.mem_filter.mp listed).1,hit⟩)

private theorem old_key {q : Query} (apart : q.2.1 ≠ q.2.2) {p : Nat}
    (inKeys : p ∈ keys (initial (encode q))) (no7 : p ≠ 7) (no15 : p ≠ 15) :
    p ∈ keys (mixedPins (Reachable.payload q)) := by
  apply List.mem_dedup.mpr
  rcases List.mem_append.mp (List.mem_dedup.mp inKeys) with fromBoard | fromRow
  · obtain ⟨c,used,b,seen⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp fromBoard)
    rw [initial_frame apart] at used
    rcases List.mem_append.mp used with fresh | old
    · change c ∈ ([[(7,true)],[(15,false)]] : CNF Nat) at fresh
      simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
      rcases fresh with rfl | rfl
      · exact (no7 (congrArg Prod.fst (List.mem_singleton.mp seen))).elim
      · exact (no15 (congrArg Prod.fst (List.mem_singleton.mp seen))).elim
    · have pins : p = high q ∨ p = low q := by
        simp only [frame,rows,List.mem_cons,List.not_mem_nil,or_false] at old
        rcases old with rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at seen <;>
          exact seen.imp (congrArg Prod.fst) (congrArg Prod.fst)
      apply List.mem_append_left
      apply CNF.mem_distinctVars.mpr
      rcases pins with rfl | rfl
      · exact CNF.mem_vars.mpr ⟨[(high q,true)],by change _ ∈ ([_,_] : CNF Nat); simp [high],true,by simp⟩
      · exact CNF.mem_vars.mpr ⟨[(low q,false)],by change _ ∈ ([_,_] : CNF Nat); simp [low],false,by simp⟩
  · rw [initial_rows apart] at fromRow
    obtain ⟨t,h,atName⟩ := List.mem_flatMap.mp fromRow
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨t,(List.mem_filter.mp h).1,atName⟩)

private theorem still_in_sector {a : Nat → Bool} {p x y : Nat} {old new : Bool} (apart : x ≠ y)
    (fixed : Function.update a p old x = true ∧ Function.update a p old y = false)
    (relative : Function.update a p new x = !(Function.update a p new y)) :
    Function.update a p new x = true ∧ Function.update a p new y = false := by
  by_cases h : x = p
  · subst p
    simp only [Function.update_of_ne apart.symm] at fixed relative ⊢
    simp [fixed.2] at relative ⊢
    exact relative
  by_cases l : y = p
  · subst p
    simp only [Function.update_of_ne h] at fixed relative ⊢
    simp [fixed.1] at relative ⊢
    exact relative
  simpa only [Function.update_of_ne h,Function.update_of_ne l] using fixed

attribute [local irreducible] check in
private theorem absolute_refuses {q : Query} (apart : q.2.1 ≠ q.2.2) {p : Nat}
    (on : p ∈ keys (mixedPins (Reachable.payload q))) :
    ¬ CanErase (mixedPins (Reachable.payload q)) p := by
  have refuses := padded_refuses_every_pivot (q := IncidentEquality.LinearImage.transform q)
    (fun he => apart (IncidentEquality.LinearImage.master_injective he)) on
  have narrow : Width (mixedPins (Reachable.payload q)) := Separator.PatternGuard.units_width _ _
  intro act
  have yes : check (mixedPins (Reachable.payload q)) p = true := (check_exact narrow p).mpr act
  change check (mixedPins (Reachable.payload q)) p = false at refuses
  exact Bool.noConfusion (refuses.symm.trans yes)

attribute [local irreducible] afterPins in
private theorem transfer_sector {q : Query} (apart : q.2.1 ≠ q.2.2) {p : Nat}
    (safe : CanErase (afterPins q) p) : CanErase (mixedPins (Reachable.payload q)) p := by
  rintro a ⟨w,old⟩
  have set := mixedPins_eval.mp old
  have hi : Function.update a p w (high q) = true := set.1
  have lo : Function.update a p w (low q) = false := set.2
  have relative := (frame_exact q (Function.update a p w)).mpr (by rw [hi,lo]; rfl)
  obtain ⟨v,board,body⟩ := safe a ⟨w,(afterPins_eval apart _).mpr relative⟩
  have opposite := (frame_exact q _).mp ((afterPins_eval apart _).mp board)
  have same := still_in_sector (Reachable.payload_pins_apart apart) set opposite
  refine ⟨v,mixedPins_eval.mpr same,?_⟩
  rw [afterPins_rows apart] at body
  exact (kept_eq q p _).mp body

attribute [local irreducible] afterPins initial in
private theorem pins_stop {q : Query} (apart : q.2.1 ≠ q.2.2) :
    Terminal (initial (encode q)) (keys (initial (encode q))).toFinset {15,7} := by
  intro p offered notRemoved ready
  have on := old_key apart (List.mem_toFinset.mp offered)
    (fun h => notRemoved (by simp [h])) (fun h => notRemoved (by simp [h]))
  have safe : CanErase (afterPins q) p :=
    (represented_ready (history_represents (pins_history apart)) p).mpr ready
  exact absolute_refuses apart on (transfer_sector apart safe)

attribute [local irreducible] core in
theorem projected_shape {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (Projected.normalize (encode q)).1.2 = Reachable.keptRows q ∧
      ∀ a,(Projected.normalize (encode q)).1.1.eval a = true ↔ (frame q).eval a = true := by
  have same := core_identifies_terminal (initial_width (encode q)) (pins_history apart) (pins_stop apart)
  refine ⟨same.1.trans (afterPins_rows apart),fun a => ?_⟩
  change (core (initial (encode q))).1.1.eval a = true ↔ _
  rw [same.2 a,afterPins_eval apart]

theorem encode_exact {q : Query} (apart : q.2.1 ≠ q.2.2) : Pinned (encode q) ↔ Pinned q := by
  have kept (a : Nat → Bool) : Source (Reachable.keptRows q) a ↔ Source (Reachable.payload q).1 a := by
    constructor
    · intro model r hr
      rcases Reachable.payload_reports hr with wide | ⟨_,taut⟩
      · exact model r (List.mem_filter.mpr ⟨hr,by simp [wide]⟩)
      · exact taut a
    · exact fun model r h => model r (List.mem_filter.mp h).1
  have same : Sat (Projected.normalize (encode q)).1 ↔ Sat (HardImage.relative (Reachable.payload q)) :=
    exists_congr fun a => and_congr ((projected_shape apart).2 a)
      (by rw [(projected_shape apart).1]; exact kept a)
  exact (((core_sat (initial_width (encode q))).trans (initial_sat (encode q))).symm).trans
    (same.trans ((HardImage.relative_exact _).trans (Reachable.payload_pinned q)))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.RelativeEntry
