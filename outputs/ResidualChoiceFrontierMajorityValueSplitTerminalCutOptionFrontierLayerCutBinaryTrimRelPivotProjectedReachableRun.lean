import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedReachable

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.Reachable

open SignedSharing (Form Triple Source rowHolds)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2300000

private theorem hit_is_name {r : Triple} {p : Nat} (hit : Pivot.mentions r p = true) :
    p ∈ Pivot.rowNames r := by
  simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false]
  exact ((Pivot.mentions_exact r p).mp hit).imp Eq.symm (fun h => h.imp Eq.symm Eq.symm)

private theorem kept_payload {q : Query} {r : Triple} (used : r ∈ keptRows q) :
    r ∈ (payload q).1 := (List.mem_filter.mp used).1

private theorem no_incident {q : Query} {p : Nat} (fresh : p = 7 ∨ p = 15) :
    Pivot.incident (keptRows q) p = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r inStar
  obtain ⟨kept,hit⟩ := List.mem_filter.mp inStar
  have away := away_from_pins (List.mem_flatMap.mpr ⟨r,kept_payload kept,hit_is_name hit⟩)
  exact fresh.elim away.1 away.2

private theorem no_incident_keep {q : Query} {p : Nat} (fresh : p = 7 ∨ p = 15) :
    Pivot.erase (keptRows q) p = keptRows q := by
  refine List.filter_eq_self.mpr (fun r kept => ?_)
  cases h : Pivot.mentions r p
  · simp
  · have inStar : r ∈ Pivot.incident (keptRows q) p := List.mem_filter.mpr ⟨kept,h⟩
    rw [no_incident fresh] at inStar
    exact (List.not_mem_nil inStar).elim

private theorem can_erase_empty {s : State} {p : Nat} (no : Pivot.incident s.2 p = []) :
    CanErase s p := by
  rintro a ⟨v,frame⟩
  exact ⟨v,frame,by simp [no,Source]⟩

private theorem kept_incident_exact (q : Query) (p : Nat) (a : Nat → Bool) :
    Source (Pivot.incident (keptRows q) p) a ↔ Source (Pivot.incident (payload q).1 p) a := by
  constructor
  · intro model r inStar
    obtain ⟨used,hit⟩ := List.mem_filter.mp inStar
    rcases payload_reports used with wide | ⟨_,taut⟩
    · exact model r (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨used,by simp [wide]⟩,hit⟩)
    · exact taut a
  · intro all r inStar
    obtain ⟨used,hit⟩ := List.mem_filter.mp inStar
    exact all r (List.mem_filter.mpr ⟨kept_payload used,hit⟩)

private theorem kept_exact (q : Query) (a : Nat → Bool) :
    Source (keptRows q) a ↔ Source (payload q).1 a := by
  constructor
  · intro model r used
    rcases payload_reports used with wide | ⟨_,taut⟩
    · exact model r (List.mem_filter.mpr ⟨used,by simp [wide]⟩)
    · exact taut a
  · exact fun model r used => model r (kept_payload used)

def afterHigh (q : Query) : State := advance (initial (image q)) 7

def afterPins (q : Query) : State := advance (afterHigh q) 15

theorem afterHigh_raw (q : Query) : (afterHigh q).2 = keptRows q := by
  change Pivot.erase (initial (image q)).2 7 = _
  rw [initialized_raw,no_incident_keep (Or.inl rfl)]

theorem afterPins_raw (q : Query) : (afterPins q).2 = keptRows q := by
  change Pivot.erase (afterHigh q).2 15 = _
  rw [afterHigh_raw,no_incident_keep (Or.inr rfl)]

theorem afterPins_board (q : Query) (a : Nat → Bool) :
    (afterPins q).1.eval a = true ↔ (mixedPins (payload q)).1.eval a = true := by
  change (project (project (initial (image q)).1 7) 15).eval a = true ↔ _
  obtain ⟨⟨h7,h15⟩,⟨l7,l15⟩⟩ := payload_endpoints_away q
  simp only [project_exact,initialized_board_exact,mixedPins_eval,Function.update_self,
    Function.update_of_ne (by decide : (15 : Nat) ≠ 7),Function.update_of_ne h7,Function.update_of_ne h15,
    Function.update_of_ne l7,Function.update_of_ne l15]
  exact ⟨fun ⟨_,_,_,pins⟩ => pins,fun pins => ⟨false,true,⟨rfl,rfl⟩,pins⟩⟩

private theorem safe_high (q : Query) : CanErase (initial (image q)) 7 :=
  can_erase_empty (by rw [initialized_raw,no_incident (Or.inl rfl)])

private theorem safe_low (q : Query) : CanErase (afterHigh q) 15 :=
  can_erase_empty (by rw [afterHigh_raw,no_incident (Or.inr rfl)])

theorem image_pinned (q : Query) : Pinned (image q) ↔ Pinned q := by
  have same : Sat (afterPins q) ↔ Sat (mixedPins (payload q)) := by
    unfold Sat Model
    exact exists_congr (fun a => and_congr (afterPins_board q a)
      (by rw [afterPins_raw]; exact kept_exact q a))
  exact (initial_sat (image q)).symm.trans ((advance_sat (safe_high q)).symm.trans
    ((advance_sat (safe_low q)).symm.trans (same.trans ((mixedPins_sat _).trans (payload_pinned q)))))

private theorem fresh_listed (q : Query) {p : Nat} (fresh : p = 7 ∨ p = 15) :
    p ∈ keys (initial (image q)) := by
  apply List.mem_dedup.mpr
  apply List.mem_append_left
  apply CNF.mem_distinctVars.mpr
  rw [initialized_board]
  rcases fresh with rfl | rfl
  · exact CNF.mem_vars.mpr ⟨[(7,true)],List.mem_append_left _ (by decide),true,by simp⟩
  · exact CNF.mem_vars.mpr ⟨[(15,false)],List.mem_append_left _ (by decide),false,by simp⟩

private theorem only_old_keys {q : Query} {p : Nat} (listed : p ∈ keys (initial (image q)))
    (notHigh : p ≠ 7) (notLow : p ≠ 15) : p ∈ keys (mixedPins (payload q)) := by
  apply List.mem_dedup.mpr
  rcases List.mem_append.mp (List.mem_dedup.mp listed) with board | raw
  · obtain ⟨r,used,bit,here⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp board)
    rw [initialized_board] at used
    rcases List.mem_append.mp used with fresh | old
    · change r ∈ ([[(7,true)],[(15,false)]] : CNF Nat) at fresh
      simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh here
      rcases fresh with rfl | rfl
      · exact (notHigh (congrArg Prod.fst (List.mem_singleton.mp here))).elim
      · exact (notLow (congrArg Prod.fst (List.mem_singleton.mp here))).elim
    · exact List.mem_append_left _ (CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,old,bit,here⟩))
  · rw [initialized_raw] at raw
    obtain ⟨r,used,hit⟩ := List.mem_flatMap.mp raw
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨r,kept_payload used,hit⟩)

theorem pins_history (q : Query) :
    History (initial (image q)) (keys (initial (image q))).toFinset {15,7} (afterPins q) := by
  have hi : History (initial (image q)) (keys (initial (image q))).toFinset {7} (afterHigh q) := by
    rw [afterHigh,← Finset.insert_empty]
    exact History.choose (p := 7) History.start (List.mem_toFinset.mpr (fresh_listed q (Or.inl rfl)))
      (Finset.notMem_empty 7) (safe_high q)
  rw [afterPins]
  exact History.choose (p := 15) hi (List.mem_toFinset.mpr (fresh_listed q (Or.inr rfl)))
    (by decide) (safe_low q)

theorem pins_stop {q : Query} (apart : q.2.1 ≠ q.2.2) :
    Terminal (initial (image q)) (keys (initial (image q))).toFinset {15,7} := by
  intro p listed notRemoved ready
  have notHigh : p ≠ 7 := fun same => notRemoved (by simp [same])
  have notLow : p ≠ 15 := fun same => notRemoved (by simp [same])
  have old := only_old_keys (List.mem_toFinset.mp listed) notHigh notLow
  have refused := padded_refuses_every_pivot
    (q := IncidentEquality.LinearImage.transform q)
    (fun same => apart (IncidentEquality.LinearImage.master_injective same)) old
  have cannot : ¬ CanErase (mixedPins (payload q)) p := by
    intro good
    have width : Width (mixedPins (payload q)) := Separator.PatternGuard.units_width _ _
    have yes := (check_exact width p).mpr good
    change check (mixedPins (payload q)) p = false at refused
    simp [refused] at yes
  have safe := (represented_ready (history_represents (pins_history q)) p).mpr ready
  apply cannot
  intro a base
  have ext := safe a (base.imp (fun v => (afterPins_board q (Function.update a p v)).mpr))
  refine ext.imp (fun v ⟨frame,rows⟩ => ⟨(afterPins_board q _).mp frame,?_⟩)
  rw [afterPins_raw] at rows
  exact (kept_incident_exact q p _).mp rows

theorem normalized_shape {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (normalize (image q)).1.2 = keptRows q ∧
      ∀ a : Nat → Bool,(normalize (image q)).1.1.eval a = true ↔
        (mixedPins (payload q)).1.eval a = true := by
  have comparison := core_identifies_terminal
    (s := initial (image q)) (t := afterPins q) (gone := {15,7})
    (initial_width (image q)) (pins_history q) (pins_stop apart)
  simp only [normalize]
  constructor
  · rw [comparison.1,afterPins_raw]
  · intro a
    rw [comparison.2 a,afterPins_board]

theorem normalized_keys {q : Query} (apart : q.2.1 ≠ q.2.2) (p : Nat) :
    p ∈ (normalize (image q)).2 ↔ p ∈ keys (initial (image q)) ∧ p ≠ 7 ∧ p ≠ 15 := by
  obtain ⟨gone,run,remain⟩ := progress_iterate (initial_width (image q))
    (keys (initial (image q))).length
  change History (initial (image q)) (keys (initial (image q))).toFinset gone (normalize (image q)).1 at run
  have stopped : Terminal (initial (image q)) (keys (initial (image q))).toFinset gone := by
    intro v listed fresh ready
    have active := (remain v).mpr ⟨List.mem_toFinset.mp listed,fresh⟩
    have last : pick (normalize (image q)) = none := stops_after (by rfl)
    have refused := List.find?_eq_none.mp last v active
    have allowed := (check_exact (history_width (initial_width (image q)) run) v).mpr
      ((represented_ready (history_represents run) v).mpr ready)
    exact refused allowed
  have exactGone := (terminal_same run (pins_history q) stopped (pins_stop apart)).1
  have keysRemain := remain p
  change p ∈ (normalize (image q)).2 ↔ p ∈ keys (initial (image q)) ∧ p ∉ gone at keysRemain
  simpa [exactGone,and_comm,and_left_comm] using keysRemain

theorem normalized_board_sat {q : Query} (apart : q.2.1 ≠ q.2.2) :
    (normalize (image q)).1.1.Satisfiable := by
  have different := (payload_pins_apart apart).symm
  refine ⟨fun x => x == (payload q).2.1,(normalized_shape apart).2 _ |>.mpr ?_⟩
  exact mixedPins_eval.mpr ⟨by simp,by simp [different]⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.Reachable
