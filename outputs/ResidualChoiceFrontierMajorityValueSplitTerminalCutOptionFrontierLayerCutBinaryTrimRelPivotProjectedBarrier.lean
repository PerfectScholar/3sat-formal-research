import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedRun
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotPaddingNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected

open SignedSharing (Form Triple Source rowHolds)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1850000

def mentionTerminals (q : Query) : Query :=
  (q.1 ++ [(q.2.1,q.2.1,q.2.1),(q.2.2,q.2.2,q.2.2)],q.2)

theorem mentionTerminals_pinned (q : Query) : Pinned (mentionTerminals q) ↔ Pinned q := by
  constructor
  · rintro ⟨a,models,hi,lo⟩
    exact ⟨a,fun t used => models t (List.mem_append_left _ used),hi,lo⟩
  · rintro ⟨a,models,hi,lo⟩
    refine ⟨a,fun t used => ?_,hi,lo⟩
    rcases List.mem_append.mp used with earlier | extra
    · exact models t earlier
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at extra
      rcases extra with rfl | rfl <;> exact .inl rfl

def padded (q : Query) : Query := Pivot.pad (mentionTerminals q)

def mixedPins (q : Query) : State :=
  (Separator.PatternGuard.units [q.2.1,q.2.2] [true,false],q.1)

theorem mixedPins_eval {q : Query} {a : Nat → Bool} :
    (mixedPins q).1.eval a = true ↔ a q.2.1 = true ∧ a q.2.2 = false := by
  rw [mixedPins,Separator.PatternGuard.units_exact a rfl]
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true]
  exact and_congr eq_comm eq_comm

theorem mixedPins_sat (q : Query) : Sat (mixedPins q) ↔ Pinned q := by
  unfold Sat Pinned Model
  exact exists_congr (fun a => by rw [mixedPins_eval]; exact ⟨fun ⟨⟨hi,lo⟩,model⟩ => ⟨model,hi,lo⟩,
    fun ⟨model,hi,lo⟩ => ⟨⟨hi,lo⟩,model⟩⟩)

private theorem pinned_names (q : Query) :
    (padded q).2.1 ∈ Pivot.names (padded q).1 ∧ (padded q).2.2 ∈ Pivot.names (padded q).1 := by
  have rooted (v : Nat) (listed : (v,v,v) ∈ (mentionTerminals q).1) :
      Pivot.tag v 0 ∈ Pivot.names (padded q).1 := by
    refine List.mem_flatMap.mpr ⟨Pivot.rename (fun v => Pivot.tag v 0) (v,v,v),?_,?_⟩
    · exact List.mem_append_left _ (List.mem_map_of_mem listed)
    · simp [Pivot.rename,Pivot.rowNames]
  exact ⟨rooted q.2.1 (List.mem_append_right _ (by simp)),
    rooted q.2.2 (List.mem_append_right _ (by simp))⟩

private theorem board_key_in_rows {q : Query} {p : Nat} (present : p ∈ keys (mixedPins (padded q))) :
    p ∈ Pivot.names (padded q).1 := by
  rcases List.mem_append.mp (List.mem_dedup.mp present) with board | raw
  · have used := CNF.mem_distinctVars.mp board
    change p ∈ CNF.vars ([[((padded q).2.1,true)],[((padded q).2.2,false)]] : CNF Nat) at used
    obtain ⟨r,listed,bit,part⟩ := CNF.mem_vars.mp used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at listed part
    rcases listed with rfl | rfl
    · have name : p = (padded q).2.1 := congrArg Prod.fst (List.mem_singleton.mp part)
      exact name.symm ▸ (pinned_names q).1
    · have name : p = (padded q).2.2 := congrArg Prod.fst (List.mem_singleton.mp part)
      exact name.symm ▸ (pinned_names q).2
  · exact raw

private theorem complement_row (t : Triple) (a : Nat → Bool) :
    rowHolds t (fun v => !(a v)) ↔ rowHolds t a := by
  unfold rowHolds
  cases h₀ : a t.1 <;> cases h₁ : a t.2.1 <;> cases h₂ : a t.2.2 <;> simp [h₀,h₁,h₂]

private theorem complement_update (a : Nat → Bool) (p : Nat) (v : Bool) :
    Function.update (fun x => !(a x)) p v = fun x => !(Function.update a p (!v) x) := by
  funext x
  by_cases same : x = p
  · subst x
    simp
  · simp [Function.update_of_ne same]

private theorem cycle_blocked_at_any_root (i : Fin 7) (rootValue : Bool) :
    ∃ a : Nat → Bool, a 0 = rootValue ∧
      ∀ b : Bool, ¬ Source (Pivot.incident Pivot.cycle i.val) (Function.update a i.val b) := by
  obtain ⟨r,hr,someBad⟩ := List.any_eq_true.mp (Pivot.cycle_conflict i)
  obtain ⟨t,ht,conflict⟩ := List.any_eq_true.mp someBad
  obtain ⟨b,lower,higher⟩ := (Pivot.conflict_exact ..).mp conflict
  have bad (v : Bool) : ¬ Source (Pivot.incident Pivot.cycle i.val) (Function.update b i.val v) := by
    rw [update_eq_setBit]
    cases v
    · exact fun src => lower (src r hr)
    · exact fun src => higher (src t ht)
  by_cases same : b 0 = rootValue
  · exact ⟨b,same,bad⟩
  · refine ⟨fun x => !(b x),?_,fun v applied => ?_⟩
    · cases h : b 0 <;> cases rootValue <;> simp_all
    · rw [complement_update] at applied
      exact bad (!v) (fun r seen => (complement_row r _).mp (applied r seen))

private theorem cycle_names_small {r : Triple} (member : r ∈ Pivot.cycle) {x : Nat}
    (inside : x ∈ Pivot.rowNames r) : x < 7 := by
  have table : (Pivot.names Pivot.cycle).all (fun x => Decidable.decide (x < 7)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp table x (List.mem_flatMap.mpr ⟨r,member,inside⟩))

theorem padded_refuses_every_pivot {q : Query} (apart : q.2.1 ≠ q.2.2) {p : Nat}
    (candidate : p ∈ keys (mixedPins (padded q))) : check (mixedPins (padded q)) p = false := by
  obtain ⟨block,active,i,rfl⟩ := Pivot.pad_names (board_key_in_rows candidate)
  let target := if block = q.2.1 then true else false
  obtain ⟨localValue,root,blocked⟩ := cycle_blocked_at_any_root i target
  let b (x : Nat) := if x/8 = block then localValue (x%8) else x == Pivot.tag q.2.1 0
  have recovered {x : Nat} (small : x < 7) : b (Pivot.tag block x) = localValue x := by
    have owner : Pivot.tag block x / 8 = block := by unfold Pivot.tag; omega
    have slot : Pivot.tag block x % 8 = x := by unfold Pivot.tag; omega
    simp [b,owner,slot]
  have owner (v : Nat) : Pivot.tag v 0 / 8 = v := by unfold Pivot.tag; omega
  have opposite : Pivot.tag q.2.2 0 ≠ Pivot.tag q.2.1 0 := by
    intro eq
    exact apart.symm (by unfold Pivot.tag at eq; omega)
  have hi : b (padded q).2.1 = true := by
    change b (Pivot.tag q.2.1 0) = true
    simp only [b,owner]
    by_cases same : q.2.1 = block
    · rw [ite_eq_left same]
      have zero : Pivot.tag q.2.1 0 % 8 = 0 := by unfold Pivot.tag; omega
      simp [zero,root,target,same.symm]
    · simp [same]
  have lo : b (padded q).2.2 = false := by
    change b (Pivot.tag q.2.2 0) = false
    simp only [b,owner]
    by_cases same : q.2.2 = block
    · rw [ite_eq_left same]
      have zero : Pivot.tag q.2.2 0 % 8 = 0 := by unfold Pivot.tag; omega
      simp [zero,root,target,show block ≠ q.2.1 from same ▸ apart.symm]
    · simp [same,opposite]
  let pivot := Pivot.tag block i.val
  have width : Width (mixedPins (padded q)) := Separator.PatternGuard.units_width _ _
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨v,_,must⟩ := ((check_exact width pivot).mp yes) b
    ⟨b pivot,by rw [Function.update_eq_self]; exact mixedPins_eval.mpr ⟨hi,lo⟩⟩
  apply blocked v
  intro row inCycle
  obtain ⟨live,read⟩ := List.mem_filter.mp inCycle
  have present : Pivot.rename (Pivot.tag block) row ∈ (padded q).1 :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨block,active,List.mem_map_of_mem live⟩)
  have containsPivot : Pivot.mentions (Pivot.rename (Pivot.tag block) row) pivot = true := by
    apply (Pivot.mentions_exact ..).mpr
    exact ((Pivot.mentions_exact ..).mp read).imp (congrArg (Pivot.tag block))
      (fun h => h.imp (congrArg (Pivot.tag block)) (congrArg (Pivot.tag block)))
  have held := must _ (List.mem_filter.mpr ⟨present,containsPivot⟩)
  have value (x : Nat) (small : x < 7) :
      Function.update b pivot v (Pivot.tag block x) = Function.update localValue i.val v x := by
    by_cases same : x = i.val
    · subst x
      simp [pivot]
    · have wrong : Pivot.tag block x ≠ pivot := by
        unfold pivot Pivot.tag
        omega
      simp [Function.update_of_ne wrong,Function.update_of_ne same,recovered small]
  change rowHolds (Pivot.rename (Pivot.tag block) row) (Function.update b pivot v) at held
  simpa only [rowHolds,Pivot.rename,Prod.fst,Prod.snd,
    value row.1 (cycle_names_small live (by simp [Pivot.rowNames])),
    value row.2.1 (cycle_names_small live (by simp [Pivot.rowNames])),
    value row.2.2 (cycle_names_small live (by simp [Pivot.rowNames]))] using held

def hardState (q : Query) : State :=
  if q.2.1 = q.2.2 then ([[]],[]) else mixedPins (padded q)

theorem hardState_width (q : Query) : Width (hardState q) := by
  unfold hardState
  split
  · intro r inForm
    have eq := List.mem_singleton.mp inForm
    rw [eq]
    decide
  · exact Separator.PatternGuard.units_width _ _

theorem hardState_exact (q : Query) : Sat (hardState q) ↔ Pinned q := by
  by_cases same : q.2.1 = q.2.2
  · have no : ¬ Pinned q := by
      rintro ⟨a,_,hi,lo⟩
      rw [same] at hi
      exact Bool.noConfusion (hi.symm.trans lo)
    simp [hardState,same,Sat,Model,CNF.eval_cons,CNF.eval_nil,Cslib.Logic.PL.Clause.eval_nil,no]
  · rw [hardState,ite_eq_right same,mixedPins_sat]
    exact (Pivot.pad_pinned _).trans (mentionTerminals_pinned q)

theorem hardState_stops (q : Query) : pick (start (hardState q)) = none := by
  by_cases same : q.2.1 = q.2.2
  · rw [hardState,ite_eq_left same]
    rfl
  · rw [hardState,ite_eq_right same,pick,List.find?_eq_none]
    intro p listed
    exact Bool.eq_false_iff.mp (padded_refuses_every_pivot same listed)

theorem hardState_fixed (q : Query) : core (hardState q) = start (hardState q) := by
  unfold core
  exact Function.iterate_fixed (show tick (start (hardState q)) = start (hardState q) by
    simp [tick,hardState_stops q]) _

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
