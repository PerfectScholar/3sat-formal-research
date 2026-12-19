import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsTernaryNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary

open IncidentEquality.LinearImage.PhaseBatch

private def fixture (changed : Bool) : Query :=
  ([(0,1,3),(3,1,2),(0,1,4),(if changed then (1,4,2) else (4,1,2))],0,1)

private def boundary : SignedSharing.Triple := (0,1,2)

theorem paired_supports :
    (fixture false).1.map (fun r => (Pivot.rowNames r).toFinset) =
      (fixture true).1.map (fun r => (Pivot.rowNames r).toFinset) := by decide +kernel

private theorem fixture_scopes : ∀ changed : Bool, selected 1 (fixture changed) boundary = [[3],[4]] := by
  decide +kernel

theorem parts_each_fit_but_union_exceeds : ∀ var : Bool,
    [3] ∈ selected 1 (fixture var) boundary ∧
    [4] ∈ selected 1 (fixture var) boundary ∧
    1 < (selected 1 (fixture var) boundary).flatten.length := by
  intro var
  rw [fixture_scopes]
  decide +kernel

theorem paired_profiles :
    pooled 1 (fixture false).1 boundary (selected 1 (fixture false) boundary) = (false,true,true) ∧
    pooled 1 (fixture true).1 boundary (selected 1 (fixture true) boundary) = (false,false,true) := by
  constructor <;> rw [fixture_scopes] <;> decide +kernel

theorem paired_offers :
    offer 1 (fixture false) boundary = some ([(0,1,2)],0,1) ∧
    offer 1 (fixture true) boundary = some ([(0,1,1)],0,1) := by
  constructor <;> unfold offer <;> dsimp only <;> rw [fixture_scopes] <;> decide +kernel

theorem paired_answers : Pinned (fixture false) ∧ ¬ Pinned (fixture true) := by
  have distinct : Distinct boundary := ⟨by decide,by decide,by decide⟩
  have yes : Pinned ([(0,1,2)],0,1) := by
    refine ⟨fun n => n != 1,?_,by decide,by decide⟩
    intro r hr
    have eq : r = (0,1,2) := by simpa using hr
    subst r
    exact Or.inr rfl
  have no : ¬ Pinned ([(0,1,1)],0,1) := by
    rintro ⟨a,works,one,zero⟩
    have holds := works (0,1,1) List.mem_cons_self
    exact Bool.noConfusion (one.symm.trans ((holds.elim id id).trans zero))
  exact ⟨(offer_pinned distinct paired_offers.1).mp yes,
    fun h => no ((offer_pinned distinct paired_offers.2).mpr h)⟩

private theorem repair_of_empty_seeds (q : Query) (seed : edges 1 q = []) :
    Repair.reduce 1 q = Ports.SingleAttachment.reduce q := by
  have fixed : Repair.advance q [] [] = [] := by simp [Repair.advance,Repair.scopes]
  have closed : Repair.closure q [] = [] := Function.iterate_fixed fixed _
  have rename : IncidentEquality.Batch.renameQuery q (IncidentEquality.Batch.aliases []) = q := by
    have names : IncidentEquality.Batch.aliases [] = [] := rfl
    rw [names]
    rcases q with ⟨f,a,b⟩
    have row : (Pivot.rename (IncidentEquality.Batch.lookup [])) = (id : SignedSharing.Triple → SignedSharing.Triple) := by
      funext r
      rcases r with ⟨x,y,z⟩
      rfl
    simp [IncidentEquality.Batch.renameQuery,row,IncidentEquality.Batch.lookup]
  unfold Repair.reduce Repair.quotient
  rw [seed,closed,rename]

private abbrev Five := Bool × Bool × Bool × Bool × Bool

private def read (w : Five) (x : Nat) : Bool :=
  [w.1,w.2.1,w.2.2.1,w.2.2.2.1,w.2.2.2.2].getD x false

private theorem alternative :
    ∀ changed : Bool, ∀ x y : Fin 5, x < y →
      (changed = false ∨ x.val ≠ 0 ∨ y.val ≠ 1) →
      ∃ w : Five, (fixture changed).1.all (fun r => Ports.rowEval r (read w)) = true ∧
        read w x.val ≠ read w y.val := by decide +kernel

private theorem keys_small (changed : Bool) {v : Nat} (used : v ∈ Ports.Closure.keys (fixture changed)) :
    v < 5 := by
  cases changed <;> simp [fixture,Ports.Closure.keys,Pivot.names,Pivot.rowNames] at used <;> omega

private theorem pins_area_wide :
    (Ports.Bundle.withinPins (fixture true) (0,1)).all (fun c => Decidable.decide (1 < c.dedup.length)) = true := by
  decide +kernel

private theorem no_seed (changed : Bool) : edges 1 (fixture changed) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro p used
  obtain ⟨left,right,ordered,c,scope,bad⟩ := edges_exact.mp used
  by_cases special : changed = true ∧ p = (0,1)
  · obtain ⟨rfl,rfl⟩ := special
    have wide := of_decide_eq_true (List.all_eq_true.mp pins_area_wide c scope)
    have small := (Ports.BoundedPhase.inspect_facts bad).2.1
    omega
  · have other : changed = false ∨ p.1 ≠ 0 ∨ p.2 ≠ 1 := by
      cases changed
      · exact .inl rfl
      · by_contra! impossible
        exact special ⟨rfl,Prod.ext impossible.2.1 impossible.2.2⟩
    obtain ⟨w,works,disagree⟩ := alternative changed ⟨p.1,keys_small _ left⟩ ⟨p.2,keys_small _ right⟩ ordered other
    exact disagree ((edges_sound (fun r hr => (Ports.rowEval_exact ..).mp (List.all_eq_true.mp works r hr))) p used)

private def hub (p : Nat) : Nat := if p = 1 then 0 else 1

private def arcBit (g : Merge.Edges) (x y : Nat) : Bool := g.contains (x,y) || g.contains (y,x)

private theorem arcBit_exact {g : Merge.Edges} {x y : Nat} : arcBit g x y = true ↔ Merge.Arc g x y := by
  simp [arcBit,Merge.Arc,Bool.or_eq_true]

private theorem arcs_to_hub :
    ∀ changed : Bool, ∀ anchor x : Fin 5, x.val ≠ anchor.val → x.val ≠ hub anchor.val →
      let g := Ports.interiorGraph (fixture changed).1 (anchor.val,anchor.val)
      Merge.Arc g x.val (hub anchor.val) ∨ (Merge.Arc g x.val 3 ∧ Merge.Arc g 3 (hub anchor.val)) := by
  have finite : ∀ changed : Bool, ∀ anchor x : Fin 5, x.val ≠ anchor.val → x.val ≠ hub anchor.val →
      let g := Ports.interiorGraph (fixture changed).1 (anchor.val,anchor.val)
      (arcBit g x.val (hub anchor.val) || (arcBit g x.val 3 && arcBit g 3 (hub anchor.val))) = true := by
    decide +kernel
  intro changed anchor x other notHub
  simpa only [Bool.or_eq_true,Bool.and_eq_true,arcBit_exact] using finite changed anchor x other notHub

private theorem removable_empty (changed : Bool) : Ports.SingleAttachment.removable (fixture changed) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨anchor,key,gathered⟩ := Ports.SingleAttachment.removable_exact.mp hx
  obtain ⟨c,selected,xc⟩ := Ports.Bundle.gathered_exact.mp gathered
  obtain ⟨part,lo,hi⟩ := Ports.Bundle.withinPins_exact.mp selected
  have available := Ports.parts_interior part xc
  have pinRows : 0 ∈ Pivot.names (fixture changed).1 ∧ 1 ∈ Pivot.names (fixture changed).1 := by
    cases changed <;> decide +kernel
  have centerLive : hub anchor ∈ Ports.interiorNames (fixture changed).1 (anchor,anchor) := by
    apply Ports.mem_interiorNames.mpr
    by_cases e : anchor = 1
    · simp [hub,e,pinRows.1]
    · simp [hub,e,pinRows.2,Ne.symm e]
  have reach : Merge.Walk (Ports.interiorGraph (fixture changed).1 (anchor,anchor)) x (hub anchor) := by
    by_cases h : x = hub anchor
    · rw [h]
      exact .refl
    · have keyX : x ∈ Ports.Closure.keys (fixture changed) :=
        List.mem_dedup.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ available.1))
      rcases arcs_to_hub changed ⟨anchor,keys_small _ key⟩ ⟨x,keys_small _ keyX⟩ available.2.1 h with link | ⟨one,two⟩
      · exact Relation.ReflTransGen.single link
      · exact (Relation.ReflTransGen.single one).tail two
  obtain ⟨seed,_,rfl⟩ := Ports.parts_exact.mp part
  have contained := Ports.flood_exact.mpr ⟨centerLive,(Ports.flood_exact.mp xc).2.trans reach⟩
  by_cases e : anchor = 1
  · exact lo (by simpa [hub,e,fixture] using contained)
  · exact hi (by simpa [hub,e,fixture] using contained)

private theorem leaf_unchanged (changed : Bool) : Ports.SingleAttachment.reduce (fixture changed) = fixture changed := by
  have clean : Ports.Closure.cleaned (fixture changed).1 = (fixture changed).1 := by cases changed <;> decide +kernel
  unfold Ports.SingleAttachment.reduce
  rw [removable_empty]
  have exterior : Ports.exterior (fixture changed).1 [] = (fixture changed).1 := by
    simp [Ports.exterior,Ports.touches]
  rw [exterior,clean]

private theorem active_offer_shrinks {q out : Query} {p : SignedSharing.Triple}
    (listed : p ∈ triples q) (present : offer 1 q p = some out) : (reduce 1 q).1.length < q.1.length := by
  cases got : select 1 q with
  | none =>
    have every := (Ports.Closure.firstAvailable_none _).mp got (offer 1 q p) (List.mem_map_of_mem listed)
    rw [present] at every
    cases every
  | some out' =>
    have caseFound := List.mem_map.mp (Ports.Closure.firstAvailable_some got)
    obtain ⟨p',_,h⟩ := caseFound
    simpa [reduce,got] using offer_shrinks h

theorem paired_after_repair :
    Repair.reduce 1 (fixture false) = fixture false ∧ Repair.reduce 1 (fixture true) = fixture true ∧
    (afterRepair 1 1 (fixture false)).1.length < (fixture false).1.length ∧
    (afterRepair 1 1 (fixture true)).1.length < (fixture true).1.length := by
  have off := (repair_of_empty_seeds _ (no_seed false)).trans (leaf_unchanged false)
  have on := (repair_of_empty_seeds _ (no_seed true)).trans (leaf_unchanged true)
  have p₁ : boundary ∈ triples (fixture false) := by decide +kernel
  have p₂ : boundary ∈ triples (fixture true) := by decide +kernel
  exact ⟨off,on,by simpa only [afterRepair,off] using active_offer_shrinks p₁ paired_offers.1,
    by simpa only [afterRepair,on] using active_offer_shrinks p₂ paired_offers.2⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Ternary
