import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredRegionsNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (Ends Names Region Closed Allowed localRows specification)

set_option maxHeartbeats 1000000

abbrev Ternary (f : CNF Nat) : Prop :=
  ∀ r ∈ f,r.length = 3 ∧ (DistinctSupports.support r).card = 3

def Away (e : Ends) (v : Nat) : Prop := v ≠ e.1 ∧ v ≠ e.2

def Spans (f : CNF Nat) (e : Ends) (h : Nat) : Prop :=
  ∀ v ∈ f.distinctVars, Away e v → v ≠ h →
    ∃ r ∈ f, ∃ l ∈ r, ∃ m ∈ r, l.1 = h ∧ m.1 = v ∧ ∀ t ∈ r,Away e t.1

def Misses (f : CNF Nat) (e : Ends) : Prop :=
  ∀ p : Nat, ∃ r ∈ f, p ∉ r.map Prod.fst ∧ ∀ t ∈ r,Away e t.1

theorem active {f : CNF Nat} {r : Row} (hr : r ∈ f) {l : Lit} (hl : l ∈ r) :
    l.1 ∈ f.distinctVars :=
  CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩)

theorem interior_all {f : CNF Nat} {e : Ends} {s : Names} (hOff : Away e h)
    (spans : Spans f e h) (layout : TwoTerminal.Allowed f s.length e s) :
    ∀ v ∈ f.distinctVars,Away e v → v ∈ s := by
  obtain ⟨v₀,hv₀⟩ := List.exists_mem_of_ne_nil s layout.2.2.2.1
  have v₀off : Away e v₀ := ⟨fun eq => layout.2.1 (eq ▸ hv₀),fun eq => layout.2.2.1 (eq ▸ hv₀)⟩
  have closure := layout.2.2.2.2.2.2
  have inS {l : Lit} {r : Row} (hr : r ∈ localRows f s) (hl : l ∈ r) (off : Away e l.1) :
      l.1 ∈ s := (closure r hr l hl).resolve_right (fun h => h.elim off.1 off.2)
  have center : h ∈ s := by
    by_cases same : v₀ = h
    · exact same ▸ hv₀
    obtain ⟨r,hr,l,hl,m,hm,a,b,_⟩ := spans v₀ (layout.2.2.2.2.1 hv₀) v₀off same
    have used : r ∈ localRows f s := TwoTerminal.mem_local.mpr ⟨hr,m,hm,b.symm ▸ hv₀⟩
    exact a ▸ inS used hl (a.symm ▸ hOff)
  intro v hv off
  by_cases same : v = h
  · exact same.symm ▸ center
  obtain ⟨r,hr,l,hl,m,hm,a,b,_⟩ := spans v hv off same
  have used : r ∈ localRows f s := TwoTerminal.mem_local.mpr ⟨hr,l,hl,a.symm ▸ center⟩
  exact b ▸ inS used hm (b.symm ▸ off)

theorem has_away {e : Ends} {r : Row} (size : (DistinctSupports.support r).card = 3) :
    ∃ l ∈ r,Away e l.1 := by
  by_contra h
  have sub : DistinctSupports.support r ⊆ ({e.1,e.2} : Finset Nat) := by
    intro v seen
    obtain ⟨l,hl,rfl⟩ := DistinctSupports.support_mem.mp seen
    by_cases off : Away e l.1
    · exact (h ⟨l,hl,off⟩).elim
    · by_cases first : l.1 = e.1
      · simp [first]
      · have second : l.1 = e.2 := by
          by_contra second
          exact off ⟨first,second⟩
        simp [second]
  have cap := Finset.card_le_card sub
  rw [size] at cap
  have bound := DistinctSupports.card_pair e.1 e.2
  omega

theorem local_all {f : CNF Nat} {e : Ends} {s : Names} (shape : Ternary f)
    (covers : ∀ v ∈ f.distinctVars,Away e v → v ∈ s) : localRows f s = f := by
  apply List.filter_eq_self.mpr
  intro r hr
  obtain ⟨l,hl,off⟩ := has_away (e := e) (shape r hr).2
  exact (TwoTerminal.touches_iff ..).mpr ⟨l,hl,covers l.1 (active hr hl) off⟩

private theorem restrict_keeps {f : CNF Nat} {r : Row} {v : Nat} {b : Bool}
    (hr : r ∈ f) (off : ∀ t ∈ r,t.1 ≠ v) : r ∈ f.restrict v b := by
  have absent (a : Bool) : (v,a) ∉ r := fun h => off (v,a) h rfl
  exact CNF.mem_restrict.mpr ⟨r,hr,absent b,List.filter_eq_self.mpr (fun t ht => by
    have diff : t ≠ (v,!b) := fun eq => absent (!b) (eq ▸ ht)
    simp [diff])⟩

theorem pinned_keeps {f : CNF Nat} {e : Ends} {s : Names} {r : Row} (x y : Bool)
    (hr : r ∈ localRows f s) (off : ∀ t ∈ r,Away e t.1) : r ∈ specification f e s x y :=
  restrict_keeps (restrict_keeps hr (fun t ht => (off t ht).1)) (fun t ht => (off t ht).2)

theorem pinned_width {f : CNF Nat} {e : Ends} {s : Names} (x y : Bool) (shape : Ternary f) :
    ∀ r ∈ specification f e s x y,r.length ≤ 3 := by
  intro r hr
  obtain ⟨r₁,h₁,_,rfl⟩ := CNF.mem_restrict.mp hr
  obtain ⟨r₀,h₀,_,rfl⟩ := CNF.mem_restrict.mp h₁
  exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans
    (le_of_eq (shape _ (TwoTerminal.mem_local.mp h₀).1).1))

theorem pinned_no_empty {f : CNF Nat} {e : Ends} {s : Names} (x y : Bool) (shape : Ternary f) :
    ([] : Row) ∉ specification f e s x y := by
  intro seen
  obtain ⟨r₁,h₁,_,same⟩ := CNF.mem_restrict.mp seen
  obtain ⟨r₀,h₀,_,rfl⟩ := CNF.mem_restrict.mp h₁
  obtain ⟨l,hl,off⟩ := has_away (e := e) (shape _ (TwoTerminal.mem_local.mp h₀).1).2
  have lessLeft : l ≠ (e.1,!x) := fun eq => off.1 (congrArg Prod.fst eq)
  have lessRight : l ≠ (e.2,!y) := fun eq => off.2 (congrArg Prod.fst eq)
  have appears : l ∈ (r₀.filter fun l => Decidable.decide (l ≠ (e.1,!x))).filter
      (fun l => Decidable.decide (l ≠ (e.2,!y))) := by simp [List.mem_filter,hl,lessLeft,lessRight]
  rw [same] at appears
  exact List.not_mem_nil appears

theorem scopes_whole {f : CNF Nat} {h : Nat}
    (noEmpty : ([] : Row) ∉ f)
    (joins : ∀ v ∈ f.distinctVars,v ≠ h →
      ∃ r ∈ f,∃ l ∈ r,∃ m ∈ r,l.1 = h ∧ m.1 = v) :
    ∀ q ∈ scopes f,q.1 = f := by
  intro q used
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp used
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hz)
  change localRows f (Component.zone (f ++ []) (Component.links (f ++ [])) v) = f
  simp only [Component.union,List.append_nil] at hv
  simp only [List.append_nil]
  let z := Component.zone f (Component.links f) v
  have source : v ∈ z := Component.zone_seed hv
  have center : h ∈ z := by
    by_cases same : v = h
    · exact same ▸ source
    obtain ⟨r,hr,l,hl,m,hm,atL,atM⟩ := joins v hv same
    exact atL ▸ Component.zone_holds_row hr hm hl (atM.symm ▸ source)
  have covers (u : Nat) (hu : u ∈ f.distinctVars) : u ∈ z := by
    by_cases same : u = h
    · exact same.symm ▸ center
    obtain ⟨r,hr,l,hl,m,hm,atL,atM⟩ := joins u hu same
    exact atM ▸ Component.zone_holds_row hr hl hm (atL.symm ▸ center)
  apply List.filter_eq_self.mpr
  intro r hr
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (fun eq => noEmpty (eq ▸ hr))
  exact (TwoTerminal.touches_iff ..).mpr ⟨l,hl,covers l.1 (active hr hl)⟩

private theorem phase_none {f : CNF Nat} {h : Nat} (shape : Ternary f) {q : Region}
    (layout : TwoTerminal.Allowed f q.2.length q.1 q.2)
    (hOff : Away q.1 h) (spans : Spans f q.1 h) (misses : Misses f q.1)
    (p : Bool × Bool) :
    phase (f,q) p = none := by
  let g := specification f q.1 q.2 p.1 p.2
  have locals := local_all shape (interior_all hOff spans layout)
  have keeps {r : Row} (hr : r ∈ f) (off : ∀ t ∈ r,Away q.1 t.1) : r ∈ g :=
    pinned_keeps p.1 p.2 (by rwa [locals]) off
  have nil := pinned_no_empty (e := q.1) (s := q.2) p.1 p.2 shape
  have joins (v : Nat) (used : v ∈ g.distinctVars) (diff : v ≠ h) :
      ∃ r ∈ g,∃ l ∈ r,∃ m ∈ r,l.1 = h ∧ m.1 = v := by
    have inside := TwoTerminal.specification_vars layout.2.2.2.2.2.2 p.1 p.2 used
    have away : Away q.1 v :=
      ⟨fun eq => layout.2.1 (eq ▸ inside),fun eq => layout.2.2.1 (eq ▸ inside)⟩
    obtain ⟨r,hr,l,hl,m,hm,a,b,off⟩ := spans v (layout.2.2.2.2.1 inside) away diff
    exact ⟨r,keeps hr off,l,hl,m,hm,a,b⟩
  have noHit : ¬ ∃ v,Hits g v := by
    rintro ⟨v,hit⟩
    obtain ⟨r,hr,miss,off⟩ := misses v
    exact miss (hit r (keeps hr off) (by rw [(shape r hr).1]; decide))
  have noneLeaf : leaf g = none := by
    cases result : leaf g with
    | none => rfl
    | some b =>
      exact (noHit ((leaf_decides_iff (pinned_width p.1 p.2 shape)).mp (by rw [result]; rfl))).elim
  obtain ⟨r,hr,_,off⟩ := misses h
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil r (by
    intro eq
    have len := (shape r hr).1
    rw [eq] at len
    contradiction)
  have used := active (keeps hr off) hl
  have present : scopes g ≠ [] := by
    have hz := Component.zone_in_zones (f := Component.union (g,[])) (u := l.1)
      (by simpa [Component.union] using used)
    have yes : Component.slice (g,[]) _ ∈ scopes g := List.mem_map_of_mem hz
    intro eq
    rw [eq] at yes
    exact List.not_mem_nil yes
  have scanAll : ∀ v ∈ scan g,v = none := by
    intro v mem
    obtain ⟨piece,hp,rfl⟩ := List.mem_map.mp mem
    rw [scopes_whole nil joins piece hp,noneLeaf]
  have first : (scan g).contains (some false) = false := Bool.eq_false_iff.mpr fun yes =>
    by have bad := scanAll _ (List.contains_iff_mem.mp yes); contradiction
  have later : (scan g).all (· == some true) = false := Bool.eq_false_iff.mpr fun yes => by
    obtain ⟨piece,hp⟩ := List.exists_mem_of_ne_nil _ present
    have offered := List.mem_map_of_mem (f := fun pr : Unate.Phases => leaf pr.1) hp
    have same := scanAll _ offered
    have ok := List.all_eq_true.mp yes _ offered
    rw [same] at ok
    contradiction
  have empty : g.contains [] = false := by simpa using nil
  change evalPhase g = none
  simp only [evalPhase,empty,combine,first,later,Bool.false_eq_true,ite_false]

theorem select_none {f : CNF Nat} (shape : Ternary f)
    (robust : ∀ e : Ends,∃ h,Away e h ∧ Spans f e h ∧ Misses f e) : select f = none := by
  cases found : select f with
  | none => rfl
  | some d =>
    obtain ⟨layout,_,_,summary⟩ := selected_spec found
    obtain ⟨h,off,spans,misses⟩ := robust d.1.1
    have no : phase (f,d.1) (false,false) = none := phase_none shape layout off spans misses _
    dsimp only [summarize] at summary
    split at summary
    · rename_i ok
      have present : ((false,false),phase (f,d.1) (false,false)) ∈ table (f,d.1) :=
        List.mem_map_of_mem (TwoTerminal.bits_complete false false)
      have yes := List.all_eq_true.mp ok _ present
      simp [no] at yes
    · contradiction

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction

