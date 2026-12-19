import ResidualUnitBankAdaptiveSwitchStar
import ResidualSameScopeNative

/-! Same-scope groups with mixed signs. Adding internal rows preserves the
switch barrier even when every visible name has both polarities. -/
namespace CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SwitchBarrier.MixedCore

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Barrier (build UnitShape)
open TwoTerminal (localRows mem_local)
open CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases.DoublePhases.SharedTorso.SeedOverlay.CoveringPhases.Components (pieces)

set_option maxHeartbeats 1500000

def shell (s : Switch) : CNF Nat :=
  rows s ++ [[(s.1,true),(s.2.1,true),(s.2.2,false)],
    [(s.1,true),(s.2.1,false),(s.2.2,false)],[(s.1,false),(s.2.1,true),(s.2.2,false)]]

theorem shell_eval (s : Switch) (a : Nat → Bool) : (shell s).eval a = true ↔
    a s.1 = true ∧ a s.2.1 = true ∧ a s.2.2 = true := by
  cases hx : a s.1 <;> cases hy : a s.2.1 <;> cases hz : a s.2.2 <;>
    simp [shell,rows,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hx,hy,hz]

theorem shell_scope {s : Switch} {r : Clause Nat} (used : r ∈ shell s) :
    SameScopeTrim.scope r = names s := by
  simp only [shell,rows,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with (rfl | rfl | rfl | rfl) | (rfl | rfl | rfl) <;> rfl

private theorem shell_size {s : Switch} {r : Clause Nat} (used : r ∈ shell s) : r.length = 3 := by
  have eq := congrArg List.length (shell_scope used)
  simpa [SameScopeTrim.scope,names] using eq

private theorem shell_lit_name {s : Switch} {r : Clause Nat} (used : r ∈ shell s) {l : Literal Nat} (hit : l ∈ r) :
    l.1 ∈ names s := by
  rw [← shell_scope used]
  exact List.mem_map_of_mem hit

private theorem shell_first {s : Switch} {r : Clause Nat} (used : r ∈ shell s) :
    ∃ b : Bool,(s.1,b) ∈ r := by
  have seen : s.1 ∈ SameScopeTrim.scope r := by rw [shell_scope used]; simp [names]
  obtain ⟨⟨v,b⟩,hr,eq⟩ := List.mem_map.mp seen
  exact ⟨b,eq ▸ hr⟩

theorem shell_both_polarities {s : Switch} {v : Nat} (within : v ∈ names s) (b : Bool) :
    ∃ r ∈ shell s,(v,b) ∈ r := by
  cases b
  · simp only [names,List.mem_cons,List.not_mem_nil,or_false] at within
    rcases within with rfl | rfl | rfl
    · exact ⟨[(s.1,false),(s.2.1,true),(s.2.2,true)],by simp [shell,rows],by simp⟩
    · exact ⟨[(s.1,true),(s.2.1,false),(s.2.2,true)],by simp [shell,rows],by simp⟩
    · exact ⟨[(s.1,true),(s.2.1,true),(s.2.2,false)],by simp [shell],by simp⟩
  · refine ⟨[(s.1,true),(s.2.1,true),(s.2.2,true)],by simp [shell,rows],?_⟩
    simpa [names] using within

def hubSite (o n : Nat) : Switch := (o,(site o n).1,(site o n).2.1)

def sites (o n : Nat) : List Switch := hubSite o n :: (List.range n).map (site o)

def core (o n : Nat) : CNF Nat :=
  (sites o n).flatMap shell ++ (List.range n).map (link o)

private theorem site_mem {o n i : Nat} (hi : i < n) : site o i ∈ sites o n :=
  List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_range.mpr hi))

private theorem site_cases {o n : Nat} {s : Switch} : s ∈ sites o n ↔
    s = hubSite o n ∨ ∃ i < n,site o i = s := by
  simp [sites]

private theorem member_core {o n : Nat} {r : Clause Nat} :
    r ∈ core o n ↔ (∃ s ∈ sites o n,r ∈ shell s) ∨ ∃ i < n,link o i = r := by
  simp [core]

private theorem site_named_above {o n : Nat} {s : Switch} (hs : s ∈ sites o n) {v : Nat} (hv : v ∈ names s) :
    o ≤ v := by
  rcases site_cases.mp hs with rfl | ⟨i,_,rfl⟩ <;>
    simp only [names,hubSite,site,List.mem_cons,List.not_mem_nil,or_false] at hv <;> omega

private theorem hub_away {o n i v : Nat} (hi : i < n)
    (old : v ∈ names (hubSite o n)) (localName : v ∈ names (site o i)) : False := by
  simp only [names,hubSite,site,List.mem_cons,List.not_mem_nil,or_false] at old localName
  omega

private theorem site_names_distinct {o n : Nat} {s : Switch} (hs : s ∈ sites o n) : (names s).Nodup := by
  rcases site_cases.mp hs with rfl | ⟨i,_,rfl⟩
  · simp [hubSite,site,names]
    omega
  · exact site_distinct o i

private theorem link_literal {o i : Nat} {l : Literal Nat} (used : l ∈ link o i) :
    l.2 = true ∧ (l.1 = o ∨ l.1 ∈ names (site o i)) := by
  simp only [link,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> simp [names]

private theorem link_lit_model {o i : Nat} {l : Literal Nat} (used : l ∈ link o i) : above o l.1 = l.2 := by
  obtain ⟨bit,hub | siteName⟩ := link_literal used
  · rw [bit,hub]; simp [above]
  · rw [bit]
    exact decide_eq_true (site_named_above (site_mem (Nat.lt_succ_self i)) siteName)

theorem core_exact_three (o n : Nat) : (core o n).IsExactThreeDistinct := by
  intro r hr
  rcases member_core.mp hr with ⟨s,hs,used⟩ | ⟨i,_,rfl⟩
  · refine ⟨shell_size used,?_⟩
    change (SameScopeTrim.scope r).Nodup
    rw [shell_scope used]
    exact site_names_distinct hs
  · refine ⟨rfl,?_⟩
    simp [link,site]
    omega

theorem core_model (o n : Nat) : (core o n).eval (above o) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  rcases member_core.mp hr with ⟨s,hs,used⟩ | ⟨i,_,rfl⟩
  · have truth (v : Nat) (hit : v ∈ names s) : above o v = true :=
      decide_eq_true (site_named_above hs hit)
    have model := (shell_eval s (above o)).mpr
      ⟨truth _ (by simp [names]),truth _ (by simp [names]),truth _ (by simp [names])⟩
    exact (CNF.eval_eq_true_iff ..).mp model r used
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨(o,true),by simp [link],by simp [above]⟩

private theorem core_name_in_site {o n : Nat} {r : Clause Nat} (hr : r ∈ core o n)
    {l : Literal Nat} (used : l ∈ r) : ∃ s ∈ sites o n,l.1 ∈ names s := by
  rcases member_core.mp hr with ⟨s,hs,inShell⟩ | ⟨i,hi,rfl⟩
  · exact ⟨s,hs,shell_lit_name inShell used⟩
  · rcases (link_literal used).2 with hub | siteName
    · exact ⟨hubSite o n,List.mem_cons_self,by simp [names,hubSite,hub]⟩
    · exact ⟨site o i,site_mem hi,siteName⟩

theorem core_pure_fixed (o n : Nat) : PureSweep.sweep (core o n) = core o n := by
  apply List.filter_eq_self.mpr
  intro r hr
  apply List.all_eq_true.mpr
  intro l hl
  obtain ⟨s,hs,hv⟩ := core_name_in_site hr hl
  obtain ⟨t,ht,hbit⟩ := shell_both_polarities hv (!l.2)
  exact (PureSweep.occurs_iff ..).mpr ⟨t,member_core.mpr (Or.inl ⟨s,hs,ht⟩),hbit⟩

theorem core_protected {o n i : Nat} (hi : i < n) :
    Protected (above o) (core o n) (site o i) := by
  constructor
  · intro r hr
    exact member_core.mpr (Or.inl ⟨_,site_mem hi,List.mem_append_left _ hr⟩)
  · intro r hr ⟨l,hl,localVar⟩
    rcases member_core.mp hr with ⟨s,hs,inShell⟩ | ⟨j,_,rfl⟩
    · refine ⟨shell_size inShell,Or.inl ?_⟩
      rcases site_cases.mp hs with rfl | ⟨j,_,rfl⟩
      · exact (hub_away hi (shell_lit_name inShell hl) localVar).elim
      · have eq := site_disjoint (shell_lit_name inShell hl) localVar
        exact fun l hit => eq ▸ shell_lit_name inShell hit
    · exact ⟨rfl,Or.inr (fun _ hit => link_lit_model hit)⟩

theorem core_check_open {o n d : Nat} (few : d < n) : check d (core o n) = none := by
  have no := not_covered_of_many_switches (site o) (site_distinct o)
    (fun _ _ _ => site_disjoint) (above o) d (f := core o n) (active := Finset.range n)
    (by simpa using few) (core_model o n) (fun _ hi => core_protected (Finset.mem_range.mp hi))
  cases found : check d (core o n) with
  | none => rfl
  | some b => exact (no ((check_covered ..).mp (by simp [found]))).elim

theorem core_is_one_piece (o n : Nat) : ∃ p ∈ pieces (core o n),p.2 = core o n := by
  let f := core o n
  obtain ⟨r,hr,hbit⟩ := shell_both_polarities (s := hubSite o n) (v := o) (by simp [hubSite,names]) true
  have hub : o ∈ f.distinctVars := CNF.mem_distinctVars.mpr
    (CNF.mem_vars.mpr ⟨r,member_core.mpr (Or.inl ⟨_,List.mem_cons_self,hr⟩),true,hbit⟩)
  obtain ⟨b,listed,inGroup,_,_⟩ := ClosedComponentSqueeze.component_within hub hub
    (fun r hr l hl => CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(mem_local.mp hr).1,l.2,hl⟩))
  refine ⟨(b,localRows f b),List.mem_map_of_mem listed,?_⟩
  apply List.filter_eq_self.mpr
  intro t ht
  have connected (i : Nat) (hi : i < n) : (site o i).1 ∈ b := by
    have tracked : link o i ∈ localRows f b :=
      mem_local.mpr ⟨member_core.mpr (Or.inr ⟨i,hi,rfl⟩),(o,true),by simp [link],inGroup⟩
    exact ClosedComponentSqueeze.components_closed listed tracked (by simp [link] : ((site o i).1,true) ∈ link o i)
  have covered : t ∈ localRows f b := by
    rcases member_core.mp ht with ⟨s,hs,hit⟩ | ⟨i,_,rfl⟩
    · obtain ⟨bit,inT⟩ := shell_first hit
      rcases site_cases.mp hs with rfl | ⟨i,hi,rfl⟩
      · exact mem_local.mpr ⟨ht,(o,bit),inT,inGroup⟩
      · exact mem_local.mpr ⟨ht,((site o i).1,bit),inT,connected i hi⟩
    · exact mem_local.mpr ⟨ht,(o,true),by simp [link],inGroup⟩
  exact (List.mem_filter.mp covered).2


theorem core_group_closed (o n : Nat) (r : Clause Nat) :
    SameScopeTrim.MeetClosed (fun _ => true) (SameScopeTrim.group (core o n) r) := by
  let f := core o n
  let g := SameScopeTrim.group f r
  intro a b ha hb
  by_cases hits : ∃ s ∈ sites o n,∃ t ∈ shell s,t ∈ g
  · obtain ⟨s,hs,t,ht,there⟩ := hits
    have sameNames := SameScopeTrim.equalScope_exact.mp (List.mem_filter.mp there).2
    have inside (q : Clause Nat) (used : q ∈ shell s) : q ∈ g := by
      refine List.mem_filter.mpr ⟨member_core.mpr (Or.inl ⟨s,hs,used⟩),?_⟩
      apply SameScopeTrim.equalScope_exact.mpr
      intro v
      rw [shell_scope used,← shell_scope ht]
      exact sameNames v
    have allTrue (a : Nat → Bool) (ok : g.eval a = true) :
        ∀ v ∈ names s,a v = true := by
      have model : (shell s).eval a = true :=
        (CNF.eval_eq_true_iff ..).mpr (fun q hq => (CNF.eval_eq_true_iff ..).mp ok q (inside q hq))
      obtain ⟨first,second,third⟩ := (shell_eval s a).mp model
      intro v hv
      simp only [names,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl | rfl <;> assumption
    have keep : ∀ v ∈ g.vars, SameScopeTrim.meet (fun _ => true) a b v = a v := by
      intro v hv
      obtain ⟨q,hq,sign,used⟩ := CNF.mem_vars.mp hv
      have on : v ∈ SameScopeTrim.scope q := List.mem_map_of_mem used
      have inR := ((SameScopeTrim.equalScope_exact.mp (List.mem_filter.mp hq).2) v).mpr on
      have inT := (sameNames v).mp inR
      have inS : v ∈ names s := by rw [← shell_scope ht]; exact inT
      simp [SameScopeTrim.meet,allTrue a ha v inS]
    exact (CNF.eval_congr keep).trans ha
  · apply (CNF.eval_eq_true_iff ..).mpr
    intro q hq
    rcases member_core.mp (List.mem_filter.mp hq).1 with ⟨s,hs,inS⟩ | ⟨i,hi,rfl⟩
    · exact (hits ⟨s,hs,q,inS,hq⟩).elim
    · obtain ⟨l,used,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp ha _ hq)
      have bit := (link_literal used).1
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,used,by simp [SameScopeTrim.meet,bit,yes]⟩

theorem same_scope_solves_core (o n : Nat) : SameScopeTrim.run (core o n) = some true := by
  have width : ∀ r ∈ core o n,r.length ≤ 3 := fun r h => (core_exact_three o n r h).1.le
  have found := SameScopeTrim.run_of_common_orientation width ⟨fun _ => true,fun r _ => core_group_closed o n r⟩
  cases h : SameScopeTrim.run (core o n) with
  | none => simp [h] at found
  | some b =>
    have eq := (SameScopeTrim.run_exact h).mpr ⟨above o,core_model o n⟩
    simp [eq]

private theorem core_shift (n : Nat) :
    (core 0 n).map (fun r => r.map (fun l => (Barrier.shift l.1,l.2))) = core 3 n := by
  have onSite (i : Nat) :
      (shell (site 0 i)).map (fun r => r.map (fun l => (Barrier.shift l.1,l.2))) = shell (site 3 i) := by
    simp [shell,rows,site,Barrier.shift,Nat.add_comm,Nat.add_left_comm]
  have onHub :
      (shell (hubSite 0 n)).map (fun r => r.map (fun l => (Barrier.shift l.1,l.2))) = shell (hubSite 3 n) := by
    simp [shell,rows,hubSite,site,Barrier.shift,Nat.add_comm,Nat.add_left_comm]
  simp only [core,sites,List.flatMap_cons,List.map_append,List.map_flatMap,List.flatMap_map,onHub,onSite]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp [link,site,Barrier.shift,Nat.add_comm,Nat.add_left_comm]

private theorem raw_core (n : Nat) : fastObstruction (build (core 0 n)) = guards ++ core 3 n := by
  rw [UnitAnchor.Controls.obstruction_on_build (Barrier.build_unit_shape (core_exact_three 0 n))]
  change guards ++ (core 0 n).map (fun r => r.map (fun l => (Barrier.shift l.1,l.2))) = _
  rw [core_shift]

private theorem core_propagate (n : Nat) : (guards ++ core 3 n).unitPropagate = core 3 n := by
  apply propagate_guards
  · intro v hv
    obtain ⟨r,hr,sign,used⟩ := CNF.mem_vars.mp hv
    obtain ⟨s,hs,name⟩ := core_name_in_site hr used
    exact site_named_above hs name
  · exact CNF.findUnit?_eq_none_iff.mpr (fun r hr => by rw [(core_exact_three 3 n r hr).1]; decide)

private theorem guarded_core_unoriented {n : Nat} (positive : 0 < n) :
    ¬ Leaf (guards ++ core 3 n) := by
  apply Protected.not_leaf (a := above 3) (s := site 3 0) _ (site_distinct 3 0)
  have one := core_protected (o := 3) positive
  constructor
  · exact fun r hr => List.mem_append_right _ (one.retained hr)
  · intro r hr ⟨l,inside,used⟩
    rcases List.mem_append.mp hr with gate | inCore
    · have low : l.1 < 3 := by
        simp only [guards,List.mem_cons,List.not_mem_nil,or_false] at gate
        rcases gate with rfl | rfl | rfl <;>
          have same := List.mem_singleton.mp inside <;> rw [same] <;> decide
      have high := site_named_above (site_mem positive) used
      omega
    · exact one.incident r inCore ⟨l,inside,used⟩

private theorem core_nonempty (o n : Nat) : core o n ≠ [] := by
  intro empty
  have used : [(o,true),((hubSite o n).2.1,true),((hubSite o n).2.2,true)] ∈ core o n :=
    member_core.mpr (Or.inl ⟨hubSite o n,List.mem_cons_self,by simp [shell,rows,hubSite]⟩)
  simp [empty] at used

theorem bank_core_open_after_sweep {d n : Nat} (few : d < n) :
    solveWithSweep d (build (core 0 n)) = none := by
  have shape := Barrier.build_unit_shape (core_exact_three 0 n)
  have raw : leaf (guards ++ core 3 n) = none := by
    cases got : leaf (guards ++ core 3 n) with
    | none => rfl
    | some b =>
      exact (guarded_core_unoriented (Nat.zero_lt_of_lt few) ((leaf_covered _).mp (by simp [got]))).elim
  have open_ : components d (core 3 n) = none :=
    components_open_of_full_piece ⟨above 3,core_model 3 n⟩ (core_is_one_piece 3 n) (core_check_open few)
  simp [solveWithSweep,(fits_iff _).mpr shape,sweepAnswer,raw_core,core_propagate,
    core_pure_fixed,core_nonempty,solve,whole,raw,open_]

def solveByScope (fs : Banks) : Option Bool :=
  if fits fs then ((SameScopeTrim.run (fastObstruction fs).unitPropagate)).map (fun b => !b) else none

theorem solve_by_scope_exact {fs : Banks} {b : Bool} (found : solveByScope fs = some b) :
    UnitShape fs ∧ (b = true ↔ Barrier.Representable fs) := by
  unfold solveByScope at found
  split at found
  · rename_i ready
    have shape := (fits_iff _).mp ready
    obtain ⟨value,answer,rfl⟩ := Option.map_eq_some_iff.mp found
    have after : (fastObstruction fs).Satisfiable ↔ (Barrier.obstruction fs).Satisfiable :=
      exists_congr (fun a => by rw [fastObstruction_eval shape a])
    have wide : ∀ g ∈ fs,∀ r ∈ g,r.length ≤ 2 := fun g hg r hr => by rw [(shape g hg).2.1 r hr]; decide
    have decideFor := (SameScopeTrim.run_exact answer).trans ((CNF.satisfiable_unitPropagate_iff _).trans
      (after.trans ((Barrier.obstruction_exact shape).trans (not_congr (Barrier.reverse_iff_representable wide)))))
    have flip : (!value = true) ↔ ¬ (value = true) := by cases value <;> simp
    exact ⟨shape,flip.trans ((not_congr decideFor).trans not_not)⟩
  · simp at found

theorem solve_by_scope_poly : ComputableInPolyTime solveByScope Barrier.encBanks (encOption encBool) := by
  have source := SameScopeTrim.run_poly.comp (Probe.unit_poly.comp fastObstruction_poly)
  have reply := optionMapWithInput (f := fun (_ : Banks) b => !b) source
    (bool_not.comp (snd Barrier.encBanks encBool))
  exact fits_poly.ite reply (const none)

def solveWithScopes (d : Nat) (fs : Banks) : Option Bool :=
  (solveByScope fs).orElse (fun _ => solveWithSweep d fs)

theorem solve_with_scopes_exact {d : Nat} {fs : Banks} {b : Bool} (found : solveWithScopes d fs = some b) :
    UnitShape fs ∧ (b = true ↔ Barrier.Representable fs) := by
  cases h : solveByScope fs with
  | none => exact solve_with_sweep_exact (by simpa [solveWithScopes,h] using found)
  | some r => exact solve_by_scope_exact (by simpa [solveWithScopes,h] using found : solveByScope fs = some b)

theorem solve_with_scopes_retains {d : Nat} {fs : Banks} {b : Bool}
    (old : solveWithSweep d fs = some b) : solveWithScopes d fs = some b := by
  cases h : solveByScope fs with
  | none => simpa [solveWithScopes,h] using old
  | some c =>
    have same : c = b := Bool.eq_iff_iff.mpr
      ((solve_by_scope_exact h).2.trans (solve_with_sweep_exact old).2.symm)
    simp [solveWithScopes,h,same]

theorem solve_with_scopes_poly (d : Nat) :
    ComputableInPolyTime (solveWithScopes d) Barrier.encBanks (encOption encBool) :=
  BinaryTorsoPath.Mixed.orElse_poly solve_by_scope_poly (solve_with_sweep_poly d)

theorem bank_decided_by_scope (n : Nat) : solveByScope (build (core 0 n)) = some false := by
  have shape := Barrier.build_unit_shape (core_exact_three 0 n)
  simp [solveByScope,(fits_iff _).mpr shape,raw_core,core_propagate,same_scope_solves_core]

theorem bank_scope_strict_extension {d n : Nat} (few : d < n) :
    solveWithSweep d (build (core 0 n)) = none ∧ solveWithScopes 0 (build (core 0 n)) = some false :=
  ⟨bank_core_open_after_sweep few,by simp [solveWithScopes,bank_decided_by_scope]⟩

end CanonicalResidual.BinaryBankHull.UnitAnchor.Adaptive.SwitchBarrier.MixedCore
