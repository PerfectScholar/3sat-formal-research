import ResidualPhaseCommonQuotient

namespace CanonicalResidual.ProjectionWidth.CommonQuotient

open Cslib.Logic.PL
open Unate (Phases)
open SignedPropagationSubstitution (signedValue)

set_option maxRecDepth 32768
set_option maxHeartbeats 350000

private def connected : Phases :=
  (rows 0 1 true ++ [[(0,true),(2,true)]],
   rows 0 1 true ++ [[(0,false),(2,true)]])

private theorem discover_from_hub (p : Phases)
    (spans : ∀ u ∈ active p, u ∈ Component.zone (Component.union p) (Component.links (Component.union p)) 0)
    (one : ((active p).map (fun _ => active p)).dedup = [active p])
    (kept : Component.slice p (active p) = p) :
    Component.discover p = [p] := by
  let f := Component.union p
  let z := Component.zone f (Component.links f)
  have all : z 0 = f.distinctVars := by
    unfold z Component.zone
    apply List.filter_eq_self.mpr
    intro u hu
    exact (List.mem_filter.mp (spans u hu)).2
  have same : f.distinctVars.map z = f.distinctVars.map (fun _ => f.distinctVars) := by
    apply List.map_congr_left
    intro u hu
    exact (Component.zone_eq_on_overlap (Component.zone_seed hu) (spans u hu)).trans all
  unfold Component.discover Component.zones
  change ((f.distinctVars.map z).dedup).map (Component.slice p) = _
  rw [same]
  change ((active p).map (fun _ => active p)).dedup.map (Component.slice p) = _
  rw [one,List.map_cons,List.map_nil,kept]

private theorem connected_discover : Component.discover connected = [connected] := by
  let f := Component.union connected
  have order : active connected = [0,1,2] := by decide +kernel
  have hub : 0 ∈ f.distinctVars := by decide +kernel
  refine discover_from_hub connected (fun u hu => ?_) (by rw [order]; decide +kernel) (by decide +kernel)
  rw [order] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl | rfl
  · exact Component.zone_seed hub
  · exact Component.zone_holds_row (f := f) (u := 0) (l := (0,false)) (m := (1,false))
      (r := [(0,false),(1,false)]) (by decide +kernel) (by simp) (by simp) (Component.zone_seed hub)
  · exact Component.zone_holds_row (f := f) (u := 0) (l := (0,true)) (m := (2,true))
      (r := [(0,true),(2,true)]) (by decide +kernel) (by simp) (by simp) (Component.zone_seed hub)

private theorem phase_witnesses :
    (∃ a, connected.1.eval a = true ∧ connected.2.eval a = false) ∧
    (∃ a, connected.2.eval a = true ∧ connected.1.eval a = false) := by
  exact ⟨⟨(· == 0),by decide +kernel,by decide +kernel⟩,⟨(· == 1),by decide +kernel,by decide +kernel⟩⟩

private theorem reaches_single (k : Nat) (unknown : Bool) (p : Phases) :
    Component.reaches k unknown [p] = Component.localAvailable k unknown p Component.full := by
  apply Bool.eq_iff_iff.mpr
  rw [Component.reaches,List.map_cons,List.map_nil,Component.fold_cons,Component.fold_nil,
    List.contains_iff_mem,Component.merge_spec]
  simp only [List.mem_singleton,exists_eq_left]
  have add_zero (f : Component.Flag) : Component.add f Component.zero = f := by
    rcases f with ⟨a,b⟩
    simp [Component.add,Component.zero]
  simp [add_zero,Component.table,Component.mem_flags]

private theorem literal_used {f : CNF Nat} {a b : Nat → Bool} (u : Nat)
    (same : ∀ v, v ≠ u → a v = b v)
    (yes : f.eval a = true) (no : f.eval b = false) : (u,a u) ∈ f.flatten := by
  classical
  by_contra absent
  have found : f.eval b = true := (CNF.eval_eq_true_iff ..).mpr (fun r hr => by
    obtain ⟨⟨v,s⟩,hl,good⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp yes r hr)
    have sign : a v = s := good
    have differs : v ≠ u := fun h => by
      subst v
      exact absent (List.mem_flatten.mpr ⟨r,hr,sign.symm ▸ hl⟩)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(v,s),hl,(same v differs).symm.trans sign⟩)
  rw [no] at found
  contradiction

private theorem connected_above_cap (shape : Implicate.Binary connected) :
    ¬ (Mixed.impure (Implicate.pair connected)).length ≤ 0 := by
  let p := Implicate.pair connected
  let a : Nat → Bool := fun v => v != 1
  let b : Nat → Bool := fun v => v != 0
  let off : Nat → Bool := fun v => v != 0 && v != 1
  let on : Nat → Bool := fun _ => true
  have ha (v : Nat) (hv : v ≠ 0) : a v = off v := by simp [a,off,hv]
  have hb (v : Nat) (hv : v ≠ 0) : b v = on v := by simp [b,on,hv]
  have left (v : Nat → Bool) : p.1.eval v = connected.1.eval v := (Implicate.pair_eval shape v).1
  have right (v : Nat → Bool) : p.2.eval v = connected.2.eval v := (Implicate.pair_eval shape v).2
  have posLeft : (0,true) ∈ p.1.flatten :=
    literal_used 0 ha (by rw [left]; decide +kernel) (by rw [left]; decide +kernel)
  have posRight : (0,true) ∈ p.2.flatten :=
    literal_used 0 ha (by rw [right]; decide +kernel) (by rw [right]; decide +kernel)
  have negLeft : (0,false) ∈ p.1.flatten :=
    literal_used 0 hb (by rw [left]; decide +kernel) (by rw [left]; decide +kernel)
  have found : 0 ∈ Mixed.impure p := Mixed.mem_impure.mpr
    ⟨(0,true), Mixed.mem_shared.mpr ⟨posLeft,posRight⟩,rfl,List.mem_append_left _ negLeft⟩
  intro cap
  exact (List.ne_nil_of_mem found) (List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero cap))

private theorem connected_declines :
    Component.recognize 0 connected = none := by
  have gate : Mixed.binary connected = true := by decide +kernel
  obtain ⟨⟨a,ha,_⟩,⟨b,hb,_⟩⟩ := phase_witnesses
  have both := (Component.both_exact ((Mixed.binary_spec connected).mp gate)).mpr
    ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  have over := connected_above_cap ((Mixed.binary_spec connected).mp gate)
  rw [Component.recognize,ite_eq_left gate,ite_eq_left both,connected_discover,List.map_cons,
    List.map_nil,Component.decidePrepared,reaches_single,reaches_single]
  simp [Component.localAvailable,Component.full,over]

private def reducedConnected : Phases :=
  ([[(0,false),(0,true)],[(0,true),(0,false)],[(0,true),(2,true)]],
   [[(0,false),(0,true)],[(0,true),(0,false)],[(0,false),(2,true)]])

private theorem connected_plan (shape : Implicate.Binary connected) :
    plan connected = [(0,(0,false)),(1,(0,true)),(2,(2,false))] := by
  have order : active connected = [0,1,2] := by decide +kernel
  have reflKey (v : Nat) : key connected v v false = true :=
    (key_exact shape v v false).mpr (fun _ _ => rfl)
  have link : related connected 1 0 = true := by
    have rel (a : Nat → Bool) (hm : Unate.model connected a) : a 1 = signedValue (a 0) true := by
      have h : (rows 0 1 true).eval a = true := by
        rcases hm with left | right
        · simp only [connected,CNF.eval_append,Bool.and_eq_true] at left
          exact left.1
        · simp only [connected,CNF.eval_append,Bool.and_eq_true] at right
          exact right.1
      have values := (rows_eval a 0 1 true).mp h
      cases hx : a 0 <;> cases hy : a 1 <;> simp_all [signedValue]
    exact (related_exact shape 1 0).mpr ⟨true,rel⟩
  have no10 : key connected 1 0 false = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have bad := (key_exact shape 1 0 false).mp yes (· == 0) (Or.inl (by decide +kernel))
    exact Bool.false_ne_true bad
  have no20 : related connected 2 0 = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨b,claim⟩ := (related_exact shape 2 0).mp yes
    cases b with
    | false =>
      have bad := claim (· == 0) (Or.inl (by decide +kernel))
      exact Bool.false_ne_true bad
    | true =>
      have bad := claim (fun v => v == 0 || v == 2) (Or.inl (by decide +kernel))
      exact Bool.false_ne_true bad.symm
  have no21 : related connected 2 1 = false :=
    Bool.eq_false_iff.mpr (fun yes => Bool.eq_false_iff.mp no20 (related_trans shape yes link))
  have r0 : representative connected 0 = 0 := by simp [representative,order,related_self shape]
  have r1 : representative connected 1 = 0 := by simp [representative,order,link]
  have r2 : representative connected 2 = 2 := by
    simp [representative,order,no20,no21,related_self shape]
  simp [plan,order,choose,r0,r1,r2,reflKey,no10]

private theorem reduced_discover : Component.discover reducedConnected = [reducedConnected] := by
  let f := Component.union reducedConnected
  have order : active reducedConnected = [0,2] := by decide +kernel
  have hub : 0 ∈ f.distinctVars := by decide +kernel
  refine discover_from_hub reducedConnected (fun u hu => ?_) (by rw [order]; decide +kernel)
    (by decide +kernel)
  rw [order] at hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl | rfl
  · exact Component.zone_seed hub
  · exact Component.zone_holds_row (f := f) (u := 0) (l := (0,true)) (m := (2,true))
      (r := [(0,true),(2,true)]) (by decide +kernel) (by simp) (by simp) (Component.zone_seed hub)

private theorem reduced_accepted : Component.recognize 0 reducedConnected = some true := by
  have shape : Implicate.Binary reducedConnected := (Mixed.binary_spec _).mp (by decide +kernel)
  have cap : ∀ q ∈ Component.discover reducedConnected, (Mixed.impure (Implicate.pair q)).length ≤ 0 := by
    rw [reduced_discover]
    intro q hq
    cases List.mem_singleton.mp hq
    decide +kernel
  have width : Unate.WidthThree reducedConnected := by
    refine ⟨[],by simp,?_,?_⟩
    · intro v hv
      exact False.elim (List.not_mem_nil hv)
    intro a
    cases h0 : a 0 <;> cases h2 : a 2 <;>
      simp [reducedConnected,Unate.model,CNF.eval_cons,Clause.eval_cons,Literal.eval,h0,h2]
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp (Component.recognize_total shape cap)
  simpa only [(Component.recognize_exact hit).mpr width] using hit

theorem signed_merge_before_search :
    Component.discover connected = [connected] ∧
    (∃ a, connected.1.eval a = true ∧ connected.2.eval a = false) ∧
    (∃ a, connected.2.eval a = true ∧ connected.1.eval a = false) ∧
    Component.recognize 0 connected = none ∧
    reduce connected = reducedConnected ∧
    recognize 0 connected = some true := by
  have gate : Mixed.binary connected = true := by decide +kernel
  have prep : reduce connected = reducedConnected := by
    rw [reduce,connected_plan ((Mixed.binary_spec connected).mp gate)]
    decide +kernel
  exact ⟨connected_discover,phase_witnesses.1,phase_witnesses.2,connected_declines,prep,
    by rw [recognize,ite_eq_left gate,prep,reduced_accepted]⟩

private def opposed : Phases := (rows 0 1 false, rows 0 1 true)

private theorem opposed_binary : Implicate.Binary opposed := by
  apply (Mixed.binary_spec opposed).mp
  decide +kernel

private theorem opposed_unrelated : related opposed 0 1 = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨b,claim⟩ := (related_exact opposed_binary 0 1).mp yes
  cases b with
  | false =>
    have bad := claim (· == 0) (Or.inr (by decide +kernel))
    exact Bool.false_ne_true bad.symm
  | true =>
    have bad := claim (fun _ => false) (Or.inl (by decide +kernel))
    exact Bool.false_ne_true bad

private theorem opposed_distinct : representative opposed 0 ≠ representative opposed 1 := by
  have valid := representative_same (p := opposed) (u := 0) (v := 1) opposed_binary
    (by decide +kernel) (by decide +kernel)
  exact fun same => Bool.false_ne_true (opposed_unrelated.symm.trans (valid.mp same))

theorem one_phase_alias_is_insufficient :
    JointPivot.implies (opposed.1,rows 0 1 false) = true ∧ related opposed 0 1 = false ∧
    representative opposed 0 ≠ representative opposed 1 := by
  have own : JointPivot.implies (opposed.1,opposed.1) = true :=
    (JointPivot.implies_spec opposed.1 opposed.1 opposed_binary.1).mpr (fun _ h => h)
  exact ⟨own,opposed_unrelated,opposed_distinct⟩

end CanonicalResidual.ProjectionWidth.CommonQuotient

#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.signed_merge_before_search
#print axioms CanonicalResidual.ProjectionWidth.CommonQuotient.one_phase_alias_is_insufficient
