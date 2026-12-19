import ResidualFanoOverlapPhaseFeedback

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback

open Cslib.Logic.PL
open Projection (packet equations)
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality

set_option maxHeartbeats 1600000

abbrev Holds (marks : Clause Nat) (a : Nat → Bool) : Prop := ∀ l ∈ marks,a l.1 = l.2

private theorem active_holds {ls : List Located} {marks : Clause Nat} {a : Nat → Bool}
    (pins : Holds marks a) (ties : ∀ p ∈ ls,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ ls,(packet p.1).eval a = true) :
    (activeRows (gateRows ls,marks)).eval a = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r seen
  obtain ⟨l,hl,hgate⟩ := active_mem.mp seen
  obtain ⟨p,hp,b,hlb,hr⟩ := gate_mem.mp hgate
  have pin := pins l hl
  change l = (p.2,b) at hlb
  rw [hlb] at pin
  have placed : a (anchor p.1) = b := (ties p hp).symm.trans pin
  have safe := ((packet_pairs p.1 a).mp (models p hp)).2
  rw [placed] at safe
  exact (CNF.eval_eq_true_iff ..).mp ((binaryBody_exact p.1 b a).mpr safe) r hr

theorem basis_sound {q : Base} {marks : Clause Nat} {a : Nat → Bool}
    (base : q.1.eval a = true) (ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ q.2,(packet p.1).eval a = true) (pins : Holds marks a) :
    (basis (plan q) marks).eval a = true := by
  have binaryBase : (HornHull.binaryPart q.1).eval a = true :=
    (CNF.eval_eq_true_iff ..).mpr (fun r hr => (CNF.eval_eq_true_iff ..).mp base r (List.mem_filter.mp hr).1)
  simp only [basis,CNF.eval_append,Bool.and_eq_true]
  exact ⟨⟨binaryBase,(units_exact _ _).mpr pins⟩,active_holds pins ties models⟩

private theorem step_sound {q : Base} {marks : Clause Nat} {a : Nat → Bool}
    (base : q.1.eval a = true) (ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ q.2,(packet p.1).eval a = true) (pins : Holds marks a) :
    Holds (step (plan q) marks) a := by
  have basisOk := basis_sound base ties models pins
  intro lit seen
  rcases Bool.or_eq_true_iff.mp (List.mem_filter.mp seen).2 with prior | derivation
  · exact pins lit (List.contains_iff_mem.mp prior)
  · exact (unitForced_exact (basis_binary (plan_binary q) marks) lit).mp derivation a basisOk

theorem close_sound {q : Base} {a : Nat → Bool} (base : q.1.eval a = true)
    (ties : ∀ p ∈ q.2,a p.2 = a (anchor p.1))
    (models : ∀ p ∈ q.2,(packet p.1).eval a = true) : Holds (close (plan q)) a := by
  unfold close
  generalize (plan q).1.2.length = n
  induction n with
  | zero => intro l used; exact (List.not_mem_nil used).elim
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact step_sound base ties models ih

theorem good_frame {outer : CNF Nat} {ss : List Site} {a : Nat → Bool}
    (outside : outer.eval a = true) (models : ∀ s ∈ ss,(packet s).eval a = true) :
    (frame (outer,locate ss)).eval a = true := by
  have model := (substitute_exact outer ss a).mpr ⟨outside,models⟩
  rw [substitute,CNF.eval_append,Bool.and_eq_true] at model
  exact model.1

private theorem build_packet {outer : CNF Nat} {ls : List Located} {a : Nat → Bool}
    (base : (frame (outer,ls)).eval a = true) {marks : Clause Nat}
    (unitsHold : (units marks).eval a = true)
    (clausesHold : (activeRows (gateRows ls,marks)).eval a = true)
    {p : Located} (hp : p ∈ ls) {b : Bool} (on : (p.2,b) ∈ marks) :
    (packet p.1).eval a = true := by
  have ⟨ties,eqs⟩ := frame_has_tie base hp
  have v : a (anchor p.1) = b := ties.symm.trans ((units_exact _ _).mp unitsHold _ on)
  have localModel : (binaryBody (p.1,b)).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    exact (CNF.eval_eq_true_iff ..).mp clausesHold r
      (active_mem.mpr ⟨(p.2,b),on,gate_mem.mpr ⟨p,hp,b,rfl,hr⟩⟩)
  apply (packet_pairs p.1 a).mpr
  exact ⟨eqs,by simpa only [v] using (binaryBody_exact p.1 b a).mp localModel⟩

theorem resolve_exact (outer : CNF Nat) (ss : List Site) (a : Nat → Bool) :
    (resolve (outer,locate ss)).eval a = true ↔ outer.eval a = true ∧ ∀ s ∈ ss,(packet s).eval a = true := by
  let ls := locate ss
  let b : Base := (frame (outer,ls),ls)
  let marks := close (plan b)
  change (render (b,gateRows ls,marks)).eval a = true ↔ _
  simp only [render,CNF.eval_append,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨base,unitsHold⟩,clausesHold⟩,unresolved⟩
    have outside := base
    change (outer ++ ls.flatMap tie).eval a = true at outside
    rw [CNF.eval_append,Bool.and_eq_true] at outside
    refine ⟨outside.1,?_⟩
    intro s hs
    let p : Located := (s,Batch.representative (network ss) (anchor s))
    have hp : p ∈ ls := located_iff.mpr ⟨hs,rfl⟩
    by_cases left : (p.2,false) ∈ marks
    · exact build_packet base unitsHold clausesHold hp left
    by_cases right : (p.2,true) ∈ marks
    · exact build_packet base unitsHold clausesHold hp right
    have live : p ∈ ls.filter (fun p => !(marks.contains (p.2,false) || marks.contains (p.2,true))) :=
      List.mem_filter.mpr ⟨hp,by simp [left,right]⟩
    exact (CNF.eval_flatMap_eq_true_iff ..).mp unresolved p live
  · rintro ⟨outside,models⟩
    have base := good_frame outside models
    have tied (p : Located) (hp : p ∈ ls) : a p.2 = a (anchor p.1) := (located_sound hp models).symm
    have on (p : Located) (hp : p ∈ ls) : (packet p.1).eval a = true := models _ (located_iff.mp hp).1
    have known : Holds marks a := close_sound (q := b) base tied on
    refine ⟨⟨⟨base,(units_exact _ _).mpr known⟩,active_holds known tied on⟩,?_⟩
    exact (CNF.eval_flatMap_eq_true_iff ..).mpr (fun p hp => on p (List.mem_filter.mp hp).1)

theorem prepare_eval (f : CNF Nat) (a : Nat → Bool) : (prepare f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  exact (resolve_exact _ _ _).trans ((Overlap.split_exact (fun _ => catalog_checked) a).symm)

theorem prepare_sat (f : CNF Nat) : (prepare f).Satisfiable ↔ f.Satisfiable :=
  exists_congr (fun a => by rw [prepare_eval])

theorem resolve_binary {q : Base} (outsideWidth : ∀ r ∈ q.1,r.length ≤ 2)
    (complete : ∀ p ∈ q.2,∃ b : Bool, (p.2,b) ∈ close (plan (frame q,q.2))) :
    ∀ r ∈ resolve q,r.length ≤ 2 := by
  intro r seen
  let marks := close (plan (frame q,q.2))
  change r ∈ frame q ++ units marks ++ activeRows (gateRows q.2,marks) ++ dormant (q.2,marks) at seen
  rcases List.mem_append.mp seen with resolved | unmarked
  · rcases List.mem_append.mp resolved with rest | paid
    · rcases List.mem_append.mp rest with extern | pin
      · rcases List.mem_append.mp extern with visible | joins
        · exact outsideWidth _ visible
        · obtain ⟨_,_,hit⟩ := List.mem_flatMap.mp joins
          exact tie_width hit
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp pin
        exact Nat.le_succ _
    · obtain ⟨l,_,hit⟩ := active_mem.mp paid
      obtain ⟨_,_,_,_,pair⟩ := gate_mem.mp hit
      exact binaryBody_width pair
  · obtain ⟨p,seen,_⟩ := List.mem_flatMap.mp unmarked
    obtain ⟨found,miss⟩ := List.mem_filter.mp seen
    obtain ⟨b,hb⟩ := complete p found
    change (p.2,b) ∈ marks at hb
    change (!(marks.contains (p.2,false) || marks.contains (p.2,true))) = true at miss
    cases b <;> simp [hb] at miss

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Phase.Feedback
