import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickIntervals

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem ordered_anchor_gap (D : Nat) (xs : List Int)
    (ordered : xs.Pairwise (fun x y => x+(D:Int)<y)) :
    xs.Nodup ∧ ∀ x∈xs,∀ y∈xs,x≠y → D<(x-y).natAbs := by
  constructor
  · apply ordered.imp
    intro a b e
    omega
  · induction xs with
    | nil => simp
    | cons a xs ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
      intro x hx y hy ne
      rcases List.mem_cons.mp hx with rfl | mx
      · rcases List.mem_cons.mp hy with rfl | my
        · exact False.elim (ne rfl)
        · have h := head y my
          omega
      · rcases List.mem_cons.mp hy with rfl | my
        · have h := head x mx
          omega
        · exact ih tail x mx y my ne

theorem thick_reach_width {rs : Ramps} {bs : Charges} {r : Ramp} (hr : r∈rs) (positive : 0<r.2)
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup) :
    (thickReach (2*r.1) (bs.map Prod.snd)).length≤(2*(rs.length+1))^2 := by
  let ps := thickReach (2*r.1) (bs.map Prod.snd)
  let xs := ps.map Prod.fst
  have valid := thick_reach_valid (2*r.1) (bs.map Prod.snd)
  have order : xs.Pairwise (fun x y => x+((2*r.1:Nat):Int)<y) := by
    apply List.pairwise_map.mpr
    apply valid.2.imp_of_mem
    intro p q hp hq eq
    have w := valid.1 p hp
    omega
  have gap := ordered_anchor_gap (2*r.1) xs order
  have reachable : ∀ x∈xs,x∈fieldValues (bs.map Prod.snd) := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact thick_reach_anchor (2*r.1) (bs.map Prod.snd) hp
  have count := separated_field_width hr positive fit unique xs gap.1 reachable gap.2
  simpa [xs,ps] using count

def cappedThickReach (D cap : Nat) : List Int → Option (List FieldInterval)
  | [] => if 1≤cap then some [(0,(D:Int))] else none
  | w::ws =>
    (cappedThickReach D cap ws).bind fun ps =>
      let out := thickExtend w ps
      if out.length≤cap then some out else none

theorem capped_thick_sound (D cap : Nat) (ws : List Int) {ps : List FieldInterval}
    (hit : cappedThickReach D cap ws=some ps) : ps=thickReach D ws ∧ ps.length≤cap := by
  induction ws generalizing ps with
  | nil =>
    by_cases h : 1≤cap
    · have eq : [(0,(D:Int))]=ps := by simpa [cappedThickReach,h] using hit
      rw [← eq]
      exact ⟨rfl,by simpa using h⟩
    · simp [cappedThickReach,h] at hit
  | cons w ws ih =>
    cases e : cappedThickReach D cap ws with
    | none => simp [cappedThickReach,e] at hit
    | some ys =>
      obtain ⟨eq,bound⟩ := ih e
      by_cases h : (thickExtend w ys).length≤cap
      · have read : thickExtend w ys=ps := by simpa [cappedThickReach,e,h] using hit
        rw [← read,eq]
        exact ⟨rfl,by rwa [← eq]⟩
      · simp [cappedThickReach,e,h] at hit

theorem capped_thick_complete {rs : Ramps} {bs : Charges} {r : Ramp} (hr : r∈rs) (positive : 0<r.2)
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup) :
    cappedThickReach (2*r.1) ((2*(rs.length+1))^2) (bs.map Prod.snd)=
      some (thickReach (2*r.1) (bs.map Prod.snd)) := by
  induction bs with
  | nil =>
    have cap : 1≤(2*(rs.length+1))^2 := by
      have h : 0<(2*(rs.length+1))^2 := by positivity
      omega
    simp [cappedThickReach,thickReach,cap]
  | cons d bs ih =>
    obtain ⟨away,rest⟩ := List.nodup_cons.mp unique
    have tail := ((sample_head_fit away).mp fit).1
    have e := ih tail rest
    have bound := thick_reach_width hr positive fit unique
    change cappedThickReach (2*r.1) ((2*(rs.length+1))^2) (d.2::bs.map Prod.snd)=_
    rw [cappedThickReach,e]
    simp only [Option.bind_some]
    exact ite_eq_left bound

def intervalHit (ps : List FieldInterval) (a b : Int) : Bool :=
  ps.any fun p => decide (p.1≤b) && decide (a≤p.2)

theorem interval_hit_exact (D : Nat) (ps : List FieldInterval) (valid : intervalListValid D ps)
    (a b : Int) (ordered : a≤b) :
    intervalHit ps a b=true ↔ ∃ x,intervalUnion ps x ∧ a≤x ∧ x≤b := by
  unfold intervalHit
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p,hp,yes⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq] at yes
    have width := valid.1 p hp
    let x := max a p.1
    refine ⟨x,⟨p,hp,le_max_right _ _,max_le yes.2 (by omega)⟩,le_max_left _ _,max_le ordered yes.1⟩
  · rintro ⟨x,⟨p,hp,lo,hi⟩,aLo,bHi⟩
    exact ⟨p,hp,by simp [show p.1≤b by omega,show a≤p.2 by omega]⟩

def wideFieldQuery (D cap : Nat) (ws : List Int) (a b : Int) : Option Bool :=
  if a+(D:Int)≤b then (cappedThickReach D cap ws).map fun ps => intervalHit ps (a+(D:Int)) b else none

theorem wide_field_query_decision (D cap : Nat) (ws : List Int) (a b : Int) {out : Bool}
    (hit : wideFieldQuery D cap ws a b=some out) :
    out=true ↔ ∃ h∈fieldValues ws,a≤h ∧ h≤b := by
  by_cases wide : a+(D:Int)≤b
  · cases e : cappedThickReach D cap ws with
    | none => simp [wideFieldQuery,wide,e] at hit
    | some ps =>
      have result : intervalHit ps (a+(D:Int)) b=out := by simpa [wideFieldQuery,wide,e] using hit
      have eq := (capped_thick_sound D cap ws e).1
      rw [← result,eq,interval_hit_exact D _ (thick_reach_valid D ws) _ _ wide]
      exact (wide_field_query D ws a b wide).symm
  · simp [wideFieldQuery,wide] at hit

theorem wide_field_query_complete {rs : Ramps} {bs : Charges} {r : Ramp} (hr : r∈rs) (positive : 0<r.2)
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup) (a b : Int) (wide : a+((2*r.1:Nat):Int)≤b) :
    ∃ out : Bool,wideFieldQuery (2*r.1) ((2*(rs.length+1))^2) (bs.map Prod.snd) a b=some out := by
  rw [wideFieldQuery,ite_eq_left wide,capped_thick_complete hr positive fit unique]
  exact ⟨_,rfl⟩

theorem thick_query_controls :
    wideFieldQuery 2 8 [2,4] 1 3=some true ∧
    wideFieldQuery 2 8 [2,4] 7 9=some false ∧
    wideFieldQuery 2 8 [2,4] 1 1=none ∧
    (cappedThickReach 2048 484 ((dyadicValues 10).map fun w => 2048+w)).isSome=true := by decide

#print axioms thick_reach_width
#print axioms capped_thick_complete
#print axioms wide_field_query_decision
#print axioms wide_field_query_complete
#print axioms thick_query_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

