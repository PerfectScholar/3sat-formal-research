import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsComponents
import ResidualChoiceFrontierMajorityValueSplitTerminalCutPivotPadding

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports

open Merge (Arc Walk connected_exact)
open SignedSharing (Form Triple Source rowHolds)

def shifted (v : Nat) : Nat := v+4

def tether (v : Nat) : Triple := (1,0,shifted v)

def wire (q : Query) : Form :=
  [(2,shifted q.2.1,0),(shifted q.2.1,2,0),(3,shifted q.2.2,0),(shifted q.2.2,3,0)]

def joinNames (q : Query) : Names := q.2.1 :: q.2.2 :: Pivot.names q.1

def joined (q : Query) : Query :=
  ((q.1.map (Pivot.rename shifted) ++ wire q) ++ (joinNames q).map tether,2,3)

theorem wire_eq {x y z : Bool} (left : x = y ∨ x = z) (right : y = x ∨ y = z) : x = y := by
  rcases left with eq | off
  · exact eq
  · exact right.elim Eq.symm (fun on => off.trans on.symm)

theorem joined_pinned (q : Query) : Pinned (joined q) ↔ Pinned q := by
  constructor
  · rintro ⟨b,works,lo,hi⟩
    have wiring (r : Triple) (live : r ∈ wire q) : rowHolds r b :=
      works r (List.mem_append_left _ (List.mem_append_right _ live))
    have a := wire_eq (wiring (2,shifted q.2.1,0) (by simp [wire]))
      (wiring (shifted q.2.1,2,0) (by simp [wire]))
    have c := wire_eq (wiring (3,shifted q.2.2,0) (by simp [wire]))
      (wiring (shifted q.2.2,3,0) (by simp [wire]))
    refine ⟨fun v => b (shifted v),fun r hr => ?_,a.symm.trans lo,c.symm.trans hi⟩
    exact works _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hr)))
  · rintro ⟨b,works,lo,hi⟩
    let a (v : Nat) := if v = 2 then true else if v = 3 then false else b (v-4)
    have read (v : Nat) : a (shifted v) = b v := by
      simp [a,shifted]
    refine ⟨a,fun r used => ?_,rfl,rfl⟩
    rcases List.mem_append.mp used with old | leaf
    · rcases List.mem_append.mp old with original | tied
      · obtain ⟨r,live,rfl⟩ := List.mem_map.mp original
        simpa only [Pivot.rename,rowHolds,Prod.fst,Prod.snd,read] using works r live
      · simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at tied
        rcases tied with rfl | rfl | rfl | rfl
        · exact .inl (by change true = a (shifted q.2.1); rw [read]; exact lo.symm)
        · exact .inl (by change a (shifted q.2.1) = true; rwa [read])
        · exact .inl (by change false = a (shifted q.2.2); rw [read]; exact hi.symm)
        · exact .inl (by change a (shifted q.2.2) = false; rwa [read])
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp leaf
      exact .inl rfl

private theorem joined_names {q : Query} {x : Nat} (live : x ∈ Pivot.names (joined q).1) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ ∃ v ∈ joinNames q,x = shifted v := by
  obtain ⟨r,used,seen⟩ := List.mem_flatMap.mp live
  rcases List.mem_append.mp used with originalOrWire | leaf
  · rcases List.mem_append.mp originalOrWire with old | tied
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp old
      change x ∈ (Pivot.rowNames r).map shifted at seen
      obtain ⟨v,port,same⟩ := List.mem_map.mp seen
      exact .inr (.inr (.inr (.inr ⟨v,List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨r,hr,port⟩)),same.symm⟩)))
    · simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at tied
      rcases tied with rfl | rfl | rfl | rfl <;>
        simp only [Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at seen
      all_goals
        rcases seen with same | same | same
        all_goals
          first
          | exact .inl same
          | exact .inr (.inr (.inl same))
          | exact .inr (.inr (.inr (.inl same)))
          | exact .inr (.inr (.inr (.inr ⟨q.2.1,by simp [joinNames],same⟩)))
          | exact .inr (.inr (.inr (.inr ⟨q.2.2,by simp [joinNames],same⟩)))
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp leaf
    simp only [tether,Pivot.rowNames,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with same | same | same
    · exact .inr (.inl same)
    · exact .inl same
    · exact .inr (.inr (.inr (.inr ⟨v,hv,same⟩)))

private theorem tether_used {q : Query} {v : Nat} (live : v ∈ joinNames q) :
    tether v ∈ (joined q).1 := List.mem_append_right _ (List.mem_map_of_mem live)

private theorem withoutTwo_arc {q : Query} {a b : Nat}
    (link : Arc (primal (joined q).1) a b) (a₂ : a ≠ 2) (a₃ : a ≠ 3) (b₂ : b ≠ 2) (b₃ : b ≠ 3) :
    Arc (interiorGraph (joined q).1 (joined q).2) a b :=
  link.imp (fun h => Branch.mem_withoutVertex.mpr ⟨Branch.mem_withoutVertex.mpr ⟨h,a₂,b₂⟩,a₃,b₃⟩)
    (fun h => Branch.mem_withoutVertex.mpr ⟨Branch.mem_withoutVertex.mpr ⟨h,b₂,a₂⟩,b₃,a₃⟩)

theorem joined_connected (q : Query) {x : Nat} (live : x ∈ interiorNames (joined q).1 (joined q).2) :
    Walk (interiorGraph (joined q).1 (joined q).2) 0 x := by
  obtain ⟨used,not2,not3⟩ := mem_interiorNames.mp live
  rcases joined_names used with rfl | rfl | rfl | rfl | ⟨v,hv,rfl⟩
  · exact .refl
  · have seen := tether_used (q := q) (v := q.2.1) (List.mem_cons_self)
    have link := primal_link seen (x := 0) (y := 1) (by simp [tether,Pivot.rowNames]) (by simp [tether,Pivot.rowNames])
      (by decide)
    exact Relation.ReflTransGen.single (withoutTwo_arc link (by decide) (by decide) (by decide) (by decide))
  · exact (not2 rfl).elim
  · exact (not3 rfl).elim
  · have off : shifted v ≠ 0 := by unfold shifted; omega
    have link := primal_link (tether_used hv) (x := 0) (y := shifted v)
      (by simp [tether,Pivot.rowNames]) (by simp [tether,Pivot.rowNames]) off.symm
    have a : shifted v ≠ 2 := by unfold shifted; omega
    have b : shifted v ≠ 3 := by unfold shifted; omega
    exact Relation.ReflTransGen.single (withoutTwo_arc link (by decide) (by decide) a b)

theorem joined_single_part (q : Query) :
    parts (joined q).1 (joined q).2 = [interiorNames (joined q).1 (joined q).2] := by
  let src := joined q
  let keys := interiorNames src.1 src.2
  let g := interiorGraph src.1 src.2
  have hub : 0 ∈ keys := mem_interiorNames.mpr
    ⟨List.mem_flatMap.mpr ⟨tether q.2.1,tether_used List.mem_cons_self,by simp [tether,Pivot.rowNames]⟩,
      by change (0 : Nat) ≠ 2; decide,by change (0 : Nat) ≠ 3; decide⟩
  have floodAll (x : Nat) (hx : x ∈ keys) : flood g keys x = keys := by
    unfold flood
    apply List.filter_eq_self.mpr
    intro y hy
    exact (connected_exact ..).mpr
      ((walk_reverse (joined_connected q hx)).trans (joined_connected q hy))
  have unique (p : Names) (hp : p ∈ parts src.1 src.2) : p = keys := by
    obtain ⟨x,hx,eq⟩ := parts_exact.mp hp
    exact eq.symm.trans (floodAll x hx)
  have occurs : keys ∈ parts src.1 src.2 := parts_exact.mpr ⟨0,hub,floodAll 0 hub⟩
  have nodup : (parts src.1 src.2).Nodup := List.nodup_dedup _
  change parts src.1 src.2 = [keys]
  cases shape : parts src.1 src.2 with
  | nil => rw [shape] at occurs; exact (List.not_mem_nil occurs).elim
  | cons x xs =>
    have hx := unique x (by rw [shape]; exact List.mem_cons_self)
    subst x
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hy := unique y (by rw [shape]; simp)
      subst y
      rw [shape] at nodup
      exact ((List.nodup_cons.mp nodup).1 List.mem_cons_self).elim

theorem joined_full_body (q : Query) :
    body (joined q).1 (interiorNames (joined q).1 (joined q).2) = (joined q).1 := by
  apply List.filter_eq_self.mpr
  intro r used
  have interior (x : Nat) (inRow : x ∈ Pivot.rowNames r) (a : x ≠ 2) (b : x ≠ 3) :
      touches (interiorNames (joined q).1 (joined q).2) r = true :=
    (touches_exact ..).mpr ⟨x,inRow,mem_interiorNames.mpr ⟨List.mem_flatMap.mpr ⟨r,used,inRow⟩,a,b⟩⟩
  rcases List.mem_append.mp used with before | after
  · rcases List.mem_append.mp before with original | ties
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp original
      apply interior (shifted r.1) (by simp [Pivot.rename,Pivot.rowNames]) <;> unfold shifted <;> omega
    · simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at ties
      rcases ties with rfl | rfl | rfl | rfl <;>
        exact interior 0 (by simp [Pivot.rowNames]) (by decide) (by decide)
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp after
    exact interior 0 (by simp [tether,Pivot.rowNames]) (by decide) (by decide)

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports
