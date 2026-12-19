import ResidualBinaryTorsoTwinCentersNative
import ResidualPureSweep

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.PairedCenters

open Cslib.Logic.PL
open TwoCut.TwinCenters (anchors center wire wire_eval occurs_in_wire anchor_lt_center mem_anchors setCenterBits
  setCenterBits_left setCenterBits_right setCenterBits_anchor)
open Articulation.Contraction.Sweep (direct run run_eq_of_open_single_parts)

def negative (q : Query) : CNF Nat := (TwinCenters.wires q).map Symmetric.flipped

def reinforce (q : Query) : Query := ((TwinCenters.reinforce q).1 ++ negative q,q.2)

def centerQuery (q : Query) : Query := ((reinforce q).1,(center q,center q+1))

theorem flip_twice (r : Clause Nat) : Symmetric.flipped (Symmetric.flipped r) = r := by
  induction r with
  | nil => rfl
  | cons l r ih =>
    obtain ⟨v,b⟩ := l
    cases b <;> change _ :: Symmetric.flipped (Symmetric.flipped r) = _ :: r <;> rw [ih] <;> rfl

private theorem flipped_vars (f : CNF Nat) : CNF.vars (f.map Symmetric.flipped) = f.vars := by
  have row (r : Clause Nat) : CNF.vars [Symmetric.flipped r] = CNF.vars [r] := by
    simp [CNF.vars,Symmetric.flipped,List.map_map,Function.comp_def,Std.Sat.Literal.negate]
  induction f with
  | nil => rfl
  | cons r rest ih =>
    change CNF.vars ([Symmetric.flipped r] ++ rest.map Symmetric.flipped) = CNF.vars ([r] ++ rest)
    rw [CNF.vars_append,CNF.vars_append,row,ih]

theorem negative_subset (q : Query) : (negative q).vars ⊆ (TwinCenters.reinforce q).1.vars := by
  rw [negative,flipped_vars]
  intro v hv
  change v ∈ (q.1 ++ TwinCenters.wires q).vars
  rw [CNF.vars_append]
  exact List.mem_append_right _ hv

theorem mem_reinforce (q : Query) (v : Nat) :
    v ∈ (reinforce q).1.vars ↔ v ∈ anchors q ∨ v = center q ∨ v = center q + 1 := by
  change v ∈ ((TwinCenters.reinforce q).1 ++ negative q).vars ↔ _
  rw [CNF.vars_append,List.mem_append]
  exact ⟨fun h => (TwinCenters.mem_reinforce q v).mp (h.elim id (fun hit => negative_subset q hit)),
    fun h => .inl ((TwinCenters.mem_reinforce q v).mpr h)⟩

theorem reinforce_width {q : Query} (wide : ∀ r ∈ q.1, r.length ≤ 3) :
    ∀ r ∈ (reinforce q).1, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with old | added
  · exact TwinCenters.reinforce_width wide r old
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp added
    rw [Symmetric.flipped,List.length_map]
    exact TwinCenters.reinforce_width wide s (List.mem_append_right _ hs)

private theorem paired_wire_mem {q : Query} {v : Nat} (h : v ∈ anchors q) :
    wire (center q) v ∈ (reinforce q).1 ∧ Symmetric.flipped (wire (center q) v) ∈ (reinforce q).1 :=
  ⟨List.mem_append_left _ (TwinCenters.wire_mem h),
    List.mem_append_right _ (List.mem_map_of_mem (List.mem_map_of_mem h))⟩

theorem all_names_both_signs (q : Query) : PureSweep.BothSigns (reinforce q).1 := by
  intro v hv b
  have existsWire : ∃ u ∈ anchors q, (v,true) ∈ wire (center q) u := by
    have root : q.2.1 ∈ anchors q := (mem_anchors ..).mpr (.inl rfl)
    rcases (mem_reinforce ..).mp hv with anchor | rfl | rfl
    · exact ⟨v,anchor,(occurs_in_wire ..).1⟩
    · exact ⟨q.2.1,root,(occurs_in_wire ..).2.1⟩
    · exact ⟨q.2.1,root,(occurs_in_wire ..).2.2⟩
  obtain ⟨u,hu,hv⟩ := existsWire
  cases b
  · exact ⟨_,(paired_wire_mem hu).2,List.mem_map_of_mem hv⟩
  · exact ⟨_,(paired_wire_mem hu).1,hv⟩

theorem positive_pure_sweep (q : Query) (h : PureSweep.BothSigns q.1) :
    PureSweep.sweep (TwinCenters.reinforce q).1 = q.1 := by
  have absent : PureSweep.occurs (TwinCenters.reinforce q).1 (center q,false) = false := by
    apply Bool.eq_false_iff.mpr
    rintro yes
    obtain ⟨r,hr,literal⟩ := (PureSweep.occurs_iff ..).mp yes
    rcases List.mem_append.mp hr with old | positive
    · have present := (mem_anchors q (center q)).mpr (.inr (.inr (CNF.mem_vars.mpr ⟨r,old,false,literal⟩)))
      exact (Nat.lt_irrefl _ (anchor_lt_center present))
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp positive
      simp [wire] at literal
  change ((q.1 ++ TwinCenters.wires q).filter (PureSweep.keep (TwinCenters.reinforce q).1)) = q.1
  rw [List.filter_append]
  have old : q.1.filter (PureSweep.keep (TwinCenters.reinforce q).1) = q.1 := by
    apply List.filter_eq_self.mpr
    intro r hr
    apply List.all_eq_true.mpr
    intro l hl
    obtain ⟨w,hw,other⟩ := h l.1 (CNF.mem_vars.mpr ⟨r,hr,l.2,hl⟩) (!l.2)
    exact (PureSweep.occurs_iff ..).mpr ⟨w,List.mem_append_left _ hw,other⟩
  have new : (TwinCenters.wires q).filter (PureSweep.keep (TwinCenters.reinforce q).1) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    intro kept
    have opposite := List.all_eq_true.mp kept (center q,true) (occurs_in_wire ..).2.1
    change PureSweep.occurs (TwinCenters.reinforce q).1 (center q,false) = true at opposite
    rw [absent] at opposite
    contradiction
  rw [old,new,List.append_nil]

theorem pure_fixed (q : Query) : PureSweep.prepare (reinforce q).1 = (reinforce q).1 := by
  exact Function.iterate_fixed (PureSweep.sweep_of_both (all_names_both_signs q)) _

theorem closed_append {f g : CNF Nat} (a : Symmetric.closed f = true) (b : Symmetric.closed g = true) :
    Symmetric.closed (f ++ g) = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply List.contains_iff_mem.mpr
  rcases List.mem_append.mp hr with left | right
  · exact List.mem_append_left _ (List.contains_iff_mem.mp (List.all_eq_true.mp a r left))
  · exact List.mem_append_right _ (List.contains_iff_mem.mp (List.all_eq_true.mp b r right))

theorem closed_reinforce (q : Query) (h : Symmetric.closed q.1 = true) : Symmetric.closed (reinforce q).1 = true := by
  apply List.all_eq_true.mpr
  intro r hr
  apply List.contains_iff_mem.mpr
  rcases List.mem_append.mp hr with oldOrPositive | negativeRow
  · rcases List.mem_append.mp oldOrPositive with old | positive
    · exact List.mem_append_left _ (List.mem_append_left _ (List.contains_iff_mem.mp (List.all_eq_true.mp h r old)))
    · exact List.mem_append_right _ (List.mem_map_of_mem positive)
  · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp negativeRow
    rw [flip_twice]
    exact List.mem_append_left _ (List.mem_append_right _ hs)

theorem single_parts (q : Query) (deleted : Nat) : (Articulation.regions ((reinforce q).1,deleted)).length ≤ 1 :=
  TwinCenters.single_parts_append q (negative q) (negative_subset q) deleted

theorem fixed_when_open (q : Query) (h : direct (reinforce q).1 = none) :
    run (reinforce q).1 = (reinforce q).1 :=
  run_eq_of_open_single_parts h (fun deleted _ => single_parts q deleted)

theorem keeps_screen_when_open (q : Query) (different : Bool)
    (h : direct (reinforce (Guards.attach q different)).1 = none) :
    Guards.screen q.2 different ⊆ run (reinforce (Guards.attach q different)).1 := by
  rw [fixed_when_open _ h]
  intro r hr
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hr))

theorem wire_pair_eval (h v : Nat) (a : Nat → Bool) :
    (wire h v).eval a = true ∧ (Symmetric.flipped (wire h v)).eval a = true ↔
      a h ≠ a (h+1) ∨ a v = !a h := by
  rw [Symmetric.flipped_eval,wire_eval,wire_eval]
  cases a h <;> cases a (h+1) <;> cases a v <;> simp

theorem eval_exact (q : Query) (a : Nat → Bool) :
    (reinforce q).1.eval a = true ↔ q.1.eval a = true ∧
      (a (center q) ≠ a (center q+1) ∨ ∀ v ∈ anchors q, a v = !a (center q)) := by
  constructor
  · intro h
    have model := (CNF.eval_eq_true_iff ..).mp h
    have base : q.1.eval a = true := (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      model r (List.mem_append_left _ (List.mem_append_left _ hr))
    refine ⟨base,?_⟩
    by_cases opposite : a (center q) ≠ a (center q+1)
    · exact .inl opposite
    · exact .inr (fun v hv =>
        ((wire_pair_eval (center q) v a).mp
          ⟨model _ (paired_wire_mem hv).1,model _ (paired_wire_mem hv).2⟩).resolve_left opposite)
  · rintro ⟨base,pads⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    rcases List.mem_append.mp hr with originalOrPositive | flipped
    · rcases List.mem_append.mp originalOrPositive with original | positive
      · exact (CNF.eval_eq_true_iff ..).mp base r original
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp positive
        exact ((wire_pair_eval (center q) v a).mpr (pads.imp id fun all => all v hv)).1
    · obtain ⟨s,hs,rfl⟩ := List.mem_map.mp flipped
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
      exact ((wire_pair_eval (center q) v a).mpr (pads.imp id fun all => all v hv)).2

private theorem extend_at_centers (q : Query) (b : Bits) (a : Nat → Bool) (ha : q.1.eval a = true)
    (enough : b.1 ≠ b.2 ∨ ∀ v ∈ anchors q, a v = !b.1) :
    ∃ m : Nat → Bool, (reinforce q).1.eval m = true ∧ m (center q) = b.1 ∧ m (center q+1) = b.2 ∧
      ∀ v ∈ anchors q, m v = a v := by
  let m := setCenterBits q b a
  have agrees (v : Nat) (hv : v ∈ anchors q) : m v = a v := setCenterBits_anchor q b a hv
  have x : m (center q) = b.1 := setCenterBits_left q b a
  have y : m (center q + 1) = b.2 := setCenterBits_right q b a
  refine ⟨m,(eval_exact q m).mpr ⟨?_,?_⟩,x,y,agrees⟩
  · exact (CNF.eval_congr (fun v hv => agrees v ((mem_anchors ..).mpr (.inr (.inr hv))))).trans ha
  · exact enough.imp (fun different => by simpa only [x,y] using different)
      (fun all v hv => by rw [agrees v hv,x]; exact all v hv)

theorem model_extension (q : Query) (a : Nat → Bool) :
    q.1.eval a = true ↔ ∃ m : Nat → Bool, (reinforce q).1.eval m = true ∧ ∀ v ∈ anchors q, m v = a v := by
  constructor
  · intro yes
    obtain ⟨m,valid,_,_,agrees⟩ := extend_at_centers q (false,true) a yes (.inl Bool.noConfusion)
    exact ⟨m,valid,agrees⟩
  · rintro ⟨m,valid,agrees⟩
    exact (CNF.eval_congr (fun v hv => agrees v ((mem_anchors ..).mpr (.inr (.inr hv))))).symm.trans
      ((eval_exact q m).mp valid).1

theorem reinforce_admits (q : Query) (b : Bits) : admits (reinforce q) b ↔ admits q b := by
  constructor
  · rintro ⟨m,valid,x,y⟩
    exact ⟨m,((eval_exact q m).mp valid).1,x,y⟩
  · rintro ⟨a,valid,x,y⟩
    obtain ⟨m,hm,agrees⟩ := (model_extension q a).mp valid
    exact ⟨m,hm,(agrees _ ((mem_anchors ..).mpr (.inl rfl))).trans x,
      (agrees _ ((mem_anchors ..).mpr (.inr (.inl rfl)))).trans y⟩

theorem reinforce_sat (q : Query) : (reinforce q).1.Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨m,valid⟩
    exact ⟨m,((eval_exact q m).mp valid).1⟩
  · rintro ⟨a,valid⟩
    obtain ⟨m,hm,_⟩ := (model_extension q a).mp valid
    exact ⟨m,hm⟩

theorem center_profile (q : Query) (b : Bits) : admits (centerQuery q) b ↔
    (if b.1 = b.2 then q.1.eval (fun _ => !b.1) = true else q.1.Satisfiable) := by
  constructor
  · rintro ⟨m,valid,x,y⟩
    change m (center q) = b.1 at x
    change m (center q+1) = b.2 at y
    obtain ⟨base,pad⟩ := (eval_exact q m).mp valid
    by_cases same : b.1 = b.2
    · rw [ite_eq_left same]
      rw [x,y] at pad
      have all := pad.resolve_left (fun notsame => notsame same)
      exact (CNF.eval_congr (fun v hv => all v ((mem_anchors ..).mpr (.inr (.inr hv))))).symm.trans base
    · rw [ite_eq_right same]
      exact ⟨m,base⟩
  · intro yes
    by_cases same : b.1 = b.2
    · rw [ite_eq_left same] at yes
      obtain ⟨m,valid,x,y,_⟩ := extend_at_centers q b (fun _ => !b.1) yes (.inr fun _ _ => rfl)
      exact ⟨m,valid,x,y⟩
    · rw [ite_eq_right same] at yes
      obtain ⟨a,base⟩ := yes
      obtain ⟨m,valid,x,y,_⟩ := extend_at_centers q b a base (.inl same)
      exact ⟨m,valid,x,y⟩

end CanonicalResidual.BinaryTorsoPath.TwoCut.PairedCenters
