import ResidualBinaryTorsoTwoCutGuardsSweep

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.TwinCenters

open Cslib.Logic.PL
open PhaseJoin.Cofactor
open TwoTerminal (localRows mem_local)
open TwoTerminal.SignedIncidence.Components (atSeed seed_hit seed_catalogued discover discover_mem discover_nodup catalogue_ready catalogue_closed)
open Articulation.Contraction.Sweep (direct run run_eq_of_open_single_parts)

def anchors (q : Query) : List Nat := (q.2.1 :: q.2.2 :: q.1.distinctVars).dedup

theorem mem_anchors (q : Query) (v : Nat) :
    v ∈ anchors q ↔ v = q.2.1 ∨ v = q.2.2 ∨ v ∈ q.1.vars := by
  simp [anchors,CNF.mem_distinctVars]

def center (q : Query) : Nat := Cycle.fresh q.1 + q.2.1 + q.2.2

theorem anchor_lt_center {q : Query} {v : Nat} (h : v ∈ anchors q) : v < center q := by
  obtain rfl | rfl | old := (mem_anchors q v).mp h
  · unfold center Cycle.fresh
    omega
  · unfold center Cycle.fresh
    omega
  · have bound := Cycle.fresh_gt old
    unfold center
    omega

def setCenterBits (q : Query) (b : Bits) (a : Nat → Bool) (v : Nat) : Bool :=
  if v = center q then b.1 else if v = center q + 1 then b.2 else a v

theorem setCenterBits_left (q : Query) (b : Bits) (a : Nat → Bool) : setCenterBits q b a (center q) = b.1 := by
  simp [setCenterBits]

theorem setCenterBits_right (q : Query) (b : Bits) (a : Nat → Bool) :
    setCenterBits q b a (center q + 1) = b.2 := by
  simp [setCenterBits]

theorem setCenterBits_anchor (q : Query) (b : Bits) (a : Nat → Bool) {v : Nat} (hv : v ∈ anchors q) :
    setCenterBits q b a v = a v := by
  have lt := anchor_lt_center hv
  simp [setCenterBits,show v ≠ center q by omega,show v ≠ center q + 1 by omega]

def wire (h v : Nat) : Clause Nat := [(v,true),(h,true),(h+1,true)]

def wires (q : Query) : CNF Nat := (anchors q).map (wire (center q))

def reinforce (q : Query) : Query := (q.1 ++ wires q,q.2)

theorem wire_mem {q : Query} {v : Nat} (h : v ∈ anchors q) :
    wire (center q) v ∈ (reinforce q).1 := List.mem_append_right _ (List.mem_map_of_mem h)

theorem occurs_in_wire (h v : Nat) :
    (v,true) ∈ wire h v ∧ (h,true) ∈ wire h v ∧ (h+1,true) ∈ wire h v := by
  simp [wire]

theorem reinforce_width {q : Query} (wide : ∀ r ∈ q.1, r.length ≤ 3) :
    ∀ r ∈ (reinforce q).1, r.length ≤ 3 := by
  intro r hr
  rcases List.mem_append.mp hr with old | new
  · exact wide _ old
  · obtain ⟨v,_,rfl⟩ := List.mem_map.mp new
    change 3 ≤ 3
    exact le_rfl

theorem mem_reinforce (q : Query) (v : Nat) :
    v ∈ (reinforce q).1.vars ↔ v ∈ anchors q ∨ v = center q ∨ v = center q + 1 := by
  constructor
  · intro live
    obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp live
    rcases List.mem_append.mp hr with old | added
    · exact .inl ((mem_anchors ..).mpr (.inr (.inr (CNF.mem_vars.mpr ⟨r,old,b,hb⟩))))
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp added
      simp only [wire,List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with same | same | same
      · have eq : v = x := congrArg Prod.fst same
        exact .inl (by simpa only [eq] using hx)
      · exact .inr (.inl (congrArg Prod.fst same))
      · exact .inr (.inr (congrArg Prod.fst same))
  · intro h
    have anchor : q.2.1 ∈ anchors q := (mem_anchors ..).mpr (.inl rfl)
    rcases h with live | rfl | rfl
    · exact CNF.mem_vars.mpr ⟨_,wire_mem live,true,(occurs_in_wire ..).1⟩
    · exact CNF.mem_vars.mpr ⟨_,wire_mem anchor,true,(occurs_in_wire ..).2.1⟩
    · exact CNF.mem_vars.mpr ⟨_,wire_mem anchor,true,(occurs_in_wire ..).2.2⟩

theorem model_extension (q : Query) (a : Nat → Bool) :
    q.1.eval a = true ↔ ∃ m : Nat → Bool, (reinforce q).1.eval m = true ∧ ∀ v ∈ anchors q, m v = a v := by
  constructor
  · intro valid
    let m := setCenterBits q (true,true) a
    have agrees (v : Nat) (hv : v ∈ anchors q) : m v = a v := setCenterBits_anchor q _ a hv
    refine ⟨m,?_,agrees⟩
    change (q.1 ++ wires q).eval m = true
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨(CNF.eval_congr (fun v hv => agrees v ((mem_anchors ..).mpr (.inr (.inr hv))))).trans valid,?_⟩
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hr
    exact (Clause.eval_eq_true_iff ..).mpr ⟨(center q,true), (occurs_in_wire ..).2.1,
      by simp [m,setCenterBits_left]⟩
  · rintro ⟨m,valid,agrees⟩
    have both : (q.1.eval m && (wires q).eval m) = true := by
      simpa only [reinforce,CNF.eval_append] using valid
    have original := (Bool.and_eq_true_iff.mp both).1
    exact (CNF.eval_congr (fun v hv => agrees v ((mem_anchors ..).mpr (.inr (.inr hv))))).symm.trans original

theorem reinforce_admits (q : Query) (b : Bits) : admits (reinforce q) b ↔ admits q b := by
  constructor
  · rintro ⟨m,valid,x,y⟩
    exact ⟨m,(model_extension q m).mpr ⟨m,valid,fun _ _ => rfl⟩,x,y⟩
  · rintro ⟨a,valid,x,y⟩
    obtain ⟨m,hm,agrees⟩ := (model_extension q a).mp valid
    exact ⟨m,hm,(agrees _ ((mem_anchors ..).mpr (.inl rfl))).trans x,
      (agrees _ ((mem_anchors ..).mpr (.inr (.inl rfl)))).trans y⟩

theorem reinforce_sat (q : Query) : (reinforce q).1.Satisfiable ↔ q.1.Satisfiable := by
  constructor
  · rintro ⟨m,valid⟩
    exact ⟨m,(model_extension q m).mpr ⟨m,valid,fun _ _ => rfl⟩⟩
  · rintro ⟨a,valid⟩
    obtain ⟨m,hm,_⟩ := (model_extension q a).mp valid
    exact ⟨m,hm⟩

theorem wire_eval (h v : Nat) (a : Nat → Bool) :
    (wire h v).eval a = (a v || (a h || a (h+1))) := by
  simp [wire,Clause.eval_cons,Literal.eval]

def centerQuery (q : Query) : Query := ((reinforce q).1,(center q,center q+1))

private theorem extend_at_centers (q : Query) (b : Bits) (a : Nat → Bool) (ha : q.1.eval a = true)
    (enough : (b.1 || b.2) = true ∨ ∀ v ∈ anchors q, a v = true) : admits (centerQuery q) b := by
  let m := setCenterBits q b a
  have agrees (v : Nat) (hv : v ∈ anchors q) : m v = a v := setCenterBits_anchor q b a hv
  have x : m (center q) = b.1 := setCenterBits_left q b a
  have y : m (center q + 1) = b.2 := setCenterBits_right q b a
  refine ⟨m,?_,x,y⟩
  change (q.1 ++ wires q).eval m = true
  rw [CNF.eval_append,Bool.and_eq_true]
  refine ⟨(CNF.eval_congr (fun v hv => agrees v ((mem_anchors ..).mpr (.inr (.inr hv))))).trans ha,?_⟩
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
  rw [wire_eval,x,y,agrees v hv]
  rcases enough with hw | all
  · simp [hw]
  · simp [all v hv]

theorem center_profile (q : Query) (b : Bits) :
    admits (centerQuery q) b ↔ ((b.1 || b.2) = true ∧ q.1.Satisfiable) ∨ q.1.eval (fun _ => true) = true := by
  constructor
  · rintro ⟨m,h,x,y⟩
    change m (center q) = b.1 at x
    change m (center q + 1) = b.2 at y
    have both : (q.1.eval m && (wires q).eval m) = true := by
      simpa only [centerQuery,reinforce,CNF.eval_append] using h
    obtain ⟨base,pad⟩ := Bool.and_eq_true_iff.mp both
    cases good : (b.1 || b.2)
    · right
      refine (CNF.eval_congr ?_).trans base
      intro v hv
      have allowed : v ∈ anchors q := (mem_anchors ..).mpr (.inr (.inr hv))
      have each := (CNF.eval_eq_true_iff ..).mp pad (wire (center q) v) (List.mem_map_of_mem allowed)
      rw [wire_eval,x,y,good,Bool.or_false] at each
      exact each.symm
    · exact .inl ⟨rfl,⟨m,base⟩⟩
  · rintro (⟨nonzero,⟨a,ha⟩⟩ | constant)
    · exact extend_at_centers q b a ha (.inl nonzero)
    · exact extend_at_centers q b (fun _ => true) constant (.inr (fun _ _ => rfl))

theorem shares_wire {q : Query} {h v : Nat} (centerName : h = center q ∨ h = center q + 1)
    (live : v ∈ (reinforce q).1.vars) : ∃ r ∈ (reinforce q).1, (v,true) ∈ r ∧ (h,true) ∈ r := by
  have chooseCenter (x : Nat) : (h,true) ∈ wire (center q) x :=
    centerName.elim (fun eq => eq.symm ▸ (occurs_in_wire ..).2.1) (fun eq => eq.symm ▸ (occurs_in_wire ..).2.2)
  have root : q.2.1 ∈ anchors q := (mem_anchors ..).mpr (.inl rfl)
  rcases (mem_reinforce q v).mp live with old | rfl | rfl
  · exact ⟨_,wire_mem old,(occurs_in_wire ..).1,chooseCenter _⟩
  · exact ⟨_,wire_mem root,(occurs_in_wire ..).2.1,chooseCenter _⟩
  · exact ⟨_,wire_mem root,(occurs_in_wire ..).2.2,chooseCenter _⟩

theorem single_if_center_available_append (q : Query) (included : List Nat) (extra : CNF Nat)
    (sameVars : extra.vars ⊆ (reinforce q).1.vars) {h : Nat}
    (which : h = center q ∨ h = center q + 1) (alive : h ∈ included) :
    (discover ((reinforce q).1 ++ extra,included)).length ≤ 1 := by
  let input : Trim.Query := ((reinforce q).1 ++ extra,included)
  have oldCenter := (mem_reinforce ..).mpr (.inr which)
  have liveCenter : h ∈ input.1.vars := by
    change h ∈ ((reinforce q).1 ++ extra).vars
    rw [CNF.vars_append]
    exact List.mem_append_left _ oldCenter
  have activeCenter : h ∈ Blocks.active input :=
    Blocks.mem_active.mpr ⟨CNF.mem_distinctVars.mpr liveCenter,alive⟩
  have centerPart := seed_catalogued activeCenter
  have only (s : List Nat) (hs : s ∈ discover input) : s = atSeed input h := by
    obtain ⟨root,active,same⟩ := Blocks.block_cases (discover_mem.mp hs)
    have atRoot : root ∈ s := same ▸ seed_hit active
    have final : root ∈ ((reinforce q).1 ++ extra).vars := CNF.mem_distinctVars.mp (Blocks.mem_active.mp active).1
    rw [CNF.vars_append,List.mem_append] at final
    have present := final.elim id (fun hv => sameVars hv)
    obtain ⟨r,hr,via,seen⟩ := shares_wire which present
    have atCenter : h ∈ s := catalogue_closed (discover_mem.mp hs) r
      (mem_local.mpr ⟨List.mem_append_left _ hr,(root,true),via,atRoot⟩) (h,true) seen alive
    exact Blocks.overlap_equal (catalogue_ready input) (discover_mem.mp hs) centerPart atCenter (seed_hit activeCenter)
  exact (discover_nodup input).length_le_of_subset (fun s hs => List.mem_singleton.mpr (only s hs))

theorem single_if_center_available (q : Query) (included : List Nat) {h : Nat}
    (which : h = center q ∨ h = center q + 1) (alive : h ∈ included) :
    (discover ((reinforce q).1,included)).length ≤ 1 := by
  simpa only [List.append_nil] using
    single_if_center_available_append q included [] (by intro v h; exact (List.not_mem_nil h).elim) which alive

theorem single_parts_append (q : Query) (extra : CNF Nat) (sameVars : extra.vars ⊆ (reinforce q).1.vars)
    (deleted : Nat) : (Articulation.regions ((reinforce q).1 ++ extra,deleted)).length ≤ 1 := by
  let h := if deleted = center q then center q + 1 else center q
  have which : h = center q ∨ h = center q + 1 := by
    dsimp only [h]
    split <;> simp
  have survives : h ≠ deleted := by
    dsimp only [h]
    split <;> omega
  have live : h ∈ ((reinforce q).1 ++ extra).distinctVars := by
    rw [CNF.mem_distinctVars,CNF.vars_append]
    exact List.mem_append_left _ ((mem_reinforce ..).mpr (.inr which))
  exact single_if_center_available_append q _ extra sameVars which (List.mem_filter.mpr ⟨live,by simp [survives]⟩)

theorem single_parts (q : Query) (deleted : Nat) : (Articulation.regions ((reinforce q).1,deleted)).length ≤ 1 := by
  simpa only [List.append_nil] using single_parts_append q [] (by intro v h; exact (List.not_mem_nil h).elim) deleted

theorem single_at_ports (q : Query) : (regions (reinforce q)).length = 1 := by
  have left := anchor_lt_center (q := q) ((mem_anchors q q.2.1).mpr (.inl rfl))
  have right := anchor_lt_center (q := q) ((mem_anchors q q.2.2).mpr (.inr (.inl rfl)))
  have live : center q ∈ (reinforce q).1.distinctVars :=
    CNF.mem_distinctVars.mpr ((mem_reinforce ..).mpr (.inr (.inl rfl)))
  have included : center q ∈ (hidden (reinforce q)).2 :=
    (hidden_exact ..).mpr ⟨live,by change center q ≠ q.2.1; omega,by change center q ≠ q.2.2; omega⟩
  have atMost : (regions (reinforce q)).length ≤ 1 := single_if_center_available q _ (.inl rfl) included
  have hit : atSeed (hidden (reinforce q)) (center q) ∈ regions (reinforce q) :=
    discover_mem.mpr (seed_catalogued (Blocks.mem_active.mpr ⟨live,included⟩))
  have nonempty : regions (reinforce q) ≠ [] := fun nil => List.not_mem_nil (nil ▸ hit)
  have pos : 0 < (regions (reinforce q)).length := Nat.pos_of_ne_zero (fun zero => nonempty (List.length_eq_zero_iff.mp zero))
  omega

theorem fixed_when_open (q : Query) (h : direct (reinforce q).1 = none) :
    run (reinforce q).1 = (reinforce q).1 :=
  run_eq_of_open_single_parts h (fun v _ => single_parts q v)

theorem keeps_screen_when_open (q : Query) (different : Bool)
    (h : direct (reinforce (Guards.attach q different)).1 = none) :
    Guards.screen q.2 different ⊆ run (reinforce (Guards.attach q different)).1 := by
  rw [fixed_when_open _ h]
  intro r hr
  exact List.mem_append_left _ (List.mem_append_right _ hr)

end CanonicalResidual.BinaryTorsoPath.TwoCut.TwinCenters
