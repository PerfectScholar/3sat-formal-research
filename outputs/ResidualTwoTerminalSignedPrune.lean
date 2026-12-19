import ResidualTransparentSingleton
import ResidualTwoTerminalSignedStructure

/-! Certified discovery and bulk deletion of the XOR outputs, from the CNF alone. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL TransparentSingleton

def leafNames (f : CNF Nat) : Names := (roots f).map leafName

def withoutSpokes (f : CNF Nat) (a b : Bool) : CNF Nat :=
  payload f ++ pinnedCopy (sourceName 0) a ++ pinnedCopy (sourceName 1) b

private theorem pinnedCopy_eval (v : Nat) (p : Bool) (σ : Nat → Bool) :
    (pinnedCopy v p).eval σ = true ↔ σ v = p := by
  cases p <;> cases h : σ v <;> cases bit : σ salt <;>
    simp only [pinnedCopy,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h,bit] <;> decide

theorem withoutSpokes_eval (f : CNF Nat) (a b : Bool) (σ : Nat → Bool) :
    (withoutSpokes f a b).eval σ = true ↔ f.eval (σ ∘ sourceName) = true ∧
      σ (sourceName 0) = a ∧ σ (sourceName 1) = b := by
  simp only [withoutSpokes,CNF.eval_append,Bool.and_eq_true,pinnedCopy_eval,payload_eval,and_assoc]

private theorem leaf_inj : Function.Injective leafName := by
  intro u v h
  unfold leafName at h
  omega

private theorem leaf_ne_root {f : CNF Nat} (v : Nat) {u : Nat} (hu : u ∈ roots f) : leafName v ≠ u := by
  rcases root_kind hu with rfl | ⟨x,rfl⟩
  · unfold leafName salt
    omega
  · unfold leafName sourceName
    omega

private theorem leaf_ne_anchor (v : Nat) : leafName v ≠ anchor := by
  unfold leafName anchor
  omega

private theorem pin_kind {v : Nat} {p : Bool} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ pinnedCopy v p) (hl : l ∈ r) : l.1 = v ∨ l.1 = salt := by
  simp only [pinnedCopy,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at hl <;>
    rcases hl with rfl | rfl <;> simp

private theorem leaves_avoid_pin (f : CNF Nat) {v : Nat} (hv : v ∈ roots f)
    {p : Bool} {r : Clause Nat} (hr : r ∈ pinnedCopy v p) {l : Literal Nat} (hl : l ∈ r) :
    l.1 ∉ leafNames f := by
  intro present
  obtain ⟨u,_,same⟩ := List.mem_map.mp present
  rcases pin_kind hr hl with onRoot | onSalt
  · exact leaf_ne_root u hv (same.trans onRoot)
  · exact leaf_ne_root u (by simp [roots] : salt ∈ roots f) (same.trans onSalt)

private theorem xor_leaf {v : Nat} {r : Clause Nat} (hr : r ∈ xorRows v) : ∃ b, (leafName v,b) ∈ r := by
  simp only [xorRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · exact ⟨false,by simp⟩
  · exact ⟨true,by simp⟩
  · exact ⟨true,by simp⟩
  · exact ⟨false,by simp⟩

theorem localRows_leaf {f : CNF Nat} (a b : Bool) {v : Nat} (hv : v ∈ roots f) (r : Clause Nat) :
    r ∈ localRows (phaseRows f a b) [leafName v] ↔ r ∈ xorRows v := by
  have listed : leafName v ∈ leafNames f := List.mem_map_of_mem hv
  constructor
  · rintro found
    obtain ⟨present,⟨l,hl,one⟩⟩ := mem_local.mp found
    have hit := List.mem_singleton.mp one
    rcases mem_phaseRows.mp present with core | left | right
    · rcases List.mem_append.mp core with plain | wire
      · exact (leaf_ne_root v (payload_kind plain hl) hit.symm).elim
      · obtain ⟨u,hu,hxor⟩ := List.mem_flatMap.mp wire
        rcases xor_kind hxor hl with atAnchor | atRoot | atLeaf
        · exact (leaf_ne_anchor v (hit.symm.trans atAnchor)).elim
        · exact (leaf_ne_root v hu (hit.symm.trans atRoot)).elim
        · have same := leaf_inj (hit.symm.trans atLeaf)
          exact same.symm ▸ hxor
    · exact (leaves_avoid_pin f (by simp [roots] : sourceName 0 ∈ roots f) left hl (hit.symm ▸ listed)).elim
    · exact (leaves_avoid_pin f (by simp [roots] : sourceName 1 ∈ roots f) right hl (hit.symm ▸ listed)).elim
  · intro hr
    obtain ⟨s,hl⟩ := xor_leaf hr
    exact mem_local.mpr ⟨spokes_in_phase f a b (spoke_mem hv hr),(leafName v,s),hl,by simp⟩

private theorem leaf_layout {f : CNF Nat} {v : Nat} (hv : v ∈ roots f) (a b : Bool) :
    Allowed (phaseRows f a b) 1 (v,anchor) [leafName v] ∧
      v ∈ (phaseRows f a b).distinctVars ∧ anchor ∈ (phaseRows f a b).distinctVars := by
  let r : Clause Nat := [(v,true),(anchor,true),(leafName v,false)]
  have listed : r ∈ phaseRows f a b := spokes_in_phase f a b (spoke_mem hv (by simp [r,xorRows]))
  have seen (l : Literal Nat) (hl : l ∈ r) : l.1 ∈ (phaseRows f a b).distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,listed,l.2,hl⟩)
  have diff : v ≠ anchor := by have low := root_lower hv; unfold anchor; omega
  refine ⟨⟨diff,?_,?_,by simp,?_,by simp,?_⟩,seen (v,true) (by simp [r]),seen (anchor,true) (by simp [r])⟩
  · intro eq
    exact leaf_ne_root v hv (List.mem_singleton.mp eq).symm
  · intro eq
    exact leaf_ne_anchor v (List.mem_singleton.mp eq).symm
  · intro u hu
    rw [List.mem_singleton.mp hu]
    exact seen (leafName v,false) (by simp [r])
  · intro row hr l hl
    rcases xor_kind ((localRows_leaf a b hv row).mp hr) hl with onAnchor | onRoot | onLeaf
    · exact .inr (.inr onAnchor)
    · exact .inr (.inl onRoot)
    · exact .inl (List.mem_singleton.mpr onLeaf)

theorem leaf_summary_empty {f : CNF Nat} {v : Nat} (hv : v ∈ roots f) (a b : Bool) :
    summary 1 (phaseRows f a b) (v,anchor) [leafName v] = [] := by
  obtain ⟨ok,_,_⟩ := leaf_layout hv a b
  have possible (x y : Bool) : Probe.scan 1 (specification (phaseRows f a b) (v,anchor) [leafName v] x y) = false := by
    apply (scan_false_iff_sat (specification_small ok x y)).mpr
    apply (specification_with_ports (q := ((v,anchor),[leafName v])) ok.1 x y).mpr
    let σ (w : Nat) := if w = v then x else if w = anchor then y else x != y
    have left : σ v = x := by simp [σ]
    have right : σ anchor = y := by simp [σ,Ne.symm ok.1]
    have gate : σ (leafName v) = (σ v != σ anchor) := by
      rw [left,right]
      simp [σ,leaf_ne_root v hv,leaf_ne_anchor v]
    have all := (xor_eval v σ).mpr gate
    refine ⟨σ,(CNF.eval_eq_true_iff ..).mpr ?_,left,right⟩
    exact fun r hr => (CNF.eval_eq_true_iff ..).mp all r ((localRows_leaf a b hv r).mp hr)
  simp [summary,possible]

theorem leaf_found {f : CNF Nat} {v : Nat} (hv : v ∈ roots f) (a b : Bool) :
    leafName v ∈ removedNames (phaseRows f a b) := by
  obtain ⟨ok,left,right⟩ := leaf_layout hv a b
  have seed : leafName v ∈ [leafName v] := by simp
  obtain ⟨listed,fits,sub⟩ := candidate_of_allowed left right ok seed
  have live := (flood_spec (k := 1) (border := (v,anchor)) (ok.2.2.2.2.1 seed)
    ⟨leaf_ne_root v hv,leaf_ne_anchor v⟩).1
  have one : (flood 1 (phaseRows f a b) (v,anchor) (leafName v)).length = 1 := by
    have atLeast := List.length_pos_of_mem live
    have atMost := fits.2.2.2.2.2.1
    omega
  obtain ⟨u,shape⟩ := List.length_eq_one_iff.mp one
  have same : u = leafName v := by
    have found : u ∈ flood 1 (phaseRows f a b) (v,anchor) (leafName v) := by simp [shape]
    exact List.mem_singleton.mp (sub found)
  exact removed_iff.mpr ⟨((v,anchor),[leafName v]),by simpa only [shape,same] using listed,
    ok,rfl,leaf_summary_empty hv a b⟩

private theorem outside_append (f g : CNF Nat) (ns : Names) :
    outsideRows (f ++ g) ns = outsideRows f ns ++ outsideRows g ns := by
  simp [outsideRows,List.filter_append]

theorem outside_leaves (f : CNF Nat) (a b : Bool) :
    outsideRows (phaseRows f a b) (leafNames f) = withoutSpokes f a b := by
  have keep (g : CNF Nat) (away : ∀ r ∈ g, ∀ l ∈ r, l.1 ∉ leafNames f) : outsideRows g (leafNames f) = g := by
    apply List.filter_eq_self.mpr
    intro r hr
    exact (List.mem_filter.mp (mem_outside.mpr ⟨hr,away r hr⟩)).2
  have payloadKept : outsideRows (payload f) (leafNames f) = payload f := by
    apply keep
    intro r hr l hl present
    obtain ⟨u,_,eq⟩ := List.mem_map.mp present
    exact leaf_ne_root u (payload_kind hr hl) eq
  have pinKept (v : Nat) (hv : v ∈ roots f) (p : Bool) : outsideRows (pinnedCopy v p) (leafNames f) = pinnedCopy v p :=
    keep _ (fun _ hr _ hl => leaves_avoid_pin f hv hr hl)
  have spokesGone : outsideRows (spokes f) (leafNames f) = [] := by
    by_contra h
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨member,away⟩ := mem_outside.mp hr
    obtain ⟨v,hv,edge⟩ := List.mem_flatMap.mp member
    obtain ⟨b,inside⟩ := xor_leaf edge
    exact away (leafName v,b) inside (List.mem_map_of_mem hv)
  simp [phaseRows,privateRows,outside_append,payloadKept,spokesGone,pinKept,
    show sourceName 0 ∈ roots f by simp [roots],show sourceName 1 ∈ roots f by simp [roots],withoutSpokes]

theorem prune_phase_eq (f : CNF Nat) (a b : Bool) : prune (phaseRows f a b) =
    outsideRows (withoutSpokes f a b) (removedNames (phaseRows f a b)) := by
  have sub : leafNames f ⊆ removedNames (phaseRows f a b) := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
    exact leaf_found hv a b
  rw [← outside_leaves f a b]
  unfold prune
  simp only [outsideRows,List.filter_filter]
  apply List.filter_congr
  intro r _
  cases removed : touches (removedNames (phaseRows f a b)) r
  · have kept : touches (leafNames f) r = false := Bool.eq_false_iff.mpr (by
      intro hit
      obtain ⟨l,hl,hin⟩ := (touches_iff _ _).mp hit
      have impossible := (touches_iff _ _).mpr ⟨l,hl,sub hin⟩
      simp [removed] at impossible)
    simp [kept]
  · simp

private theorem base_name {f : CNF Nat} {a b : Bool} {r : Clause Nat} {l : Literal Nat}
    (hr : r ∈ withoutSpokes f a b) (hl : l ∈ r) : l.1 ∈ roots f := by
  have pinned {v : Nat} {phase : Bool} (live : v ∈ roots f) (hr : r ∈ pinnedCopy v phase) : l.1 ∈ roots f := by
    rcases pin_kind hr hl with same | same
    · exact same.symm ▸ live
    · exact same.symm ▸ (show salt ∈ roots f by simp [roots])
  rcases List.mem_append.mp hr with early | last
  · rcases List.mem_append.mp early with body | left
    · exact payload_kind body hl
    · exact pinned (by simp [roots] : sourceName 0 ∈ roots f) left
  · exact pinned (by simp [roots] : sourceName 1 ∈ roots f) last

private theorem xor_local_root {f : CNF Nat} {v : Nat} (hv : v ∈ roots f) (a b : Bool) :
    xorRows v ⊆ localRows (phaseRows f a b) [v] := by
  intro r hr
  have found := spokes_in_phase f a b (spoke_mem hv hr)
  have seen : ∃ bit, (v,bit) ∈ r := by
    simp only [xorRows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;>
      exact ⟨_,List.mem_cons_self⟩
  obtain ⟨bit,hl⟩ := seen
  exact mem_local.mpr ⟨found,(v,bit),hl,by simp⟩

theorem deleted_base_row_true {f : CNF Nat} {a b : Bool} {r : Clause Nat}
    (base : r ∈ withoutSpokes f a b) (gone : r ∉ prune (phaseRows f a b)) (σ : Nat → Bool) :
    r.eval σ = true := by
  let g := phaseRows f a b
  have inG : r ∈ g := by
    have keep : r ∈ outsideRows g (leafNames f) := by rwa [outside_leaves]
    exact (mem_outside.mp keep).1
  obtain ⟨l,hl,dropped⟩ : ∃ l ∈ r, l.1 ∈ removedNames g := by
    by_contra no
    apply gone
    exact mem_outside.mpr ⟨inG,fun l hl seen => no ⟨l,hl,seen⟩⟩
  let v := l.1
  have root : v ∈ roots f := base_name base hl
  have hubAway : anchor ≠ v := by have low := root_lower root; unfold anchor; omega
  have leafAway := leaf_ne_root v root
  have separated := leaf_ne_anchor v
  obtain ⟨q,_,ok,_,_⟩ := removed_iff.mp dropped
  let line : Clause Nat := [(v,true),(anchor,true),(leafName v,false)]
  have inLocal : line ∈ localRows g [v] := xor_local_root root a b (by simp [line,xorRows])
  have end₀ : anchor = q.1.1 ∨ anchor = q.1.2 := by
    exact (ok.2.2.2.2.2.2 line inLocal (anchor,true) (by simp [line])).resolve_left
      (fun h => hubAway (List.mem_singleton.mp h))
  have end₁ : leafName v = q.1.1 ∨ leafName v = q.1.2 := by
    exact (ok.2.2.2.2.2.2 line inLocal (leafName v,false) (by simp [line])).resolve_left
      (fun h => leafAway (List.mem_singleton.mp h))
  have rLocal : r ∈ localRows g [v] := mem_local.mpr ⟨inG,l,hl,by simp [v]⟩
  have only (k : Literal Nat) (hk : k ∈ r) : k.1 = v := by
    have fromRoot := base_name base hk
    have awayHub : k.1 ≠ anchor := by have low := root_lower fromRoot; unfold anchor; omega
    have awayLeaf : k.1 ≠ leafName v := (leaf_ne_root v fromRoot).symm
    rcases ok.2.2.2.2.2.2 r rLocal k hk with within | boundary
    · exact List.mem_singleton.mp within
    · rcases end₀ with h | h <;> rcases end₁ with d | d <;> rcases boundary with t | t <;> omega
  let target (w : Nat) := if w = leafName v then σ v != σ anchor else σ w
  obtain ⟨w,agrees,model⟩ := removed_free dropped target
  have atHub : w anchor = σ anchor := by
    simpa [target,separated.symm] using agrees anchor (fun h => hubAway (List.mem_singleton.mp h))
  have atLeaf : w (leafName v) = (σ v != σ anchor) := by
    simpa [target] using agrees (leafName v) (fun h => leafAway (List.mem_singleton.mp h))
  have xor := (xor_eval v w).mp ((CNF.eval_eq_true_iff ..).mpr
    (fun c hc => (CNF.eval_eq_true_iff ..).mp model c (xor_local_root root a b hc)))
  rw [atLeaf,atHub] at xor
  have atRoot : w v = σ v := by
    cases h : σ anchor <;> simpa [h,eq_comm] using xor
  obtain ⟨k,hk,yes⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r rLocal)
  exact (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,by simpa only [Literal.eval,only k hk,atRoot] using yes⟩

theorem prune_phase_eval (f : CNF Nat) (a b : Bool) (σ : Nat → Bool) :
    (prune (phaseRows f a b)).eval σ = (withoutSpokes f a b).eval σ := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  constructor
  · intro model r base
    by_cases kept : r ∈ prune (phaseRows f a b)
    · exact model r kept
    · exact deleted_base_row_true base kept σ
  · intro model r kept
    apply model r
    rw [prune_phase_eq] at kept
    exact (mem_outside.mp kept).1

theorem prune_phase_removed_count (f : CNF Nat) (a b : Bool) :
    (prune (phaseRows f a b)).length + 4 * (roots f).length ≤ (phaseRows f a b).length := by
  have count : (spokes f).length = 4 * (roots f).length := by
    have rowSize : (fun v => (xorRows v).length) = (fun _ => 4) := rfl
    simp [spokes,List.length_flatMap,rowSize,List.map_const',Nat.mul_comm]
  have kept : (prune (phaseRows f a b)).length ≤ (withoutSpokes f a b).length := by
    rw [prune_phase_eq]
    exact List.length_filter_le _ _
  rw [← count]
  simp only [phaseRows,privateRows,withoutSpokes,List.length_append] at kept ⊢
  omega

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.leaf_found
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.prune_phase_eq
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.prune_phase_eval
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.prune_phase_removed_count
