
import ResidualPrivateWireRecovery
import ResidualChainPrivateOrientationWires

namespace CanonicalResidual.PrivateWireContraction.Recovery

open Cslib.Logic.PL
open PropagationRepair (opposite)
open SignedPropagationSubstitution (signedValue)
open ConflictTransversal.ClassRelaxation.SeparateRows (spread split wire original part oldPart)
open ChainMatching.Resource.PrivateTickets.MixedOrientation.Image (spread_inventory)
open TwoTerminal (localRows touches)

abbrev Signing := Nat → Nat × Bool

def recolor (s : Signing) (r : Clause Nat) : Clause Nat := r.reverse.map (SignedPropagationSubstitution.rename s)

def restoreCore (s : Signing) (g : CNF Nat) : CNF Nat :=
  g.map (List.map (fun l : Literal Nat => SignedPropagationSubstitution.rename s (original l.1,l.2)))

def blockOf (s : Signing) (p : Clause Nat × Nat) : Block where
  rows := (split p).map (recolor s)
  wires := (SignedPropagationSubstitution.rename s (wire p.2 0,true),SignedPropagationSubstitution.rename s (wire p.2 1,true))

def blocks (s : Signing) (g : CNF Nat) : List Block := g.zipIdx.map (blockOf s)

private def rawWires (g : CNF Nat) : List Nat :=
  g.zipIdx.flatMap fun p => [wire p.2 0,wire p.2 1]

private theorem original_inj : Function.Injective original := by
  intro x y h
  unfold original at h
  omega

private theorem wire_ne_original (i j v : Nat) : wire i j ≠ original v := by
  unfold wire original
  omega

private theorem raw_nodup (g : CNF Nat) : (rawWires g).Nodup := by
  have indices : (g.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _
  apply List.nodup_flatMap.mpr
  constructor
  · intro p _
    simp [wire]
  · apply (List.pairwise_map.mp indices).imp
    intro p q hd
    apply List.disjoint_left.mpr
    intro n left right
    change n ∈ [wire p.2 0,wire p.2 1] at left
    change n ∈ [wire q.2 0,wire q.2 1] at right
    simp only [List.mem_cons,List.not_mem_nil,or_false,wire] at left right
    rcases left with h | h <;> rcases right with h' | h' <;> omega

private theorem wires_live {g : CNF Nat} {p : Clause Nat × Nat} (used : p ∈ g.zipIdx) :
    wire p.2 0 ∈ (spread g).vars ∧ wire p.2 1 ∈ (spread g).vars := by
  refine ⟨CNF.mem_vars.mpr ⟨part p.1 0 ++ [(wire p.2 0,true)],?_,true,by simp⟩,
    CNF.mem_vars.mpr ⟨[(wire p.2 1,false)] ++ part p.1 2,?_,false,by simp⟩⟩
  · exact List.mem_flatMap.mpr ⟨p,used,by simp [split]⟩
  · exact List.mem_flatMap.mpr ⟨p,used,by simp [split]⟩

theorem original_live {g : CNF Nat} (width : ∀ r ∈ g, (r : Clause Nat).length ≤ 3)
    {v : Nat} (used : v ∈ g.vars) : original v ∈ (spread g).vars := by
  obtain ⟨r,hr,b,on⟩ := CNF.mem_vars.mp used
  have hit : (original v,b) ∈ (spread g).flatten := by
    apply (spread_inventory g width).mem_iff.mpr
    exact List.mem_append_left _ (List.mem_map_of_mem (f := fun l : Literal Nat => (original l.1,l.2))
      (List.mem_flatten.mpr ⟨r,hr,on⟩))
  obtain ⟨row,seen,lit⟩ := List.mem_flatten.mp hit
  exact CNF.mem_vars.mpr ⟨row,seen,b,lit⟩

private theorem rename_opp (s : Signing) (l : Literal Nat) :
    SignedPropagationSubstitution.rename s (opposite l) = opposite (SignedPropagationSubstitution.rename s l) := by
  obtain ⟨n,b⟩ := l
  cases b <;> cases key : (s n).2 <;> simp [SignedPropagationSubstitution.rename,opposite,signedValue,key]

private theorem old_arity (r : Clause Nat) (j : Nat) : (part r j).length ≤ 1 := by
  simp [part,oldPart,List.length_take]

private theorem reverse_one (r : Clause Nat) (h : r.length ≤ 1) : r.reverse = r := by
  cases r with
  | nil => rfl
  | cons a tail =>
    have lengthZero : tail.length = 0 := by simp only [List.length_cons] at h; omega
    rw [List.length_eq_zero_iff.mp lengthZero]
    rfl

private theorem part_join (r : Clause Nat) (h : r.length ≤ 3) :
    oldPart r 0 ++ oldPart r 1 ++ oldPart r 2 = r := by
  rcases r with _ | ⟨a,_ | ⟨b,_ | ⟨c,tail⟩⟩⟩ <;> try rfl
  have empty : tail.length = 0 := by simp only [List.length_cons] at h; omega
  rw [List.length_eq_zero_iff.mp empty]
  rfl

private theorem block_views {g : CNF Nat} {s : Signing}
    (inj : Set.InjOn (fun v => (s v).1) {v | v ∈ (spread g).vars})
    (width : ∀ r ∈ g, (r : Clause Nat).length ≤ 3) {p : Clause Nat × Nat} (used : p ∈ g.zipIdx) :
    let b := blockOf s p
    (incident b.rows b.wires = b.rows ∧ valid b.rows b.wires = true) ∧
      b.core = p.1.map (fun l : Literal Nat => SignedPropagationSubstitution.rename s (original l.1,l.2)) := by
  let q := (blockOf s p).wires
  let x := q.1
  let y := q.2
  let ext (j : Nat) := (part p.1 j).map (SignedPropagationSubstitution.rename s)
  have short (j : Nat) : (ext j).length ≤ 1 := by simpa [ext] using old_arity p.1 j
  have wg := wires_live used
  have apart : x.1 ≠ y.1 := by
    intro h
    have eq : wire p.2 0 = wire p.2 1 := inj wg.1 wg.2 h
    simp [wire] at eq
  have away (j : Nat) (l : Literal Nat) (h : l ∈ ext j) : (names q).contains l.1 = false := by
    obtain ⟨tagged,ht,rfl⟩ := List.mem_map.mp h
    obtain ⟨unTagged,hu,rfl⟩ := List.mem_map.mp ht
    have sub : oldPart p.1 j ⊆ p.1 :=
      List.Sublist.subset ((List.take_sublist ..).trans (List.drop_sublist ..))
    have live : unTagged.1 ∈ g.vars := CNF.mem_vars.mpr
      ⟨p.1,List.fst_mem_of_mem_zipIdx used,unTagged.2,sub hu⟩
    have hx : (s (original unTagged.1)).1 ≠ x.1 := fun eq =>
      wire_ne_original p.2 0 unTagged.1 (inj (original_live width live) wg.1 eq).symm
    have hy : (s (original unTagged.1)).1 ≠ y.1 := fun eq =>
      wire_ne_original p.2 1 unTagged.1 (inj (original_live width live) wg.2 eq).symm
    simp [names,show q.1 = x from rfl,show q.2 = y from rfl,SignedPropagationSubstitution.rename,hx,hy]
  have insidePart (j : Nat) : internal q (ext j) = [] :=
    List.filter_eq_nil_iff.mpr (fun l h => Bool.eq_false_iff.mp (away j l h))
  have outsidePart (j : Nat) : exterior q (ext j) = ext j :=
    List.filter_eq_self.mpr (fun l h => by rw [away j l h]; rfl)
  have renameFalse (n : Nat) : SignedPropagationSubstitution.rename s (n,false) =
      opposite (SignedPropagationSubstitution.rename s (n,true)) := rename_opp s (n,true)
  have normal : (blockOf s p).rows =
      [[x] ++ ext 0,[y] ++ ext 1 ++ [opposite x],ext 2 ++ [opposite y]] := by
    simp [blockOf,recolor,split,List.reverse_append,List.map_append,reverse_one _ (old_arity ..),
      ext,x,y,q,renameFalse]
  let l := [x] ++ ext 0
  let m := [y] ++ ext 1 ++ [opposite x]
  let r := ext 2 ++ [opposite y]
  have insideAppend (a b : Clause Nat) : internal q (a ++ b) = internal q a ++ internal q b :=
    List.filter_append ..
  have outsideAppend (a b : Clause Nat) : exterior q (a ++ b) = exterior q a ++ exterior q b :=
    List.filter_append ..
  have il : internal q l = [x] := by
    simp only [l,insideAppend,insidePart,List.append_nil]
    simp [internal,names,x]
  have im : internal q m = [y,opposite x] := by
    simp only [m,insideAppend,insidePart,List.append_nil]
    simp [internal,names,x,y,opposite]
  have ir : internal q r = [opposite y] := by
    simp only [r,insideAppend,insidePart,List.nil_append]
    simp [internal,names,y,opposite]
  have el : exterior q l = ext 0 := by
    simp only [l,outsideAppend,outsidePart]
    simp [exterior,names,x]
  have em : exterior q m = ext 1 := by
    simp only [m,outsideAppend,outsidePart]
    simp [exterior,names,x,y,opposite]
  have er : exterior q r = ext 2 := by
    simp only [r,outsideAppend,outsidePart]
    simp [exterior,names,y,opposite]
  have vis (row : Clause Nat) (h : internal q row ≠ []) : touches (names q) row = true := by
    obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨seen,inside⟩ := List.mem_filter.mp ha
    exact (TwoTerminal.touches_iff ..).mpr ⟨a,seen,List.contains_iff_mem.mp inside⟩
  have localEq : incident (blockOf s p).rows q = (blockOf s p).rows := by
    rw [show (blockOf s p).rows = [l,m,r] from normal]
    simp [incident,localRows,vis _ (by rw [il]; simp),vis _ (by rw [im]; simp),vis _ (by rw [ir]; simp)]
  refine ⟨⟨localEq,(valid_iff.mpr ?_)⟩,?_⟩
  · refine ⟨apart,by rw [localEq,normal]; rfl,?_,⟨l,by rw [localEq,normal]; simp [l],il⟩,
      ⟨m,by rw [localEq,normal]; simp [m],by
        change middle q m = true
        rw [middle,im,Bool.or_eq_true]
        exact .inr (beq_self_eq_true _)⟩,
      ⟨r,by rw [localEq,normal]; simp [r],ir⟩⟩
    intro row h
    rw [localEq,show (blockOf s p).rows = [l,m,r] from normal] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl | rfl
    · rw [el]; exact short 0
    · rw [em]; exact short 1
    · rw [er]; exact short 2
  · change ((blockOf s p).rows.flatMap (exterior q)) = _
    rw [show (blockOf s p).rows = [l,m,r] from normal]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,el,em,er]
    have whole := part_join p.1 (width _ (List.fst_mem_of_mem_zipIdx used))
    simpa only [ext,part,List.map_map,List.map_append,Function.comp_def,List.append_assoc] using
      congrArg (List.map (fun l : Literal Nat => SignedPropagationSubstitution.rename s (original l.1,l.2))) whole

theorem blocks_rows (s : Signing) (g : CNF Nat) :
    rows (blocks s g) = (spread g).map (recolor s) := by
  simp [rows,blocks,spread,blockOf,List.map_flatMap,List.flatMap_map]

private theorem blocks_inventory (s : Signing) (g : CNF Nat) :
    inventory (blocks s g) = (rawWires g).map (fun v => (s v).1) := by
  simp [inventory,blocks,rawWires,List.flatMap_map,List.map_flatMap,blockOf,names,SignedPropagationSubstitution.rename]

private theorem cores_eq {g : CNF Nat} {s : Signing}
    (inj : Set.InjOn (fun v => (s v).1) {v | v ∈ (spread g).vars})
    (width : ∀ r ∈ g, (r : Clause Nat).length ≤ 3) :
    cores (blocks s g) = restoreCore s g := by
  simp only [cores,blocks,List.map_map]
  conv_rhs => rw [restoreCore,← List.zipIdx_map_fst 0 g,List.map_map]
  exact List.map_congr_left (fun p hp => (block_views inj width hp).2)

private theorem restored_vars (s : Signing) (g : CNF Nat) :
    (restoreCore s g).vars = g.vars.map (fun v => (s (original v)).1) := by
  simp only [restoreCore,CNF.vars,List.map_flatten,List.map_map,Function.comp_def,SignedPropagationSubstitution.rename]

theorem signed_recovery {g : CNF Nat} {s : Signing}
    (width : ∀ r ∈ g, (r : Clause Nat).length ≤ 3)
    (count : ∀ n, g.vars.count n ≠ 2)
    (inj : Set.InjOn (fun v => (s v).1) {v | v ∈ (spread g).vars}) :
    (prepare ((spread g).map (recolor s))).Perm (restoreCore s g) := by
  have rawLive {n : Nat} (used : n ∈ rawWires g) : n ∈ (spread g).vars := by
    obtain ⟨p,hp,on⟩ := List.mem_flatMap.mp used
    obtain ⟨first,second⟩ := wires_live hp
    change n ∈ [wire p.2 0,wire p.2 1] at on
    simp only [List.mem_cons,List.not_mem_nil,or_false] at on
    rcases on with rfl | rfl <;> assumption
  have keyOn {u v : Nat} (hu : u ∈ g.vars) (hv : v ∈ g.vars)
      (same : (s (original u)).1 = (s (original v)).1) : u = v :=
    original_inj (inj (original_live width hu) (original_live width hv) same)
  have okay : Ready (blocks s g) [] := by
    refine ⟨?_,?_,?_,?_⟩
    · intro b h
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact (block_views inj width hp).1
    · rw [blocks_inventory]
      exact List.Nodup.map_on (fun _ hu _ hv eq => inj (rawLive hu) (rawLive hv) eq) (raw_nodup g)
    · simp only [List.append_nil,cores_eq inj width,blocks_inventory,restored_vars]
      apply List.disjoint_left.mpr
      intro n hn hn'
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hn
      obtain ⟨v,hv,matchName⟩ := List.mem_map.mp hn'
      have eq := inj (rawLive hk) (original_live width hv) matchName.symm
      obtain ⟨p,_,belongs⟩ := List.mem_flatMap.mp hk
      change k ∈ [wire p.2 0,wire p.2 1] at belongs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs
      rcases belongs with rfl | rfl
      · exact wire_ne_original _ 0 _ eq
      · exact wire_ne_original _ 1 _ eq
    · intro n h
      simp only [List.append_nil,cores_eq inj width,restored_vars] at h
      have seen : n ∈ g.vars.map (fun v => (s (original v)).1) := List.count_pos_iff.mp (by omega)
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp seen
      apply count v
      have namesMatch : (g.vars.map (fun v => (s (original v)).1)).count (s (original v)).1 =
          g.vars.count v := by
        simp only [List.count_eq_countP,List.countP_map]
        apply List.countP_congr
        intro u hu
        simp only [Function.comp_apply,beq_iff_eq]
        exact ⟨keyOn hu hv,fun same => by rw [same]⟩
      exact namesMatch.symm.trans h
  simpa only [List.append_nil,blocks_rows,cores_eq inj width] using recover okay

#print axioms signed_recovery

end CanonicalResidual.PrivateWireContraction.Recovery
