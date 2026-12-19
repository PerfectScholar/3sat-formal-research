import ResidualTwoPinChoiceChainsComplete
import ResidualTwoPinChoiceStructuralReach

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 8500
set_option maxHeartbeats 2700000

private def original (name : Position → Nat) (i : Axis) (l : Literal Nat) : Literal Nat :=
  (name (i,.orig l.1),l.2)

private def labelledPacket (name : Position → Nat) (i : Axis) (p : Clause Nat × Nat) : Packet :=
  ((name (i,.head p.2),name (i,.tail p.2)),
    original name i (read p.1 0),original name i (read p.1 1),original name i (read p.1 2))

def packetsOf (name : Position → Nat) (i : Axis) (f : CNF Nat) : List Packet :=
  f.zipIdx.map (labelledPacket name i)

private theorem pair_names (name : Position → Nat) (i : Axis) :
    pairAt (namesOf name) i = (name (i,.left),name (i,.right)) := by
  fin_cases i <;> rfl

private theorem heads_of (name : Position → Nat) (i : Axis) (f : CNF Nat) :
    heads (packetsOf name i f) = (List.range' 0 f.length).map (fun j => name (i,.head j)) := by
  rw [← List.zipIdx_map_snd 0 f]
  simp only [heads,packetsOf,List.map_map]
  rfl

private theorem tails_of (name : Position → Nat) (i : Axis) (f : CNF Nat) :
    tails (packetsOf name i f) = (List.range' 0 f.length).map (fun j => name (i,.tail j)) := by
  rw [← List.zipIdx_map_snd 0 f]
  simp only [tails,packetsOf,List.map_map]
  rfl

theorem packetsOf_source {name : Position → Nat} {i : Axis} {f : CNF Nat}
    (shape : f.IsExactThreeDistinct) :
    sourceRows (packetsOf name i f) = f.relabel (fun v => name (i,.orig v)) := by
  have useFirst : ∀ p ∈ f.zipIdx, p.1 ∈ f :=
    List.forall_mem_zipIdx'.mpr (fun _ within => List.getElem_mem within)
  calc
    sourceRows (packetsOf name i f) =
        f.zipIdx.map (fun p => p.1.relabel (fun v => name (i,.orig v))) := by
      simp only [sourceRows,packetsOf,List.map_map]
      apply List.map_congr_left
      intro p here
      obtain ⟨a,b,c,view,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (shape p.1 (useFirst p here))
      obtain ⟨r,k⟩ := p
      change r = [a,b,c] at view
      subst r
      rfl
    _ = _ := by
      change f.zipIdx.map (Clause.relabel (fun v => name (i,.orig v)) ∘ Prod.fst) = _
      rw [← List.map_map,List.zipIdx_map_fst]
      rfl

theorem packetsOf_fresh {name : Position → Nat} (inj : Function.Injective name)
    (i : Axis) {f : CNF Nat} (shape : f.IsExactThreeDistinct) :
    fresh (pairAt (namesOf name) i) (packetsOf name i f) = true := by
  let ks := packetsOf name i f
  let p := pairAt (namesOf name) i
  have head (n : Nat) : n ∈ heads ks → ∃ j,n = name (i,.head j) := by
    rw [show heads ks = _ from heads_of name i f]
    intro h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact ⟨j,rfl⟩
  have tail (n : Nat) : n ∈ tails ks → ∃ j,n = name (i,.tail j) := by
    rw [show tails ks = _ from tails_of name i f]
    intro h
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    exact ⟨j,rfl⟩
  have control (n : Nat) : n ∈ pairNames p → n = name (i,.left) ∨ n = name (i,.right) := by
    change n ∈ pairNames (pairAt (namesOf name) i) → _
    rw [pair_names]
    simp [pairNames]
  have orig (n : Nat) : n ∈ (sourceRows ks).vars → ∃ v,n = name (i,.orig v) := by
    rw [show sourceRows ks = _ from packetsOf_source shape]
    intro used
    obtain ⟨r,src,b,l⟩ := CNF.mem_vars.mp used
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp src
    obtain ⟨x,_,h⟩ := List.mem_map.mp l
    exact ⟨x.1,(congrArg Prod.fst h).symm⟩
  have headDistinct : (heads ks).Nodup := by
    rw [show heads ks = _ from heads_of name i f]
    apply List.Nodup.map _ List.nodup_range'
    intro a b eq
    exact Slot.head.inj (congrArg Prod.snd (inj eq))
  have tailDistinct : (tails ks).Nodup := by
    rw [show tails ks = _ from tails_of name i f]
    apply List.Nodup.map _ List.nodup_range'
    intro a b eq
    exact Slot.tail.inj (congrArg Prod.snd (inj eq))
  refine (fresh_exact ..).mpr ⟨headDistinct,tailDistinct,?_,?_,?_⟩
  · intro n nCtrl nHead
    obtain ⟨j,h⟩ := head n nHead
    rcases control n nCtrl with left | right
    · cases congrArg Prod.snd (inj (left.symm.trans h))
    · cases congrArg Prod.snd (inj (right.symm.trans h))
  · intro n nFixed nTail
    obtain ⟨j,h⟩ := tail n nTail
    rcases List.mem_append.mp nFixed with sel | hIn
    · rcases control n sel with left | right
      · cases congrArg Prod.snd (inj (left.symm.trans h))
      · cases congrArg Prod.snd (inj (right.symm.trans h))
    · obtain ⟨j',h'⟩ := head n hIn
      cases congrArg Prod.snd (inj (h'.symm.trans h))
  · intro n nAux nOrig
    obtain ⟨v,h⟩ := orig n nOrig
    rcases List.mem_append.mp nAux with fixedIn | tailIn
    · rcases List.mem_append.mp fixedIn with sel | headIn
      · rcases control n sel with left | right
        · cases congrArg Prod.snd (inj (left.symm.trans h))
        · cases congrArg Prod.snd (inj (right.symm.trans h))
      · obtain ⟨j,h'⟩ := head n headIn
        cases congrArg Prod.snd (inj (h'.symm.trans h))
    · obtain ⟨j,h'⟩ := tail n tailIn
      cases congrArg Prod.snd (inj (h'.symm.trans h))

private theorem packet_body (name : Position → Nat) (i : Axis) (f : Sources) :
    (packetsOf name i (source f i)).flatMap (gadgetRows (pairAt (namesOf name) i)) =
      labelledCopy f name i := by
  unfold packetsOf labelledCopy localRows CNF.relabel
  rw [List.flatMap_map,List.map_flatMap,pair_names]
  apply List.flatMap_congr
  intro p _
  rfl

private theorem projected_at (g : CNF Nat) (s : Selectors) (i : Axis) :
    source (projected (buildLayout (g,s))) i =
      reduce (pairAt s i,restrictTo g (pairAt s i) (reach g (pairAt s i))) := by
  fin_cases i <;> rfl

theorem projected_reaches_labelled {f : Sources} {name : Position → Nat} {g : CNF Nat}
    (shape : shaped f) (inj : Function.Injective name) (perm : g.Perm (labelledImage f name)) :
    ∃ d : Layout, discover g = some d ∧ ∀ i : Axis,
      (source (projected d) i).Perm ((source f i).relabel (fun v => name (i,.orig v))) := by
  obtain ⟨sp,bp⟩ := labelled_split perm
  obtain ⟨s,picked,matched⟩ := readSelectors_labelled inj sp
  let d := buildLayout (payload g,s)
  have raw : rawLayout g = some d := by simp only [rawLayout,picked,Option.map_some,d]
  have checked : layoutTest (g,d) = true := Bool.and_eq_true_iff.mpr
    ⟨switch_recovered matched sp,labelled_layout bp inj matched⟩
  refine ⟨d,discover_reaches raw checked,?_⟩
  intro i
  rw [projected_at]
  let p := pairAt s i
  let q := pairAt (namesOf name) i
  let ks := packetsOf name i (source f i)
  let task := restrictTo (payload g) p (reach (payload g) p)
  have cut : (supported (payload g) (reach (payload g) p)).Perm (labelledCopy f name i) :=
    labelled_restrict_payload bp inj matched i
  have pins := (matched i).map (fun n => ([(n,true)] : Clause Nat))
  have exactTask : task.Perm (rebuild q ks) := by
    have combined := pins.append cut
    simpa only [task,p,q,ks,restrictTo,rebuild,packet_body,pairNames,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append] using combined
  obtain ⟨h,found,out⟩ := recover_reaches (matched i) exactTask (packetsOf_fresh inj i (shape i))
  change ((recover (p,task)).getD task).Perm _
  rw [found,Option.getD_some]
  exact out.trans (List.Perm.of_eq (packetsOf_source (shape i)))

theorem projected_reaches_renamed {f : Sources} {g : CNF Nat} {rename : Nat → Nat}
    (shape : shaped f) (inj : Function.Injective rename)
    (perm : g.Perm ((Copies.compile f).relabel rename)) :
    ∃ d : Layout, discover g = some d ∧ ∀ i : Axis,
      (source (projected d) i).Perm ((source f i).relabel (fun v => rename (visit (i,.orig v)))) := by
  have image : labelledImage f (rename ∘ visit) = (Copies.compile f).relabel rename := by
    rw [labelledImage_exact,compile_exact]
    unfold CNF.relabel
    rw [List.map_map]
    apply List.map_congr_left
    intro r _
    unfold Clause.relabel
    dsimp only [Function.comp_apply]
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨_,_⟩ _
    rfl
  rw [← image] at perm
  exact projected_reaches_labelled shape (inj.comp visit_inj) perm

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains
