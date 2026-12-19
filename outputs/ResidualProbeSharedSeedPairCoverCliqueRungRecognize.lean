import ResidualProbeSharedSeedPairCoverCliqueRungBudget

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs

open Cslib.Logic.PL Cslib.Complexity
open TwinQuotient (WeightedQuery readWeight weightedWithin)

def bank (g : Edges) (seed outside : Nat) : List Nat :=
  seed :: ((vertices g).filter fun x => (x != seed) && ((x != outside) && edgeIn g (seed,x)))

def mate (g : Edges) (other : List Nat) (x : Nat) : Nat :=
  (other.find? fun y => edgeIn g (x,y)).getD x

def propose (g : Edges) (seed : Nat × Nat) : Edges :=
  let other := bank g seed.2 seed.1
  (bank g seed.1 seed.2).map fun x => (x,mate g other x)

def offer (g : Edges) (seed : Nat × Nat) : Option Edges :=
  let rs := propose g seed
  if check g rs then some rs else none

def seeds (g : Edges) : Edges := g ++ g.map fun e => (e.2,e.1)

def discover (g : Edges) : Option Edges :=
  if g.isEmpty then some [] else (seeds g).findSome? (offer g)

theorem discover_valid {g rs : Edges} (found : discover g = some rs) : check g rs = true := by
  unfold discover at found
  split at found
  · rename_i empty
    have same := Option.some.inj found
    subst rs
    rw [List.isEmpty_iff.mp empty]
    rfl
  · obtain ⟨e,_,built⟩ := List.exists_of_findSome?_eq_some found
    change (if check g (propose g e) then some (propose g e) else none) = some rs at built
    split at built
    · rename_i good
      exact Option.some.inj built ▸ good
    · contradiction

private theorem edgeIn_iff {g : Edges} {x y : Nat} :
    edgeIn g (x,y) = true ↔ (x,y) ∈ g ∨ (y,x) ∈ g := by
  simp [edgeIn]

private theorem checked_edges {g rs : Edges} (h : check g rs = true) (x y : Nat) :
    edgeIn g (x,y) = true ↔ edgeIn (graph rs) (x,y) = true := by
  obtain ⟨_,good⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨inGraph,inG⟩ := Bool.and_eq_true_iff.mp good
  have transfer (a b : Edges) (inc : a.all (edgeIn b) = true) :
      edgeIn a (x,y) = true → edgeIn b (x,y) = true := by
    intro hit
    rcases edgeIn_iff.mp hit with front | back
    · exact List.all_eq_true.mp inc (x,y) front
    · exact edgeIn_iff.mpr ((edgeIn_iff.mp (List.all_eq_true.mp inc (y,x) back)).symm)
  exact ⟨transfer g _ inGraph,transfer _ g inG⟩

private theorem checked_vertices {g rs : Edges} (h : check g rs = true) (x : Nat) :
    x ∈ vertices g ↔ x ∈ labels rs := by
  rw [← graph_vertices (rs := rs)]
  have lift (a b : Edges) (rule : ∀ u v, edgeIn a (u,v) = true → edgeIn b (u,v) = true) :
      x ∈ vertices a → x ∈ vertices b := by
    intro known
    obtain ⟨⟨u,v⟩,e,side⟩ := vertices_iff.mp known
    rcases edgeIn_iff.mp (rule u v (edgeIn_iff.mpr (.inl e))) with direct | reverse
    · exact vertices_iff.mpr ⟨(u,v),direct,side⟩
    · exact vertices_iff.mpr ⟨(v,u),reverse,side.symm⟩
  exact ⟨lift g _ (fun u v => (checked_edges h u v).mp),
    lift _ g (fun u v => (checked_edges h u v).mpr)⟩

private theorem compose_label {e : Nat × Nat} {rs : Edges} (he : e ∈ rs) :
    e.1 ∈ left rs ∧ e.2 ∈ right rs :=
  ⟨List.mem_map_of_mem he,List.mem_map_of_mem he⟩

private theorem lanes_disjoint {rs : Edges} (h : (labels rs).Nodup) {x : Nat} (hl : x ∈ left rs) :
    x ∉ right rs := by
  induction rs with
  | nil => simp [left] at hl
  | cons e rs ih =>
    obtain ⟨diff,awayL,awayR,tail⟩ := fresh_head h
    change x ∈ e.1::left rs at hl
    intro hr
    change x ∈ e.2::right rs at hr
    rcases List.mem_cons.mp hl with xL | xs <;> rcases List.mem_cons.mp hr with xR | ys
    · exact diff (xL.symm.trans xR)
    · exact awayL (xL ▸ labels_right ys)
    · exact awayR (xR ▸ labels_left xs)
    · exact ih tail xs ys

private theorem unique_left {rs : Edges} (simple : (labels rs).Nodup)
    {e f : Nat × Nat} (he : e ∈ rs) (hf : f ∈ rs) (same : e.1 = f.1) : e = f := by
  induction rs with
  | nil => simp at he
  | cons r tail ih =>
    obtain ⟨_,away,_,simpleTail⟩ := fresh_head simple
    rcases List.mem_cons.mp he with rfl | eTail <;> rcases List.mem_cons.mp hf with rfl | fTail
    · rfl
    · exact (away (same.symm ▸ labels_left (compose_label fTail).1)).elim
    · exact (away (same ▸ labels_left (compose_label eTail).1)).elim
    · exact ih simpleTail eTail fTail

private theorem unique_right {rs : Edges} (simple : (labels rs).Nodup)
    {e f : Nat × Nat} (he : e ∈ rs) (hf : f ∈ rs) (same : e.2 = f.2) : e = f := by
  induction rs with
  | nil => simp at he
  | cons r tail ih =>
    obtain ⟨_,_,away,simpleTail⟩ := fresh_head simple
    rcases List.mem_cons.mp he with rfl | eTail <;> rcases List.mem_cons.mp hf with rfl | fTail
    · rfl
    · exact (away (same.symm ▸ labels_right (compose_label fTail).2)).elim
    · exact (away (same ▸ labels_right (compose_label eTail).2)).elim
    · exact ih simpleTail eTail fTail

private theorem canonical_edge {rs : Edges} {x y : Nat} :
    edgeIn (graph rs) (x,y) = true ↔
      (x ∈ left rs ∧ y ∈ left rs ∧ x ≠ y) ∨
        (x ∈ right rs ∧ y ∈ right rs ∧ x ≠ y) ∨ (x,y) ∈ rs ∨ (y,x) ∈ rs := by
  rw [edgeIn_iff]
  simp only [graph,List.mem_append,mem_lane]
  constructor
  · rintro (((l | r) | cross) | ((l | r) | cross))
    · exact .inl l
    · exact .inr (.inl r)
    · exact .inr (.inr (.inl cross))
    · exact .inl ⟨l.2.1,l.1,l.2.2.symm⟩
    · exact .inr (.inl ⟨r.2.1,r.1,r.2.2.symm⟩)
    · exact .inr (.inr (.inr cross))
  · rintro (l | r | cross | rev)
    · exact .inl (.inl (.inl l))
    · exact .inl (.inl (.inr r))
    · exact .inl (.inr cross)
    · exact .inr (.inr rev)

private theorem bank_left {g rs : Edges} (good : check g rs = true) {e : Nat × Nat} (he : e ∈ rs)
    (x : Nat) : x ∈ bank g e.1 e.2 ↔ x ∈ left rs := by
  have distinct := check_distinct good
  obtain ⟨eL,eR⟩ := compose_label he
  constructor
  · intro inBank
    rcases List.mem_cons.mp inBank with eq | later
    · simpa only [eq] using eL
    obtain ⟨_,flag⟩ := List.mem_filter.mp later
    obtain ⟨_,notPartner,adj⟩ := by
      simpa only [Bool.and_eq_true,bne_iff_ne] using flag
    rcases canonical_edge.mp ((checked_edges good ..).mp adj) with ok | bad | forward | back
    · exact ok.2.1
    · exact (lanes_disjoint distinct eL bad.1).elim
    · exact (notPartner (congrArg Prod.snd (unique_left distinct forward he rfl))).elim
    · exact (lanes_disjoint distinct eL (compose_label back).2).elim
  · intro active
    by_cases seed : x = e.1
    · exact List.mem_cons.mpr (.inl seed)
    have away : x ≠ e.2 := fun eq => lanes_disjoint distinct active (eq.symm ▸ eR)
    have adj : edgeIn g (e.1,x) = true := (checked_edges good ..).mpr
      (canonical_edge.mpr (.inl ⟨eL,active,fun eq => seed eq.symm⟩))
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨(checked_vertices good x).mpr (labels_left active),by simp [seed,away,adj]⟩)

private theorem bank_right {g rs : Edges} (good : check g rs = true) {e : Nat × Nat} (he : e ∈ rs)
    (x : Nat) : x ∈ bank g e.2 e.1 ↔ x ∈ right rs := by
  have distinct := check_distinct good
  obtain ⟨eL,eR⟩ := compose_label he
  constructor
  · intro inBank
    rcases List.mem_cons.mp inBank with eq | later
    · simpa only [eq] using eR
    obtain ⟨_,flag⟩ := List.mem_filter.mp later
    obtain ⟨_,notPartner,adj⟩ := by
      simpa only [Bool.and_eq_true,bne_iff_ne] using flag
    rcases canonical_edge.mp ((checked_edges good ..).mp adj) with bad | ok | forward | back
    · exact (lanes_disjoint distinct bad.1 eR).elim
    · exact ok.2.1
    · exact (lanes_disjoint distinct (compose_label forward).1 eR).elim
    · exact (notPartner (congrArg Prod.fst (unique_right distinct back he rfl))).elim
  · intro active
    by_cases seed : x = e.2
    · exact List.mem_cons.mpr (.inl seed)
    have away : x ≠ e.1 := fun eq => lanes_disjoint distinct eL (eq ▸ active)
    have adj : edgeIn g (e.2,x) = true := (checked_edges good ..).mpr
      (canonical_edge.mpr (.inr (.inl ⟨eR,active,fun eq => seed eq.symm⟩)))
    exact List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨(checked_vertices good x).mpr (labels_right active),by simp [seed,away,adj]⟩)

private theorem mate_value {g rs : Edges} (good : check g rs = true) {seed e : Nat × Nat}
    (hs : seed ∈ rs) (he : e ∈ rs) : mate g (bank g seed.2 seed.1) e.1 = e.2 := by
  have distinct := check_distinct good
  obtain ⟨eL,eR⟩ := compose_label he
  let other := bank g seed.2 seed.1
  cases lookup : other.find? (fun y => edgeIn g (e.1,y)) with
  | none =>
    have missing := List.find?_eq_none.mp lookup e.2 ((bank_right good hs _).mpr eR)
    have hit : edgeIn g (e.1,e.2) = true :=
      (checked_edges good ..).mpr (canonical_edge.mpr (.inr (.inr (.inl he))))
    exact (missing hit).elim
  | some y =>
    have inRight := (bank_right good hs _).mp (List.mem_of_find?_eq_some lookup)
    have hit := List.find?_some (p := fun y => edgeIn g (e.1,y)) lookup
    have same : y = e.2 := by
      rcases canonical_edge.mp ((checked_edges good ..).mp hit) with l | r | direct | reverse
      · exact (lanes_disjoint distinct l.2.1 inRight).elim
      · exact (lanes_disjoint distinct eL r.1).elim
      · exact congrArg Prod.snd (unique_left distinct direct he rfl)
      · exact (lanes_disjoint distinct eL (compose_label reverse).2).elim
    simpa only [mate,other,lookup,Option.getD_some] using same

private theorem bank_simple (g : Edges) (seed outside : Nat) :
    (bank g seed outside).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,(List.nodup_dedup _).filter _⟩
  intro appears
  simpa using (List.mem_filter.mp appears).2

theorem propose_perm {g rs : Edges} (good : check g rs = true) {seed : Nat × Nat} (hs : seed ∈ rs) :
    (propose g seed).Perm rs := by
  have distinct := check_distinct good
  have original : rs.Nodup := by
    apply (List.nodup_flatMap.mp distinct).2.imp
    intro a b apart eq
    subst b
    have there : a.1 ∈ [a.1,a.2] := by simp
    exact (List.disjoint_left.mp apart) there there
  have candidate : (propose g seed).Nodup := by
    change ((bank g seed.1 seed.2).map (fun x => (x,mate g (bank g seed.2 seed.1) x))).Nodup
    apply (bank_simple g seed.1 seed.2).map
    exact fun _ _ eq => congrArg Prod.fst eq
  apply (List.perm_ext_iff_of_nodup candidate original).mpr
  intro e
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ((bank_left good hs _).mp hx)
    simpa only [mate_value good hs hf] using hf
  · intro h
    refine List.mem_map.mpr ⟨e.1,(bank_left good hs _).mpr (compose_label h).1,?_⟩
    simp only [mate_value good hs h]

private theorem check_perm {g rs ts : Edges} (same : rs.Perm ts) (checked : check g ts = true) :
    check g rs = true := by
  have sameNames : (labels rs).Perm (labels ts) := same.flatMap (fun _ _ => List.Perm.refl _)
  have simple := sameNames.nodup_iff.mpr (check_distinct checked)
  have unique : (labels rs).dedup.length == (labels rs).length := by
    rw [List.dedup_eq_self.mpr simple]
    simp
  have link (x y : Nat) : edgeIn (graph rs) (x,y) = true ↔ edgeIn (graph ts) (x,y) = true := by
    rw [canonical_edge,canonical_edge]
    simp only [left,right,(same.map Prod.fst).mem_iff,(same.map Prod.snd).mem_iff,same.mem_iff]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨unique,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
  · apply List.all_eq_true.mpr
    rintro ⟨x,y⟩ he
    exact (link x y).mpr ((checked_edges checked x y).mp (edgeIn_iff.mpr (.inl he)))
  · apply List.all_eq_true.mpr
    rintro ⟨x,y⟩ he
    exact (checked_edges checked x y).mpr ((link x y).mp (edgeIn_iff.mpr (.inl he)))

theorem discover_complete {g rs : Edges} (cert : check g rs = true) : (discover g).isSome = true := by
  by_cases empty : g.isEmpty = true
  · simp [discover,empty]
  · cases rs with
    | nil =>
      have absent : g = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro e he
        have nope := (checked_edges cert e.1 e.2).mp (edgeIn_iff.mpr (.inl he))
        simp [graph,left,right,lane,edgeIn] at nope
      simp [absent] at empty
    | cons seed tail =>
      have here : seed ∈ seeds g := by
        have canonical : seed ∈ graph (seed::tail) := List.mem_append_right _ List.mem_cons_self
        have raw := (checked_edges cert seed.1 seed.2).mpr (edgeIn_iff.mpr (.inl canonical))
        rcases edgeIn_iff.mp raw with forward | back
        · exact List.mem_append_left _ forward
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨(seed.2,seed.1),back,rfl⟩)
      have success := check_perm (propose_perm cert (List.mem_cons_self (a := seed) (l := tail))) cert
      cases h : (seeds g).findSome? (offer g) with
      | some rs => simp [discover,empty,h]
      | none =>
        have no := List.findSome?_eq_none_iff.mp h seed here
        simp [offer,success] at no

def run (q : WeightedQuery) : Option Bool :=
  (discover q.1.1).map fun rs => affordable (weigh (readWeight q.1.2) rs) q.2

theorem run_exact {q : WeightedQuery} {answer : Bool} (h : run q = some answer) :
    answer = true ↔ weightedWithin q := by
  cases found : discover q.1.1 with
  | none => simp [run,found] at h
  | some rs =>
    have checked := discover_valid found
    exact decideWith_exact (rs := rs) (by simpa only [decideWith,checked,ite_true,run,found,Option.map_some] using h)

theorem run_available {q : WeightedQuery} {rs : Edges} (h : check q.1.1 rs = true) :
    (run q).isSome = true := by
  simpa only [run,Option.isSome_map] using discover_complete h

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CliqueRungs
