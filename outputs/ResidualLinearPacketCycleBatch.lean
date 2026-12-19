import ResidualLinearPacketCycleLearning

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations)

set_option maxHeartbeats 3100000

def catalogue (ms : Menus) : Picks :=
  ms.zipIdx.flatMap fun w => [rowPick (fun _ => false) w,rowPick (fun _ => true) w]

def fullBoard (ms : Menus) : Equations := Fundamental.build (allEdges ms)

def badRows (ms : Menus) : Equations := (fullBoard ms).filter (fails (trueKeys (catalogue ms)))

def Separate (ms : Menus) : Prop := (fullBoard ms).Pairwise (fun r s => r.vars.Disjoint s.vars)

theorem catalogue_edges (ms : Menus) : edges (catalogue ms) = allEdges ms := by
  have computed (todo : Menus) (i : Nat) :
      (todo.zipIdx i).flatMap (fun w => [w.1.1.1,w.1.2.1]) = allEdges todo := by
    induction todo generalizing i with
    | nil => rfl
    | cons m rest ih =>
      simp only [List.zipIdx_cons,List.flatMap_cons,List.cons_append,List.nil_append,ih]
      rfl
  simpa [edges,catalogue,List.map_flatMap,rowPick] using computed ms 0

theorem selected_in_catalogue (ms : Menus) (bs : List Bool) : select ms bs ⊆ catalogue ms := by
  intro p used
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp used
  apply List.mem_flatMap.mpr
  refine ⟨w,hw,?_⟩
  cases h : bitAt bs w.2 <;> simp [rowPick,h]

theorem selected_iff {ms : Menus} {bs : List Bool} {p : Pick} (hp : p ∈ catalogue ms) :
    p ∈ select ms bs ↔ p.1.2 = bitAt bs p.1.1 := by
  constructor
  · intro selected
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp selected
    rfl
  · intro agrees
    obtain ⟨w,hw,read⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at read
    apply List.mem_map.mpr
    refine ⟨w,hw,?_⟩
    rcases read with rfl | rfl <;>
      change _ = bitAt bs w.2 at agrees <;>
      simp [rowPick,← agrees]

theorem catalogue_index {ms : Menus} {p : Pick} (hp : p ∈ catalogue ms) : p.1.1 < ms.length := by
  obtain ⟨w,hw,read⟩ := List.mem_flatMap.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at read
  rcases read with rfl | rfl <;> exact List.snd_lt_of_mem_zipIdx hw

theorem catalogue_determined {ms : Menus} {p q : Pick}
    (hp : p ∈ catalogue ms) (hq : q ∈ catalogue ms) (same : p.1 = q.1) : p = q := by
  obtain ⟨u,hu,up⟩ := List.mem_flatMap.mp hp
  obtain ⟨v,hv,vq⟩ := List.mem_flatMap.mp hq
  obtain ⟨m,i⟩ := u
  obtain ⟨n,j⟩ := v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at up vq
  have index : p.1.1 = i ∧ q.1.1 = j := by
    constructor
    · rcases up with rfl | rfl <;> rfl
    · rcases vq with rfl | rfl <;> rfl
  have eq : i = j := index.1.symm.trans ((congrArg Prod.fst same).trans index.2)
  subst j
  have k : m = n := Option.some.inj ((List.mk_mem_zipIdx_iff_getElem?.mp hu).symm.trans
    (List.mk_mem_zipIdx_iff_getElem?.mp hv))
  subst n
  rcases up with rfl | rfl <;> rcases vq with rfl | rfl
  · rfl
  · exact (Bool.false_ne_true (congrArg Prod.snd same)).elim
  · exact ((by decide : (true : Bool) ≠ false) (congrArg Prod.snd same)).elim
  · rfl

def Missing (ms : Menus) (bs : List Bool) (r : Eqn) : Prop :=
  ∃ p ∈ involved (catalogue ms) r, p.1.2 ≠ bitAt bs p.1.1

theorem missing_needed {ms : Menus} (nd : (allEdges ms).Nodup) {bs : List Bool} {a : Potential}
    (fit : Fits (select ms bs) a) {r : Eqn} (bad : r ∈ badRows ms) : Missing ms bs r := by
  by_contra no
  have member : r ∈ fullBoard ms ∧ fails (trueKeys (catalogue ms)) r = true :=
    List.mem_filter.mp bad
  have psNodup : (edges (catalogue ms)).Nodup := by simpa only [catalogue_edges] using nd
  have basisUsed : r ∈ Fundamental.build (edges (catalogue ms)) := by
    rw [catalogue_edges]
    exact member.1
  apply violated_subset psNodup basisUsed member.2
  refine ⟨a,fun p hp => fit p ((selected_iff (List.mem_filter.mp hp).1).mpr ?_)⟩
  by_contra different
  exact no ⟨p,hp,different⟩

theorem board_row_nodup (ms : Menus) (nd : (allEdges ms).Nodup) {r : Eqn}
    (used : r ∈ fullBoard ms) : r.vars.Nodup := by
  let tree := greedyTree (allEdges ms)
  have treeNd := forest_nodup (greedyTree_spans nd).forest
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp used
  change (Fundamental.key e :: (Fundamental.path tree e).map Fundamental.key).Nodup
  refine List.nodup_cons.mpr ⟨?_,(treeNd.filter _).map Fundamental.key_injective⟩
  intro repeats
  obtain ⟨p,hp,eq⟩ := List.mem_map.mp repeats
  have same := Fundamental.key_injective eq
  subst p
  have present : e ∈ tree := (List.mem_filter.mp hp).1
  have absent := (List.mem_filter.mp he).2
  have yes : tree.contains e = true := List.contains_iff_mem.mpr present
  rw [yes] at absent
  cases absent

private theorem row_same {rows : Equations} (sep : rows.Pairwise (fun r s => r.vars.Disjoint s.vars))
    {r s : Eqn} (hr : r ∈ rows) (hs : s ∈ rows) {v : Nat} (vr : v ∈ r.vars) (vs : v ∈ s.vars) : r = s := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hs
  rcases lt_trichotomy i j with a | eq | b
  · exact ((List.disjoint_left.mp (sep.rel_getElem_of_lt hi hj a)) vr vs).elim
  · subst j; rfl
  · exact ((List.disjoint_left.mp (sep.rel_getElem_of_lt hj hi b)) vs vr).elim

private theorem sum_flip_one (vs : List Nat) (a : Nat → Bool) {v : Nat} (nd : vs.Nodup)
    (used : v ∈ vs) :
    (vs.map (fun w => if w = v then !a w else a w)).sum = !(vs.map a).sum := by
  induction vs with
  | nil => cases used
  | cons w rest ih =>
    obtain ⟨fresh,tailNd⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp used with same | still
    · subst w
      have tail : rest.map (fun w => if w = v then !a w else a w) = rest.map a := by
        apply List.map_congr_left
        intro w live
        have ne : w ≠ v := fun eq => fresh (eq ▸ live)
        simp [ne]
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,tail,ite_eq_left rfl]
      cases a v <;> cases (rest.map a).sum <;> decide
    · have ne : w ≠ v := fun eq => fresh (eq.symm ▸ still)
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ite_eq_right ne,ih tailNd still]
      cases a w <;> cases (rest.map a).sum <;> decide

theorem missing_suffices {ms : Menus} (nd : (allEdges ms).Nodup) (sep : Separate ms) {bs : List Bool}
    (covers : ∀ r ∈ badRows ms, Missing ms bs r) : ∃ a,Fits (select ms bs) a := by
  classical
  choose witness inCircuit omitted using covers
  let ps := catalogue ms
  let touched (v : Nat) := ∃ r : Eqn, ∃ hr : r ∈ badRows ms, keyOf (witness r hr) = v
  let env (v : Nat) : Bool := if touched v then !profile ps v else profile ps v
  have scope (r : Eqn) (hr : r ∈ badRows ms) : keyOf (witness r hr) ∈ r.vars :=
    List.contains_iff_mem.mp (List.mem_filter.mp (inCircuit r hr)).2
  have stays (r : Eqn) (used : r ∈ fullBoard ms) {v : Nat} (seen : v ∈ r.vars)
      (changed : touched v) : ∃ hr : r ∈ badRows ms, keyOf (witness r hr) = v := by
    obtain ⟨q,hq,matchKey⟩ := changed
    have qHas : v ∈ q.vars := by rw [← matchKey]; exact scope q hq
    have same := row_same sep used (List.mem_filter.mp hq).1 seen qHas
    subst q
    exact ⟨hq,matchKey⟩
  have equations : (fullBoard ms).Holds env := by
    intro r used
    by_cases hr : r ∈ badRows ms
    · let v := keyOf (witness r hr)
      have one (w : Nat) (seen : w ∈ r.vars) :
          env w = if w = v then !profile ps w else profile ps w := by
        by_cases same : w = v
        · have changeIt : touched w := ⟨r,hr,same.symm⟩
          rw [ite_eq_left same]
          change (if touched w then !profile ps w else profile ps w) = !profile ps w
          rw [ite_eq_left changeIt]
        · have stable : ¬ touched w := by
            intro changed
            obtain ⟨_,found⟩ := stays r used seen changed
            exact same found.symm
          simp [env,stable,same]
      have flipped := sum_flip_one r.vars (profile ps) (board_row_nodup ms nd used) (scope r hr)
      have failsHere := (List.mem_filter.mp hr).2
      change !((r.vars.map (profile ps)).sum == r.rhs) = true at failsHere
      unfold AffineEquation.Holds
      rw [List.map_congr_left one,flipped]
      generalize (r.vars.map (profile ps)).sum = bit at failsHere ⊢
      generalize r.rhs = rhs at failsHere ⊢
      cases bit <;> cases rhs <;> simp_all
    · have stable (v : Nat) (seen : v ∈ r.vars) : env v = profile ps v := by
        have unchanged : ¬ touched v := fun changed => hr (stays r used seen changed).1
        simp [env,unchanged]
      have ok : fails (trueKeys ps) r ≠ true := fun failed => hr (List.mem_filter.mpr ⟨used,failed⟩)
      change (!((r.vars.map (profile ps)).sum == r.rhs)) ≠ true at ok
      unfold AffineEquation.Holds
      rw [List.map_congr_left stable]
      simpa using ok
  obtain ⟨a,fit⟩ := (Fundamental.build_exact nd env).mp equations
  refine ⟨a,fun p hp => ?_⟩
  have listed := selected_in_catalogue ms bs hp
  have psNodup : (edges ps).Nodup := by simpa only [ps,catalogue_edges] using nd
  have graphEdge : p.2.1 ∈ allEdges ms := by
    rw [← catalogue_edges]
    exact List.mem_map_of_mem listed
  have unchanged : ¬ touched (keyOf p) := by
    rintro ⟨r,hr,same⟩
    have inCat := (List.mem_filter.mp (inCircuit r hr)).1
    have oldNd : ps.Nodup := List.Nodup.of_map (fun p : Pick => p.2.1) psNodup
    have inj := (List.nodup_map_iff_inj_on oldNd).mp psNodup
    have samePick := inj (witness r hr) inCat p listed (Fundamental.key_injective same)
    exact omitted r hr (samePick ▸ (selected_iff listed).mp hp)
  have label := fit p.2.1 graphEdge
  change edgeBit a p.2.1 = env (keyOf p) at label
  exact label.trans ((ite_eq_right unchanged).trans (key_picked psNodup listed))

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Batch
