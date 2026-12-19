import ResidualNAEQuadraticTwoSumSparseWalk
import ResidualNAEQuadraticTwoSumCycleEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse

set_option maxHeartbeats 1820000

abbrev Scan := List Key × List Key × Cycle.Plan

def pick (g : Adjacency) (pending : List Key) (endKey : Option Key) : Option Key :=
  endKey.bind fun p => pending.find? (g p)

def step (g : Adjacency) (s : Scan) : Scan :=
  match s.2.1 with
  | [] => s
  | seed::rest =>
    match pick g s.2.1 s.1.head? with
    | some p => (p::s.1,s.2.1.erase p,s.2.2)
    | none =>
      match pick g s.2.1 s.1.getLast? with
      | some p => (s.1++[p],s.2.1.erase p,s.2.2)
      | none => ([seed],rest,s.1::s.2.2)

def start (ps : List Key) : Scan := (ps.head?.toList,ps.tail,[])

def run (g : Adjacency) (ps : List Key) : Scan := (step g)^[ps.length] (start ps)

def order (g : Adjacency) (ps : List Key) : Cycle.Plan :=
  let s := run g ps
  s.1::s.2.2

def represented (s : Scan) : List Key := (s.1++s.2.1)++s.2.2.flatten

private theorem pick_some {g : Adjacency} {pending : List Key} {endKey : Option Key} {q : Key}
    (h : pick g pending endKey = some q) : q ∈ pending ∧ ∃ p ∈ endKey, g p q = true := by
  cases endKey with
  | none => simp [pick] at h
  | some p =>
    have found : pending.find? (g p) = some q := h
    exact ⟨List.mem_of_find?_eq_some found,⟨p,rfl,List.find?_some (p := g p) found⟩⟩

private theorem pick_none {g : Adjacency} {pending : List Key} {endKey : Option Key}
    (h : pick g pending endKey = none) : ∀ p ∈ endKey, ∀ q ∈ pending, g p q = false := by
  intro p hp q hq
  have key : endKey = some p := hp
  rw [key] at h
  have miss : pending.find? (g p) = none := h
  exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp miss q hq)

structure Invariant (g : Adjacency) (ps : List Key) (s : Scan) : Prop where
  perm : (represented s).Perm ps
  active : Walk g s.1
  finished : ∀ c ∈ s.2.2, Walk g c
  separate : s.2.2.Pairwise (NoCross g)
  boundary : NoCross g s.2.2.flatten (s.1++s.2.1)

private theorem start_invariant (g : Adjacency) (ps : List Key) : Invariant g ps (start ps) := by
  cases ps <;> constructor <;> simp [start,represented,Walk,NoCross]

private theorem live_subset {g : Adjacency} {ps : List Key} {s : Scan} (inv : Invariant g ps s) :
    s.1++s.2.1 ⊆ ps := fun _ h => inv.perm.subset (List.mem_append_left _ h)

private theorem extend_invariant {g : Adjacency} {ps : List Key} {s : Scan}
    (inv : Invariant g ps s) {a r : List Key}
    (cover : (a++r).Perm (s.1++s.2.1)) (w : Walk g a) : Invariant g ps (a,r,s.2.2) :=
  ⟨(cover.append_right _).trans inv.perm,w,inv.finished,inv.separate,
    fun x hx y hy => inv.boundary x hx y (cover.mem_iff.mp hy)⟩

theorem step_invariant {g : Adjacency} {ps : List Key} {s : Scan}
    (sym : SymmetricOn g ps) (deg : TwoNeighbours g ps) (nd : ps.Nodup) (inv : Invariant g ps s) :
    Invariant g ps (step g s) := by
  have live := live_subset inv
  have activeSub : s.1 ⊆ ps := fun _ h => live (List.mem_append_left _ h)
  have pendingSub : s.2.1 ⊆ ps := fun _ h => live (List.mem_append_right _ h)
  have unique := List.nodup_append'.mp (inv.perm.nodup_iff.mpr nd)
  have pieces := List.nodup_append'.mp unique.1
  cases pending : s.2.1 with
  | nil => simpa only [step,pending] using inv
  | cons root rest =>
    cases left : pick g s.2.1 s.1.head? with
    | some q =>
      obtain ⟨seen,p,hp,edge⟩ := pick_some left
      have left' : pick g (root::rest) s.1.head? = some q := by simpa only [pending] using left
      have cover : ((q::s.1)++s.2.1.erase q).Perm (s.1++s.2.1) :=
        List.perm_middle.symm.trans ((List.perm_cons_erase seen).symm.append_left _)
      have w : Walk g (q::s.1) := List.isChain_cons.mpr ⟨fun h hh => by
        have eq : h = p := Option.mem_unique hh hp
        rw [eq]
        exact (sym p (activeSub (List.mem_of_head? hp)) q (pendingSub seen)).symm.trans edge,
        inv.active⟩
      simpa only [step,pending,left'] using extend_invariant inv cover w
    | none =>
      cases right : pick g s.2.1 s.1.getLast? with
      | some q =>
        obtain ⟨seen,p,hp,edge⟩ := pick_some right
        have left' : pick g (root::rest) s.1.head? = none := by simpa only [pending] using left
        have right' : pick g (root::rest) s.1.getLast? = some q := by simpa only [pending] using right
        have cover : ((s.1++[q])++s.2.1.erase q).Perm (s.1++s.2.1) := by
          rw [List.append_assoc,List.singleton_append]
          exact (List.perm_cons_erase seen).symm.append_left _
        have w : Walk g (s.1++[q]) := inv.active.append (List.IsChain.singleton _) (fun x hx y hy => by
          have eq : x = p := Option.mem_unique hx hp
          have same : y = q := Option.mem_unique hy (show q ∈ [q].head? from rfl)
          simpa only [eq,same] using edge)
        simpa only [step,pending,left',right'] using extend_invariant inv cover w
      | none =>
        have left' : pick g (root::rest) s.1.head? = none := by simpa only [pending] using left
        have right' : pick g (root::rest) s.1.getLast? = none := by simpa only [pending] using right
        have closed := no_exit sym deg activeSub pendingSub pieces.1 inv.active pieces.2.2
          (pick_none left) (pick_none right)
        have cover : (represented ([root],rest,s.1::s.2.2)).Perm ps := by
          change ((root::rest)++(s.1++s.2.2.flatten)).Perm ps
          rw [← pending,← List.append_assoc]
          exact (List.perm_append_comm.append_right _).trans inv.perm
        have separation : (s.1::s.2.2).Pairwise (NoCross g) := List.pairwise_cons.mpr
          ⟨fun c hc x hx y hy => by
            have h : y ∈ s.2.2.flatten := List.mem_flatten.mpr ⟨c,hc,hy⟩
            have yp := inv.perm.subset (List.mem_append_right _ h)
            exact (sym x (activeSub hx) y yp).trans (inv.boundary y h x (List.mem_append_left _ hx)),
            inv.separate⟩
        have safe : Invariant g ps ([root],rest,s.1::s.2.2) := by
          refine ⟨cover,List.IsChain.singleton _,?_,separation,?_⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · exact inv.active
            · exact inv.finished p hp
          · intro x hx y hy
            change x ∈ s.1++s.2.2.flatten at hx
            change y ∈ root::rest at hy
            rw [← pending] at hy
            exact (List.mem_append.mp hx).elim (fun h => closed x h y hy)
              (fun h => inv.boundary x h y (List.mem_append_right _ hy))
        simpa only [step,pending,left',right'] using safe

private theorem step_remaining (g : Adjacency) (s : Scan) :
    (step g s).2.1.length = s.2.1.length-1 := by
  cases pending : s.2.1 with
  | nil =>
    have eq : step g s = s := by unfold step; rw [pending]
    simp [eq,pending]
  | cons root rest =>
    cases left : pick g (root::rest) s.1.head? with
    | some q =>
      have seen := (pick_some left).1
      simpa only [step,pending,left] using List.length_erase_of_mem seen
    | none =>
      cases right : pick g (root::rest) s.1.getLast? with
      | some q =>
        have seen := (pick_some right).1
        simpa only [step,pending,left,right] using List.length_erase_of_mem seen
      | none => simp [step,pending,left,right]

theorem run_invariant {g : Adjacency} {ps : List Key}
    (sym : SymmetricOn g ps) (deg : TwoNeighbours g ps) (nd : ps.Nodup) :
    Invariant g ps (run g ps) := by
  have loop (i : Nat) : Invariant g ps ((step g)^[i] (start ps)) := by
    induction i with
    | zero => exact start_invariant g ps
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact step_invariant sym deg nd ih
  exact loop _

theorem run_remaining (g : Adjacency) (ps : List Key) : (run g ps).2.1 = [] := by
  have loop (i : Nat) : (((step g)^[i] (start ps)).2.1).length = ps.tail.length-i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',step_remaining,ih]; omega
  apply List.length_eq_zero_iff.mp
  have hit := loop ps.length
  change (run g ps).2.1.length = _ at hit
  rw [hit,List.length_tail]
  omega

theorem order_perm {g : Adjacency} {ps : List Key}
    (sym : SymmetricOn g ps) (deg : TwoNeighbours g ps) (nd : ps.Nodup) :
    (order g ps).flatten.Perm ps := by
  simpa only [represented,order,List.flatten_cons,run_remaining,List.append_nil] using
    (run_invariant sym deg nd).perm

private theorem order_walks {g : Adjacency} {ps : List Key}
    (sym : SymmetricOn g ps) (deg : TwoNeighbours g ps) (nd : ps.Nodup) :
    ∀ c ∈ order g ps, Walk g c := by
  have good := run_invariant sym deg nd
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact good.active
  · exact good.finished p hp

private theorem order_separated {g : Adjacency} {ps : List Key}
    (sym : SymmetricOn g ps) (deg : TwoNeighbours g ps) (nd : ps.Nodup) :
    (order g ps).Pairwise (NoCross g) := by
  let s := run g ps
  have good := run_invariant sym deg nd
  have remaining : s.2.1 = [] := run_remaining g ps
  refine List.pairwise_cons.mpr ⟨?_,good.separate⟩
  intro p hp x hx y hy
  have xIn := good.perm.subset (List.mem_append_left _ (List.mem_append_left _ hx))
  have inDone : y ∈ s.2.2.flatten := List.mem_flatten.mpr ⟨p,hp,hy⟩
  have yIn := good.perm.subset (List.mem_append_right _ inDone)
  exact (sym x xIn y yIn).trans (good.boundary y inDone x (List.mem_append_left _ hx))

private theorem separated_bias {es : List Coupling} {l : Layout} {cs : Cycle.Plan}
    (nd : cs.flatten.Nodup) (h : cs.Pairwise (NoCross (adjacency es l))) :
    Cycle.Separated es l cs := by
  induction cs with
  | nil => exact List.Pairwise.nil
  | cons p cs ih =>
    obtain ⟨latter,rest⟩ := List.pairwise_cons.mp h
    obtain ⟨_,tail,apart⟩ := List.nodup_append'.mp (show (p++cs.flatten).Nodup from nd)
    exact List.pairwise_cons.mpr ⟨fun c hc x hx y hy => agrees_of_no_edge (fun eq =>
      List.disjoint_left.mp apart hx (eq ▸ List.mem_flatten.mpr ⟨c,hc,hy⟩)) (latter c hc x hx y hy),
      ih tail rest⟩

private theorem separation_iff (es : List Coupling) (l : Layout) (cs : Cycle.Plan) :
    Cycle.separationCheck es l cs = true ↔ Cycle.Separated es l cs := by
  induction cs with
  | nil => simp [Cycle.separationCheck,Cycle.Separated,pairs,tails]
  | cons p cs ih =>
    have split : Cycle.separationCheck es l (p::cs) =
        ((cs.all (Cycle.apartCheck es l p)) && Cycle.separationCheck es l cs) := by
      simp only [Cycle.separationCheck,pairs_cons,List.all_append,List.all_map,Function.comp_def]
    rw [split,Bool.and_eq_true_iff,ih]
    unfold Cycle.Separated
    rw [List.pairwise_cons]
    simp [Cycle.apartCheck,List.all_eq_true,beq_iff_eq]

theorem order_checked {es : List Coupling} {ps : List Key} {l : Layout}
    (sym : RootDebit.symmetricBias es ps = true) (nd : ps.Nodup) (degree : BoundedDegree 2 es ps l) :
    Cycle.check es l (order (adjacency es l) ps) = true := by
  let g := adjacency es l
  let cs := order g ps
  have symmetrical : SymmetricOn g ps := adjacency_symmetric sym
  have deg : TwoNeighbours g ps := adjacency_degree degree
  have covers := order_perm symmetrical deg nd
  have clean := covers.nodup_iff.mpr nd
  have pairwise := separated_bias clean (order_separated symmetrical deg nd)
  apply Bool.and_eq_true_iff.mpr
  refine ⟨List.all_eq_true.mpr ?_,(separation_iff es l cs).mpr pairwise⟩
  intro q hq
  have sub : q ⊆ cs.flatten := fun _ h => List.mem_flatten.mpr ⟨q,hq,h⟩
  have qclean := clean.sublist (List.sublist_flatten_of_mem hq)
  exact (Cycle.component_check_iff es l q).mpr
    (walk_component_fits symmetrical deg (fun _ h => covers.subset (sub h)) qclean
      (order_walks symmetrical deg nd q hq))

#print axioms step_invariant
#print axioms run_remaining
#print axioms order_perm
#print axioms order_checked

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.TwoSum.Sparse
