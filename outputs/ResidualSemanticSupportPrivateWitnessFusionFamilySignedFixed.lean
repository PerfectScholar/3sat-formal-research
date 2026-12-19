import ResidualSemanticSupportPrivateWitnessFusionFamilySignedCost
import ResidualSemanticSupportPrivateWitnessFusionFamilyFixed

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed

open Cslib.Logic.PL Turing.MultiTapeTM
open TwoTerminal (Names)
open Join (Factor Board Holds encNames encFactor)
open PairProjectionSupport (masks)

set_option maxHeartbeats 2500000
set_option maxRecDepth 18500

private theorem names_board {f : CNF Nat} {k : Nat} (shape : LinearTriples (f.map names) k) :
    (Join.fromCNF f).map Prod.fst = f.map names := by
  simp only [Join.fromCNF,List.map_map]
  apply List.map_congr_left
  intro r hr
  exact row_scope (shape.shape _ (List.mem_map_of_mem hr)).2.1

private theorem scopes_inj {ts : Board} (unique : (ts.map Prod.fst).Nodup)
    {l r : Factor} (hl : l ∈ ts) (hr : r ∈ ts) (same : l.1 = r.1) : l = r :=
  ((List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique) l hl r hr same

private theorem trial_absent {ts : Board} {k : Nat} (shape : LinearTriples (ts.map Prod.fst) k)
    {p : Sparse.Pair} (l : p.1 ∈ ts) (r : p.2 ∈ ts) :
    Join.trial ts p = none := by
  by_cases same : p.1 = p.2
  · simp [Join.trial,same]
  have distinct : p.1.1 ≠ p.2.1 := fun eq => same (scopes_inj shape.unique l r eq)
  have left : p.1.1 ∈ ts.map Prod.fst := List.mem_map_of_mem l
  have right : p.2.1 ∈ ts.map Prod.fst := List.mem_map_of_mem r
  have cannot : ¬ (Join.common p.1.1 (Join.remainder ts p.1)).all p.2.1.contains = true := by
    intro yes
    have contained (v : Nat) (inside : v ∈ p.1.1) : v ∈ p.2.1 := by
      obtain ⟨s,hs,off,both⟩ := shape.repeated _ left v inside
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
      have seen := Join.mem_common.mpr ⟨inside,t,Join.mem_remainder.mpr
        ⟨ht,fun eq => off (congrArg Prod.fst eq)⟩,both⟩
      exact List.contains_iff_mem.mp (List.all_eq_true.mp yes v seen)
    have three := (shape.shape _ left).1
    rcases hs : p.1.1 with _ | ⟨v,tail⟩
    · simp [hs] at three
    rcases tail with _ | ⟨w,tail⟩
    · simp [hs] at three
    have av : v ∈ p.1.1 := by simp [hs]
    have aw : w ∈ p.1.1 := by simp [hs]
    have eq := shape.overlap _ left _ right distinct v av (contained v av) w aw (contained w aw)
    have nd := (shape.shape _ left).2.1
    exact (List.nodup_cons.mp (hs ▸ nd)).1 (by simp [eq])
  simp [Join.trial,same,cannot]

private theorem cut_length {s : Names} {x : Nat} (unique : s.Nodup) (live : x ∈ s) :
    (s.filter (· != x)).length + 1 = s.length := by
  rw [← unique.erase_eq_filter x]
  have eq := (List.perm_cons_erase live).length_eq
  simp only [List.length_cons] at eq
  omega

private def privateHit (r : Clause Nat) (x : Nat) (a : Nat → Bool) : Prop :=
  ∃ l ∈ r, l.1 ≠ x ∧ a l.1 = l.2

private theorem forced_if_no_hit {r : Clause Nat} {a : Nat → Bool} {v x : Nat}
    (unique : (names r).Nodup) (used : v ∈ names r) (off : v ≠ x)
    (none : ¬ privateHit r x a) : a v = decide ((v,false) ∈ r) := by
  obtain ⟨⟨w,b⟩,hit,same⟩ := List.mem_map.mp used
  change w = v at same
  subst w
  have outside : a v ≠ b := fun eq => none ⟨(v,b),hit,off,eq⟩
  cases b
  · rw [decide_eq_true hit]
    cases value : a v <;> simp_all
  · have no : (v,false) ∉ r := fun h => by
      have eq := unique_polarity unique hit h
      contradiction
    rw [decide_eq_false no]
    cases value : a v <;> simp_all

private theorem two_satisfy {r t : Clause Nat} {x : Nat} {a : Nat → Bool}
    (left : x ∈ names r) (right : x ∈ names t)
    (someHit : privateHit r x a ∨ privateHit t x a) :
    ∃ c : Nat → Bool, (∀ v ≠ x, c v = a v) ∧ r.eval c = true ∧ t.eval c = true := by
  obtain ⟨⟨lv,lb⟩,ll,lex⟩ := List.mem_map.mp left
  obtain ⟨⟨rv,rb⟩,rr,rex⟩ := List.mem_map.mp right
  change lv = x at lex
  change rv = x at rex
  subst lv rv
  rcases someHit with ⟨l,hl,off,hit⟩ | ⟨l,hl,off,hit⟩
  · let c (v : Nat) := if v = x then rb else a v
    exact ⟨c,fun v h => ite_eq_right h,
      (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(ite_eq_right off).trans hit⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨(x,rb),rr,ite_eq_left rfl⟩⟩
  · let c (v : Nat) := if v = x then lb else a v
    exact ⟨c,fun v h => ite_eq_right h,
      (Clause.eval_eq_true_iff ..).mpr ⟨(x,lb),ll,ite_eq_left rfl⟩,
      (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(ite_eq_right off).trans hit⟩⟩

private theorem visible_private {ts : Board} {p : Sparse.Pair} {k : Nat}
    (shape : LinearTriples (ts.map Prod.fst) k) (l : p.1 ∈ ts) (r : p.2 ∈ ts)
    (distinct : p.1.1 ≠ p.2.1) {x : Nat} (xl : x ∈ p.1.1) (xr : x ∈ p.2.1) :
    ((p.1.1.filter (· != x)) ++ (p.2.1.filter (· != x))) ⊆ Sparse.boundary ts p := by
  intro v hv
  have s : p.1.1 ∈ ts.map Prod.fst := List.mem_map_of_mem l
  have t : p.2.1 ∈ ts.map Prod.fst := List.mem_map_of_mem r
  have outside : ∃ u ∈ ts, u ≠ p.1 ∧ u ≠ p.2 ∧ v ∈ u.1 := by
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨a,off⟩ := List.mem_filter.mp h
      obtain ⟨u,hu,diff,seen⟩ := shape.repeated _ s v a
      obtain ⟨old,listed,rfl⟩ := List.mem_map.mp hu
      refine ⟨old,listed,fun e => diff (congrArg Prod.fst e),?_ ,seen⟩
      intro eq
      exact (bne_iff_ne.mp off) (shape.overlap _ s _ t distinct x xl xr v a (eq ▸ seen))
    · obtain ⟨b,off⟩ := List.mem_filter.mp h
      obtain ⟨u,hu,diff,seen⟩ := shape.repeated _ t v b
      obtain ⟨old,listed,rfl⟩ := List.mem_map.mp hu
      refine ⟨old,listed,?_ ,fun e => diff (congrArg Prod.fst e),seen⟩
      intro eq
      exact (bne_iff_ne.mp off) (shape.overlap _ s _ t distinct x xl xr v (eq ▸ seen) b)
  obtain ⟨u,hu,a,b,on⟩ := outside
  refine Sparse.mem_boundary.mpr ⟨?_,u,Sparse.mem_rest.mpr ⟨hu,a,b⟩,on⟩
  exact (List.mem_append.mp hv).imp (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)

theorem pair_grows {f : CNF Nat} {k : Nat} (shape : LinearTriples (f.map names) k)
    {p : Sparse.Pair} (l : p.1 ∈ Join.fromCNF f) (r : p.2 ∈ Join.fromCNF f)
    (different : p.1 ≠ p.2) (shared : Sparse.shared p.1 p.2 ≠ []) :
    Peak.bits (Join.fromCNF f) < Peak.bits (Sparse.replace (Join.fromCNF f) p) := by
  let ts := Join.fromCNF f
  have geometry : LinearTriples (ts.map Prod.fst) k := by rwa [names_board shape]
  have nd := List.Nodup.of_map Prod.fst geometry.unique
  have total := Peak.Batch.rest_bits (ts := ts) different
  rw [Peak.Batch.removedCost,nd.count_of_mem l,nd.count_of_mem r,Nat.one_mul,Nat.one_mul] at total
  obtain ⟨c,hc,ceq⟩ := List.mem_map.mp l
  obtain ⟨d,hd,deq⟩ := List.mem_map.mp r
  have sc := shape.shape _ (List.mem_map_of_mem hc)
  have sd := shape.shape _ (List.mem_map_of_mem hd)
  have lc : c.length = 3 := by simpa [names] using sc.1
  have ld : d.length = 3 := by simpa [names] using sd.1
  have cScope : p.1.1 = names c := (congrArg Prod.fst ceq).symm.trans (row_scope sc.2.1)
  have dScope : p.2.1 = names d := (congrArg Prod.fst deq).symm.trans (row_scope sd.2.1)
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ shared
  obtain ⟨xl,xr⟩ := Sparse.mem_shared.mp hx
  have xC : x ∈ names c := cScope ▸ xl
  have xD : x ∈ names d := dScope ▸ xr
  have distinct : p.1.1 ≠ p.2.1 := fun eq => different (scopes_inj geometry.unique l r eq)
  have across (v : Nat) (hc' : v ∈ names c) (hd' : v ∈ names d) : v = x :=
    shape.overlap _ (List.mem_map_of_mem hc) _ (List.mem_map_of_mem hd)
      (fun eq => distinct (cScope.trans (eq.trans dScope.symm))) x xC xD v hc' hd'
  let free := ((names c).filter (· != x)) ++ ((names d).filter (· != x))
  let border := Sparse.boundary ts p
  let bad := free.filter (fun v => decide ((v,false) ∈ c ∨ (v,false) ∈ d))
  have ndFree : free.Nodup := by
    apply (sc.2.1.filter _).append (sd.2.1.filter _)
    intro v h j
    exact (bne_iff_ne.mp (List.mem_filter.mp h).2) (across v (List.mem_filter.mp h).1 (List.mem_filter.mp j).1)
  have four : free.length = 4 := by
    have left := cut_length sc.2.1 xC
    have right := cut_length sd.2.1 xD
    have lSize := sc.1
    have rSize := sd.1
    simp only [free,List.length_append]
    exact by omega
  have widths : uniform k free := by
    intro v h
    rcases List.mem_append.mp h with h | h
    · exact sc.2.2 v (List.mem_filter.mp h).1
    · exact sd.2.2 v (List.mem_filter.mp h).1
  have onBorder : free ⊆ border := by
    simpa only [free,border,cScope,dScope] using visible_private geometry l r distinct xl xr
  have accepted (row : Names) (hr : row ∈ masks free.length free) (neq : row ≠ bad) :
      ∃ a : Nat → Bool, (∀ v ∈ free,a v = row.contains v) ∧ Holds a (Sparse.fuse border p) := by
    have good : privateHit c x row.contains ∨ privateHit d x row.contains := by
      by_contra none
      push Not at none
      apply neq
      rw [← reconstruct (masks_subset hr) ndFree]
      apply List.filter_congr
      intro v hv
      rcases List.mem_append.mp hv with h | h
      · obtain ⟨a,off⟩ := List.mem_filter.mp h
        have absent : v ∉ names d := fun vn => (bne_iff_ne.mp off) (across v a vn)
        have no : (v,false) ∉ d := fun h' => absent (List.mem_map_of_mem h')
        simpa [no] using forced_if_no_hit sc.2.1 a (bne_iff_ne.mp off) none.1
      · obtain ⟨a,off⟩ := List.mem_filter.mp h
        have absent : v ∉ names c := fun vn => (bne_iff_ne.mp off) (across v vn a)
        have no : (v,false) ∉ c := fun h' => absent (List.mem_map_of_mem h')
        simpa [no] using forced_if_no_hit sd.2.1 a (bne_iff_ne.mp off) none.2
    obtain ⟨a,agree,satC,satD⟩ := two_satisfy xC xD good
    refine ⟨a,fun v hv => agree v (by intro eq; subst v; simp [free] at hv),?_⟩
    apply (Sparse.fuse_exact (fun _ h => (Sparse.mem_boundary.mp h).1) a).mpr
    exact ⟨a,fun _ _ => rfl,
      ceq ▸ (Join.row_factor_exact lc.le a).mpr satC,
      deq ▸ (Join.row_factor_exact ld.le a).mpr satD⟩
  have rows := almost_full_projection (f := Sparse.fuse border p) rfl onBorder ndFree widths
    (show bad.Sublist free from List.filter_sublist) accepted
  have borderCost := list_cost_inclusion encNat ndFree onBorder
  change (encNames free).length ≤ (encNames border).length at borderCost
  rw [names_length free widths,four] at borderCost
  rw [four] at rows
  have costC := (row_cost lc sc.2.1 sc.2.2).2
  have costD := (row_cost ld sd.2.1 sd.2.2).2
  rw [ceq] at costC
  rw [deq] at costD
  have frame : (encFactor (Sparse.fuse border p)).length =
      2*(encNames border).length+1+(encList encNames (Sparse.fuse border p).2).length :=
    length_encPair (Sparse.fuse border p)
  rw [Sparse.replace,Peak.Batch.bits_cons]
  unfold Peak.Batch.weight at total ⊢
  change Peak.bits ts < Peak.bits (Sparse.rest ts p) + (2*(encFactor (Sparse.fuse border p)).length+1)
  rw [frame]
  norm_num at rows
  omega

theorem sparse_fixed {f : CNF Nat} {k : Nat} (shape : LinearTriples (f.map names) k) :
    Sparse.step (Join.fromCNF f) = none := by
  have geometry : LinearTriples ((Join.fromCNF f).map Prod.fst) k := by rwa [names_board shape]
  have noTrial : Join.step (Join.fromCNF f) = none := by
    unfold Join.step
    apply List.findSome?_eq_none_iff.mpr
    intro p hp
    obtain ⟨l,r⟩ := Join.mem_pairs.mp hp
    exact trial_absent geometry l r
  simp only [Sparse.step,noTrial,Option.orElse_none]
  apply List.findSome?_eq_none_iff.mpr
  intro p hp
  obtain ⟨l,r⟩ := Join.mem_pairs.mp hp
  cases h : Sparse.offer (Join.fromCNF f) p with
  | none => rfl
  | some out =>
    obtain ⟨ne,result,fits⟩ := Sparse.offer_result h
    have shared : Sparse.shared p.1 p.2 ≠ [] := by
      intro empty
      simp [Sparse.offer,empty] at h
    have strict := pair_grows shape l r ne shared
    rw [result] at strict
    exact (Nat.not_le_of_gt strict fits).elim

theorem sparse_run_fixed {f : CNF Nat} {k : Nat} (shape : LinearTriples (f.map names) k) :
    Sparse.run (Join.fromCNF f) = Join.fromCNF f := by
  have one : Sparse.advance (Join.fromCNF f) = Join.fromCNF f := by
    simp [Sparse.advance,sparse_fixed shape]
  have all (n : Nat) : Sparse.advance^[n] (Join.fromCNF f) = Join.fromCNF f := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,one]
  exact all _

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join.Sparse.Peak.Tagged.History.Family.Signed
