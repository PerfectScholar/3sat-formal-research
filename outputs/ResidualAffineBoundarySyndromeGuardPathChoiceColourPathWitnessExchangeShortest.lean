import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathWitnessExchangeSearch

/-! Connect the executable marks to shortest exchange paths. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange

set_option maxHeartbeats 1000000
set_option maxRecDepth 4400

private abbrev stage (pool : Edges) (n : Nat) : Edges := (extend pool)^[n] []

/-- The first reachable round is one more than this index. -/
def Depth (pool : Edges) (r n : Nat) : Prop :=
  CanReach pool (n+1) r ∧ ¬ CanReach pool n r

theorem reach_mono {pool : Edges} {r n m : Nat}
    (le : n ≤ m) (yes : CanReach pool n r) : CanReach pool m r := by
  obtain ⟨k,rfl⟩ := Nat.le.dest le
  clear le
  induction k with
  | zero => exact yes
  | succ k ih => exact .inl ih

theorem depth_unique {pool : Edges} {r a b : Nat} (x : Depth pool r a) (y : Depth pool r b) : a = b := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact y.2 (reach_mono lt x.1)
  · exact x.2 (reach_mono gt y.1)

private theorem stage_filter (pool : Edges) (n : Nat) :
    ∃ test : Edge → Bool, stage pool n = pool.filter test := by
  cases n with
  | zero => exact ⟨fun _ => false,by simp [stage]⟩
  | succ n =>
    refine ⟨fun e => (stage pool n).contains e ||
      (!known (stage pool n) e.1.1 && reachesMarked (stage pool n) e),?_⟩
    exact Function.iterate_succ_apply' (extend pool) n []

private theorem mark_later {pool : Edges} {r n m : Nat} (le : n ≤ m)
    (was : known (stage pool n) r = true) : mark (stage pool m) r = mark (stage pool n) r := by
  obtain ⟨k,rfl⟩ := Nat.le.dest le
  clear le
  induction k with
  | zero => rfl
  | succ k ih =>
    have now : known (stage pool (n+k)) r = true := by simpa only [known,ih] using was
    change mark ((extend pool)^[n+(k+1)] []) r = _
    rw [Nat.add_succ,Function.iterate_succ_apply']
    exact (keep_mark (stage_filter pool (n+k)) now).trans ih

private theorem at_depth_of_known {pool : Edges} {r : Nat} (h : known (close pool) r = true) :
    ∃ n < pool.length,Depth pool r n := by
  classical
  let has : ∃ n, CanReach pool n r := (close_all_routes pool r).mp h
  have found : CanReach pool (Nat.find has) r := Nat.find_spec has
  have room : Nat.find has ≤ pool.length := Nat.find_min' has ((close_exact pool r).mp h)
  cases size : Nat.find has with
  | zero => rw [size] at found; exact found.elim
  | succ n =>
    refine ⟨n,by omega,?_⟩
    exact ⟨by simpa only [size] using found,Nat.find_min has (by rw [size]; omega)⟩

private theorem first_edge {pool : Edges} {r n : Nat} {e : Edge}
    (d : Depth pool r n) (room : n < pool.length) (read : mark (close pool) r = some e) :
    e ∈ pool ∧ e.1.1 = r ∧
      match n,e.2 with
      | 0,none => True
      | k+1,some t => Depth pool t k
      | _,_ => False := by
  have yes := (mark_layers_exact pool (n+1) r).mpr d.1
  have absent : known (stage pool n) r = false := Bool.eq_false_iff.mpr
    (fun h => d.2 ((mark_layers_exact pool n r).mp h))
  have kept := mark_later (Nat.succ_le_of_lt room) yes
  change mark (stage pool pool.length) r = some e at read
  rw [kept] at read
  change mark ((extend pool)^[n+1] []) r = some e at read
  rw [Function.iterate_succ_apply'] at read
  obtain ⟨used,source,dest⟩ := first_mark_target absent read
  refine ⟨used,source,?_⟩
  cases z : e.2 with
  | none =>
    cases n with
    | zero => trivial
    | succ n =>
      exfalso
      exact d.2 (.inr ⟨e,used,source,by simp [z]⟩)
  | some t =>
    have knownNow : CanReach pool n t := (mark_layers_exact pool n t).mp (by simpa [reachesMarked,z] using dest)
    cases n with
    | zero => exact knownNow.elim
    | succ k =>
      exact ⟨knownNow,fun earlier => d.2 (.inr ⟨e,used,source,by simpa [z] using earlier⟩)⟩

/-- Edges read from the final marks descend through consecutive first rounds. -/
inductive Shortest (pool : Edges) : Nat → Nat → Edges → Prop where
  | terminal {p : Pick} (d : Depth pool p.1 0)
      (read : mark (close pool) p.1 = some (p,none)) : Shortest pool p.1 0 [(p,none)]
  | hop {p : Pick} {t n : Nat} {tail : Edges} (d : Depth pool p.1 (n+1))
      (read : mark (close pool) p.1 = some (p,some t))
      (rest : Shortest pool t n tail) : Shortest pool p.1 (n+1) ((p,some t) :: tail)

theorem Shortest.depth {pool : Edges} {r n : Nat} {es : Edges} (run : Shortest pool r n es) :
    Depth pool r n := by
  cases run with
  | terminal d => exact d
  | hop d => exact d

private theorem shortest_from_depth {pool : Edges} {r n : Nat}
    (d : Depth pool r n) (room : n < pool.length) : ∃ es,Shortest pool r n es := by
  induction n generalizing r with
  | zero =>
    have seen := (close_all_routes pool r).mpr ⟨1,d.1⟩
    cases read : mark (close pool) r with
    | none => simp [known,read] at seen
    | some e =>
      obtain ⟨p,link⟩ := e
      obtain ⟨_,same,shape⟩ := first_edge d room read
      change p.1 = r at same
      subst r
      cases link with
      | none => exact ⟨_,.terminal d read⟩
      | some _ => exact False.elim shape
  | succ k ih =>
    have seen := (close_all_routes pool r).mpr ⟨k+2,d.1⟩
    cases read : mark (close pool) r with
    | none => simp [known,read] at seen
    | some e =>
      obtain ⟨p,link⟩ := e
      obtain ⟨_,same,shape⟩ := first_edge d room read
      change p.1 = r at same
      subst r
      cases link with
      | none => exact False.elim shape
      | some t =>
        obtain ⟨rest,tail⟩ := ih shape (by omega)
        exact ⟨_,.hop d read tail⟩

theorem close_has_shortest {pool : Edges} {r : Nat} (h : known (close pool) r = true) :
    ∃ n < pool.length,∃ es,Shortest pool r n es := by
  obtain ⟨n,room,d⟩ := at_depth_of_known h
  exact ⟨n,room,shortest_from_depth d room⟩

theorem Shortest.sources {pool : Edges} {r n : Nat} {es : Edges} (run : Shortest pool r n es) :
    (∃ e ∈ es,e.1.1 = r) ∧ ∀ e ∈ es,e ∈ pool ∧ ∃ k ≤ n,Depth pool e.1.1 k := by
  have inPool : (close pool).Sublist pool := by
    unfold close
    cases h : pool.length with
    | zero => simp
    | succ n => rw [Function.iterate_succ_apply']; exact extend_sublist .. 
  induction run with
  | @terminal p d read =>
    refine ⟨⟨(p,none),by simp,rfl⟩,?_⟩
    intro e mem
    rcases List.mem_singleton.mp mem with rfl
    exact ⟨inPool.subset (mark_mem read),0,Nat.le_refl _,d⟩
  | @hop p target k tail d read _ ih =>
    refine ⟨⟨(p,some target),by simp,rfl⟩,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ⟨inPool.subset (mark_mem read),_,Nat.le_refl _,d⟩
    · obtain ⟨used,k,h,hd⟩ := ih.2 e tail
      exact ⟨used,k,Nat.le_succ_of_le h,hd⟩

private theorem Shortest.run_steps {pool : Edges} {r n : Nat} {es : Edges} (run : Shortest pool r n es)
    (accum : Picks) :
    (step (close pool))^[n+1] (some r,accum) = (none,es.reverse.map Prod.fst ++ accum) := by
  induction run generalizing accum with
  | terminal d read => simp [step,read]
  | hop d read rest ih =>
    rw [Function.iterate_succ_apply]
    simp only [step,Option.bind_some,read]
    rw [ih]
    simp [List.reverse_cons,List.map_append,List.append_assoc]

theorem Shortest.follow {pool : Edges} {r n : Nat} {es : Edges} (run : Shortest pool r n es)
    (room : n < pool.length) :
    follow pool r = (none,es.reverse.map Prod.fst) := by
  obtain ⟨k,total⟩ := Nat.le.dest (Nat.succ_le_of_lt room)
  change (step (close pool))^[pool.length] (some r,[]) = _
  rw [← total,Nat.add_comm,Function.iterate_add_apply,run.run_steps]
  have done : step (close pool) (none,es.reverse.map Prod.fst) =
      (none,es.reverse.map Prod.fst) := rfl
  simpa only [List.append_nil] using Function.iterate_fixed done k

theorem no_short_hop {pool : Edges} {p : Pick} {t m n : Nat}
    (d : Depth pool p.1 n) (reaches : CanReach pool m t) (short : m+1 ≤ n) :
    (p,some t) ∉ pool := by
  intro used
  exact d.2 (reach_mono short (.inr ⟨_,used,rfl,reaches⟩))

theorem no_short_terminal {pool : Edges} {p : Pick} {n : Nat} (d : Depth pool p.1 n)
    (long : 0 < n) : (p,none) ∉ pool := by
  intro used
  exact d.2 (reach_mono long (show CanReach pool 1 p.1 from .inr ⟨_,used,rfl,True.intro⟩))

theorem Shortest.unique_rows {pool : Edges} {r n : Nat} {es : Edges} (run : Shortest pool r n es) :
    (es.map (fun e => e.1.1)).Nodup := by
  induction run with
  | terminal => simp
  | @hop p t k tail d read rest ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_,ih⟩
    intro same
    obtain ⟨e,used,eq⟩ := List.mem_map.mp same
    obtain ⟨_,m,small,earlier⟩ := rest.sources.2 e used
    rw [eq] at earlier
    have clash := depth_unique earlier d
    omega

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Witness.Exchange
