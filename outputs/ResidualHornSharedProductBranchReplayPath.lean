import ResidualHornSharedProductBranchReplayBarrier

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open SharedJoinHardness (Joint)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Support (Pins)

set_option maxHeartbeats 2400000
set_option maxRecDepth 19000

private theorem close_keeps (es : Edges) {a : Assignment} (cover : Cover es a) :
    (ProductClosure.close (frame es)).Holds (moments a) := by
  apply ProductClosure.finish_preserves
  refine ⟨lift_sound (frame_thin es) ((cnf_exact ..).mpr cover) (fun _ h => nomatch h),?_⟩
  intro uv _
  simp [ProductClosure.genuine,ProductClosure.read,moments_single,moments_product,Bool.mul_eq_and]

theorem branch_keeps {es : Edges} {u : Nat} (used : u ∈ coordinateNames (frame es)) (b : Bool) :
    Keeps es [(u,b)] (ProductAnchors.branch (ProductAnchors.prepare (frame es)) (ProductClosure.close (frame es)) u b) := by
  intro a cover agrees
  have atAnchor := agrees (u,b) (by simp)
  have active := ProductAnchors.branch_model (ctx := ProductAnchors.prepare (frame es)) (u := u)
    used (moments_coupled _ a) (fun _ h => ProductAnchors.pair_scope h) (close_keeps es cover)
  simpa only [moments_single,atAnchor] using active

private theorem branch_pins {es : Edges} {u : Nat} {b : Bool} {z : Assignment}
    (on : (ProductAnchors.branch (ProductAnchors.prepare (frame es)) (ProductClosure.close (frame es)) u b).Holds z) :
    z (single u) = b ∧
      (∀ v ∈ coordinateNames (frame es),z (product u v) = (b && z (single v))) ∧ (lift (frame es)).Holds z := by
  have base := (AffineRelativeBasis.holds_append ..).mp (ProductClosure.install_base on)
  obtain ⟨chosen,products⟩ := (ProductAnchors.pins_exact ..).mp base.1
  exact ⟨chosen,products,ProductClosure.install_base base.2⟩

private theorem row_in_lift {es : Edges} {e : Nat × Nat} (here : e ∈ es) :
    clauseRow [(e.1,true),(e.2,true)] ∈ lift (frame es) := by
  have row : [(e.1,true),(e.2,true)] ∈ (frame es).1 := List.mem_map_of_mem here
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem row))

private theorem branch_forces {es : Edges} (u : Nat) (b : Bool) (z : Assignment)
    (on : (ProductAnchors.branch (ProductAnchors.prepare (frame es)) (ProductClosure.close (frame es)) u b).Holds z)
    (v : Nat) (hot : forced es [(u,b)] v = true) : readback z v = true := by
  obtain ⟨chosen,products,equations⟩ := branch_pins on
  rcases (forced_exact ..).mp hot with pinned | ⟨w,cold,adjacent⟩
  · obtain ⟨rfl,bit⟩ := Prod.mk.inj (List.mem_singleton.mp pinned)
    exact chosen.trans bit.symm
  · obtain ⟨atAnchor,bit⟩ := Prod.mk.inj (List.mem_singleton.mp cold)
    subst w
    have offAt := chosen.trans bit.symm
    have productZero (scope : v ∈ coordinateNames (frame es)) : z (product u v) = false := by
      rw [products v scope,← bit]
      rfl
    rcases adjacent with e | e
    · have coupl : z (product v u) = z (single v) * z (single u) := by
        rw [ProductClosure.product_comm v u,productZero (left_named e),offAt]
        cases z (single v) <;> rfl
      have row : Clause.eval (readback z) [(v,true),(u,true)] = true :=
        (binary_exact z (v,true) (u,true) coupl).mp (equations _ (row_in_lift e))
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,readback,offAt] using row
    · have coupl : z (product u v) = z (single u) * z (single v) := by
        rw [productZero (right_named e),offAt]
        rfl
      have row : Clause.eval (readback z) [(u,true),(v,true)] = true :=
        (binary_exact z (u,true) (v,true) coupl).mp (equations _ (row_in_lift e))
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval,readback,offAt] using row

theorem single_coherent {es : Edges} {color : Assignment} (proper : Bipartite es color)
    (u : Nat) (b : Bool) : Coherent es [(u,b)] := by
  intro v cold
  have entry : (v,false) ∈ ([(u,b)] : Pins) := List.contains_iff_mem.mp cold
  obtain ⟨atAnchor,bit⟩ := Prod.mk.inj (List.mem_singleton.mp entry)
  subst v
  subst b
  apply Bool.eq_false_iff.mpr
  intro h
  rcases (forced_exact ..).mp h with conflict | ⟨w,h,adjacent⟩
  · simp at conflict
  · obtain ⟨atAnchor,_⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    subst w
    have loop : (u,u) ∈ es := adjacent.elim id id
    exact proper (u,u) loop rfl

theorem check_exact {es : Edges} {ps : Pins} {F : Equations}
    (agrees : ∀ v ∈ coordinateNames (frame es),projection (sample (coordinateNames (frame es)) F) v = forced es ps v) :
    frameCheck (frame es) (sample (coordinateNames (frame es)) F) = true ↔ Cover es (forced es ps) := by
  rw [frameCheck,show (frame es).1 = cnf es from rfl,cnf_exact]
  constructor <;> intro h e he <;> have result := h e he
  · rwa [agrees _ (left_named he),agrees _ (right_named he)] at result
  · rwa [agrees _ (left_named he),agrees _ (right_named he)]

theorem single_replay_exact {es : Edges} {color : Assignment} (proper : Bipartite es color)
    {u : Nat} (used : u ∈ coordinateNames (frame es)) (b : Bool) :
    hits (frameCheck (frame es)) (start (frame es) (coordinateNames (frame es))) u b = true ↔
      Cover es (forced es [(u,b)]) := by
  obtain ⟨live,agrees⟩ := replay_projection (single_coherent proper u b) proper (branch_keeps used b)
    (coordinateNames (frame es)) (branch_forces u b)
  rw [hits_exact]
  exact ⟨fun h => (check_exact agrees).mp h.2,fun h => ⟨live,(check_exact agrees).mpr h⟩⟩

theorem anchor_hull_declines {es : Edges} {color : Assignment} (proper : Bipartite es color)
    (nonempty : es ≠ []) : ProductAnchors.solve (frame es) = none := by
  have keep : Keeps es [] (ProductAnchors.refineBoard (frame es)) := by
    intro a cover _
    exact ProductAnchors.iterate_preserves (fun _ h => ProductAnchors.pair_scope h) _
      (close_keeps es cover) (moments_coupled _ a)
  obtain ⟨z,on,zero⟩ := forced_projection (by simp [Coherent,off]) proper keep
  have live := (XORSAT.solve_eq_true_iff _).mpr ⟨z,on⟩
  have loose : ¬ ProductClosure.tight (ProductAnchors.refineBoard (frame es))
      (ProductAnchors.prepare (frame es)).2.1 = true := by
    intro tight
    have coupled : Coupled (coordinateNames (frame es)) z :=
      ProductClosure.all_products ((ProductClosure.tight_exact ..).mp tight z on)
    have liftOn : (lift (frame es)).Holds z := ProductClosure.install_base (ProductAnchors.refine_inherits _ z on)
    have ordinary := (cnf_exact ..).mp (lift_coupled_model (frame_thin es) liftOn coupled).1
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ nonempty
    simpa [zero,forced,off] using ordinary e he
  have thin : (frame es).1.all binaryCheck = true :=
    List.all_eq_true.mpr fun _ h => decide_eq_true (frame_thin es _ h)
  simp [ProductAnchors.solve,ProductAnchors.decideAt,thin,live,loose]

def path (n : Nat) : Edges := (List.range n).map fun i => (i,i+1)

theorem path_bipartite (n : Nat) : Bipartite (path n) (fun v => v % 2 == 1) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
  change (i % 2 == 1) ≠ ((i+1) % 2 == 1)
  by_cases left : i % 2 = 1
  · have right : (i+1) % 2 ≠ 1 := by omega
    simp [left,right]
  · have right : (i+1) % 2 = 1 := by omega
    simp [left,right]

theorem path_reaches (n : Nat) {v : Nat} (within : v ≤ n) :
    Relation.ReflTransGen (Adj (path n)) 0 v := by
  induction v with
  | zero => exact .refl
  | succ v ih =>
    exact .tail (ih (by omega)) (.inl (List.mem_map_of_mem (List.mem_range.mpr (by omega : v < n))))

theorem path_named_reaches (n : Nat) {v : Nat} (used : v ∈ coordinateNames (frame (path n))) :
    Relation.ReflTransGen (Adj (path n)) 0 v := by
  apply path_reaches
  rw [coordinateNames,List.mem_dedup,List.mem_append] at used
  rcases used with ordinary | affine
  · obtain ⟨r,hr,b,hb⟩ := CNF.mem_vars.mp ordinary
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
    have within := List.mem_range.mp hi
    rcases List.mem_cons.mp hb with left | right
    · have eq := congrArg Prod.fst left
      change v = i at eq
      omega
    · have eq := congrArg Prod.fst (List.mem_singleton.mp right)
      change v = i+1 at eq
      omega
  · obtain ⟨_,none,_⟩ := XORSAT.mem_labels.mp affine
    exact (List.not_mem_nil none).elim

theorem path_adjacent {n u v : Nat} (touch : Adj (path n) u v) : u + 1 = v ∨ v + 1 = u := by
  rcases touch with left | right
  · obtain ⟨i,_,h⟩ := List.mem_map.mp left
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact .inl rfl
  · obtain ⟨i,_,h⟩ := List.mem_map.mp right
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact .inr rfl

/-- Middle edges of disjoint four-vertex intervals certify a linear pin lower bound. -/
theorem path_forced_requires (k : Nat) (ps : Pins) (hit : Cover (path (4*k)) (forced (path (4*k)) ps)) :
    k ≤ ps.length := by
  let blocks := (ps.map fun l => l.1 / 4).toFinset
  have named {i v : Nat} (inside : 4*i+1 ≤ v ∧ v ≤ 4*i+2)
      (hot : forced (path (4*k)) ps v = true) : i ∈ blocks := by
    rcases (forced_exact ..).mp hot with pin | ⟨u,pin,adjacent⟩
    · have key : v / 4 = i := by omega
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(v,true),pin,key⟩)
    · have near := path_adjacent adjacent
      have key : u / 4 = i := by omega
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(u,false),pin,key⟩)
  have each : Finset.range k ⊆ blocks := by
    intro i hi
    have below : i < k := Finset.mem_range.mp hi
    have edge : (4*i+1,4*i+2) ∈ path (4*k) := by
      exact List.mem_map.mpr ⟨4*i+1,List.mem_range.mpr (by omega),rfl⟩
    rcases hit _ edge with left | right
    · exact named (v := 4*i+1) (by omega) left
    · exact named (v := 4*i+2) (by omega) right
  calc
    k = (Finset.range k).card := (Finset.card_range k).symm
    _ ≤ blocks.card := Finset.card_le_card each
    _ ≤ ps.length := by simpa [blocks] using List.toFinset_card_le (ps.map fun l => l.1 / 4)

theorem path_replay_requires {k : Nat} {ps : Pins} {F : Equations}
    (ok : Coherent (path (4*k)) ps) (keeps : Keeps (path (4*k)) ps F)
    (must : ∀ z,F.Holds z → ∀ v,forced (path (4*k)) ps v = true → readback z v = true)
    (hit : frameCheck (frame (path (4*k))) (sample (coordinateNames (frame (path (4*k)))) F) = true) :
    k ≤ ps.length := by
  have agrees := (replay_projection ok (path_bipartite _) keeps (coordinateNames (frame (path (4*k)))) must).2
  exact path_forced_requires k ps ((check_exact agrees).mp hit)

theorem connected_paths_still_decline (k : Nat) (enough : 2 ≤ k) :
    Joint (frame (path (4*k))) ∧ solve (frame (path (4*k))) = none := by
  have nonempty : path (4*k) ≠ [] := by
    intro h
    have edge : (0,1) ∈ path (4*k) :=
      List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
    simp [h] at edge
  have no : frameHit (frame (path (4*k))) = false := by
    apply Bool.eq_false_iff.mpr
    intro got
    obtain ⟨u,used,b,hit⟩ := (scan_exact ..).mp got
    have contradiction := path_forced_requires k [(u,b)] ((single_replay_exact (path_bipartite _) used b).mp hit)
    simp at contradiction
    omega
  exact ⟨⟨fun _ => true,(cnf_exact ..).mpr (fun _ _ => .inl rfl),fun _ h => nomatch h⟩,
    by simp [solve,no,anchor_hull_declines (path_bipartite _) nonempty]⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.BranchReplay.Barrier
