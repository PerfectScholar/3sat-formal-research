import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitIncidence
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitNormalized

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines

open DensePairs.SoftLock.PairBand (linkRows)

set_option maxHeartbeats 1700000

private def termRows (ts : List UnitTerm) (i : Fin ts.length) : List Coupling :=
  (terminalDiagonals ts i).map lockRow ++ (terminalInteractions ts i).flatMap bondRows

private def syncRows (p : Key) : List Coupling :=
  [lockRow (p.1,2), lockRow (p.2,2)] ++ bondRows (p,-4)

private theorem rows_of_term {ts : List UnitTerm} {i : Fin ts.length} {r : Coupling}
    (used : r ∈ termRows ts i) : ∃ b : Bool, r.1.1/2 = terminal (port i b) := by
  rcases List.mem_append.mp used with lock | cross
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp lock
    cases h : ts[i.val] <;> simp [terminalDiagonals,h] at hd
    subst d
    rw [lock_name]
    exact ⟨false,by simp [pairOf]⟩
  · obtain ⟨c,hc,hr⟩ := List.mem_flatMap.mp cross
    cases h : ts[i.val] <;> simp [terminalInteractions,h] at hc
    subst c
    rcases edge_orientation (link_owners hr) with ⟨a,_⟩ | ⟨a,_⟩
    · exact ⟨false,a⟩
    · exact ⟨true,a⟩

private theorem rows_of_sync {p : Key} {r : Coupling} (used : r ∈ syncRows p) :
    r.1.1/2 = p.1 ∨ r.1.1/2 = p.2 := by
  rcases List.mem_append.mp used with lock | cross
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at lock
    rcases lock with rfl | rfl <;> rw [lock_name] <;> simp [pairOf]
  · rcases edge_orientation (link_owners cross) with ⟨a,_⟩ | ⟨a,_⟩
    · exact .inl a
    · exact .inr a

private theorem term_roster_owner {ts : List UnitTerm} {i : Fin ts.length} {r : Coupling}
    (used : r ∈ termRows ts i) : (r.1.1/2)/width (2*ts.length)/2 = i.val := by
  obtain ⟨b,eq⟩ := rows_of_term used
  rw [eq]
  have slot : (port i b).val%2 < width (2*ts.length) := by unfold width; omega
  rw [show terminal (port i b)/width (2*ts.length) = (port i b).val from address_div _ slot]
  cases b <;> simp only [port,Bool.false_eq_true,ite_false,ite_true] <;> omega

private theorem sum_abs_bound (xs : List Int) (c : Nat) (limit : ∀ x ∈ xs, x.natAbs ≤ c) :
    xs.sum.natAbs ≤ c*xs.length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have a := limit y List.mem_cons_self
    have b := ih (fun v hv => limit v (List.mem_cons_of_mem _ hv))
    rw [List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one]
    exact (Int.natAbs_add_le _ _).trans (by omega)

private theorem local_summed_cap {rows : List Coupling} {k : Key} {c w : Nat}
    (len : rows.length ≤ c) (weights : ∀ r ∈ rows, r.2.natAbs ≤ w) :
    (summedWeight rows k).natAbs ≤ w*c := by
  unfold summedWeight
  have limited (z : Int) (hz : z ∈ ((rows.filter fun r => r.1 == k).map Prod.snd)) : z.natAbs ≤ w := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hz
    exact weights r (List.mem_of_mem_filter hr)
  apply (sum_abs_bound _ w limited).trans (Nat.mul_le_mul_left _ ?_)
  rw [List.length_map]
  exact (List.length_filter_le ..).trans len

private theorem term_rows_len (ts : List UnitTerm) (i : Fin ts.length) :
    (termRows ts i).length ≤ 4 := by
  cases h : ts[i.val] <;> simp [termRows,terminalDiagonals,terminalInteractions,h,bondRows,linkRows]

private theorem sync_rows_len (p : Key) : (syncRows p).length ≤ 6 := by
  simp [syncRows,bondRows,linkRows]

private theorem split_sum (m : Model) (k : Key) :
    summedWeight (unitFrame m).1.2 k =
      ((List.finRange (unitTerms m).length).map fun i => summedWeight (termRows (unitTerms m) i) k).sum+
      ((syncKeys (unitTerms m)).map fun p => summedWeight (syncRows p) k).sum := by
  have flatten {α : Type} (xs : List α) (f : α → List Coupling) :
      summedWeight (xs.flatMap f) k = (xs.map fun x => summedWeight (f x) k).sum := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,summedWeight_append,ih,List.map_cons,List.sum_cons]
  simp only [unitFrame,compile,unitModel,List.map_append,List.flatMap_append,summedWeight_append,glueCharges,
    glueBonds,List.map_flatMap,List.flatMap_assoc,List.flatMap_map,flatten,termRows,syncRows,List.map_cons,
    List.map_nil,List.sum_map_add,Int.reduceNeg,Int.reduceMul]
  exact add_add_add_comm _ _ _ _

private theorem all_terms_used (m : Model) (i : Fin (unitTerms m).length) :
    ∀ r ∈ termRows (unitTerms m) i, r ∈ (unitFrame m).1.2 := by
  intro r hr
  rcases List.mem_append.mp hr with lock | link
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp lock
    exact List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hd⟩)))
  · obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp link
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b,
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hb⟩),used⟩)

private theorem all_sync_used (m : Model) {p : Key} (hp : p ∈ syncKeys (unitTerms m)) :
    ∀ r ∈ syncRows p, r ∈ (unitFrame m).1.2 := by
  intro r hr
  rcases List.mem_append.mp hr with lock | link
  · have hh : r ∈ ([((p.1,2) : Nat × Int),(p.2,2)].map lockRow) := lock
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hh
    exact List.mem_append_left _ (List.mem_map_of_mem
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨p,hp,hd⟩)))
  · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(p,-4),
      List.mem_append_right _ (List.mem_map_of_mem hp),link⟩)

private theorem frame_abs_four (m : Model) {r : Coupling} (hr : r ∈ (unitFrame m).1.2) : r.2.natAbs ≤ 4 := by
  have palette := unit_frame_row_weights m r hr
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at palette
  omega

private theorem sum_ignore_absent {α : Type} (xs : List α) (f : α → Int) (keep : α → Bool)
    (absent : ∀ x ∈ xs, keep x = false → f x = 0) :
    (xs.map f).sum = ((xs.filter keep).map f).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    have zeroTail := ih (fun x hx => absent x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    cases h : keep a
    · simp [absent a List.mem_cons_self h,zeroTail]
    · simp [zeroTail]

private theorem term_total_cap (m : Model) (k : Key) :
    ((((List.finRange (unitTerms m).length).map fun i => summedWeight (termRows (unitTerms m) i) k).sum)).natAbs ≤ 16 := by
  let ts := unitTerms m
  let ix := (k.1/2)/width (2*ts.length)/2
  let chosen : Fin ts.length → Bool := fun i => i.val == ix
  have ignored (i : Fin ts.length) (_ : i ∈ List.finRange ts.length) (off : chosen i = false) :
      summedWeight (termRows ts i) k = 0 := by
    apply summedWeight_absent
    intro r hr eq
    have owner := term_roster_owner hr
    rw [eq] at owner
    exact (beq_eq_false_iff_ne.mp off) owner.symm
  rw [sum_ignore_absent _ _ chosen ignored]
  have length : ((List.finRange ts.length).filter chosen).length ≤ 1 :=
    filtered_projection_length ((List.nodup_finRange _).map Fin.val_injective) ix
  have localBound (z : Int) (hz : z ∈ (((List.finRange ts.length).filter chosen).map fun i => summedWeight (termRows ts i) k)) :
      z.natAbs ≤ 16 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
    exact local_summed_cap (term_rows_len ts i) (fun r hr => frame_abs_four m (all_terms_used m i r hr))
  exact (sum_abs_bound _ 16 localBound).trans (by simpa only [List.length_map] using Nat.mul_le_mul_left 16 length)

private theorem filter_pair_count {α : Type} (xs : List α) (f g : α → Bool) :
    (xs.filter fun x => f x || g x).length ≤ (xs.filter f).length+(xs.filter g).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases a : f x <;> cases b : g x <;> simp [a,b] <;> omega

private theorem sync_total_cap (m : Model) (k : Key) :
    ((((syncKeys (unitTerms m)).map fun p => summedWeight (syncRows p) k).sum)).natAbs ≤ 96 := by
  let ts := unitTerms m
  let hit (right : Bool) (p : Key) := endpoint right p == k.1/2
  let chosen (p : Key) := hit false p || hit true p
  have ignored (p : Key) (_ : p ∈ syncKeys ts) (off : chosen p = false) : summedWeight (syncRows p) k = 0 := by
    apply summedWeight_absent
    intro r hr eq
    have known := rows_of_sync hr
    rw [eq] at known
    obtain ⟨left,right⟩ := Bool.or_eq_false_iff.mp off
    exact known.elim (fun h => (beq_eq_false_iff_ne.mp left) h.symm)
      (fun h => (beq_eq_false_iff_ne.mp right) h.symm)
  rw [sum_ignore_absent _ _ chosen ignored]
  have length : ((syncKeys ts).filter chosen).length ≤ 4 := by
    rw [sync_keys_append,List.filter_append,List.length_append]
    have w := filter_pair_count (wireKeys (2*ts.length)) (hit false) (hit true)
    have l := filter_pair_count (contactKeys (termLabel ts)) (hit false) (hit true)
    have wl := wires_at_endpoint (2*ts.length) false (k.1/2)
    have wr := wires_at_endpoint (2*ts.length) true (k.1/2)
    have ll := contacts_at_endpoint (termLabel ts) false (k.1/2)
    have lr := contacts_at_endpoint (termLabel ts) true (k.1/2)
    dsimp only [chosen,hit] at *
    omega
  have localBound (z : Int) (hz : z ∈ (((syncKeys ts).filter chosen).map fun p => summedWeight (syncRows p) k)) :
      z.natAbs ≤ 24 := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact local_summed_cap (sync_rows_len p) (fun r hr => frame_abs_four m (all_sync_used m (List.mem_of_mem_filter hp) r hr))
  exact (sum_abs_bound _ 24 localBound).trans (by simpa only [List.length_map] using Nat.mul_le_mul_left 24 length)

theorem unit_frame_summed_weight_bound (m : Model) (k : Key) : (summedWeight (unitFrame m).1.2 k).natAbs ≤ 112 := by
  rw [split_sum]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (term_total_cap m k) (sync_total_cap m k))

private theorem unit_raw_row_sorted (m : Model) (r : Coupling) (hr : r ∈ (unitFrame m).1.2) :
    r.1.1 < r.1.2 := by
  rcases List.mem_append.mp hr with locks | links
  · obtain ⟨d,_,rfl⟩ := List.mem_map.mp locks
    rw [lock_name]
    simp [pairOf]
  · obtain ⟨b,hb,used⟩ := List.mem_flatMap.mp links
    have ordered := unit_interaction_sorted hb
    have row_order (w : Int) {x y : Nat} (lt : x < y) :
        (uniformRow w (x,y)).1.1 < (uniformRow w (x,y)).1.2 := by
      change (edge x y).1 < (edge x y).2
      rwa [show edge x y = (x,y) from ite_eq_left lt.le]
    simp only [bondRows,linkRows,List.mem_cons,List.mem_nil_iff,or_false] at used
    rcases used with rfl | rfl | rfl | rfl <;> apply row_order <;> simp only [pairOf] <;> omega

theorem unit_normalized_coefficient_bound (m : Model) (r : Coupling)
    (hr : r ∈ (Budget.normalize (unitFrame m).1).2) : r.2.natAbs ≤ 112 := by
  have agrees := ((normalize_row_iff (unit_raw_row_sorted m) r.1 r.2).mp hr).2.2
  rw [agrees]
  exact unit_frame_summed_weight_bound m r.1

#print axioms unit_frame_summed_weight_bound
#print axioms unit_normalized_coefficient_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines
