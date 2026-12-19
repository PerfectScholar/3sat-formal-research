import ResidualNAEQuadraticCliquePairSummary

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PortPartition

open Iteration (evalInteger)
open ComponentMinimum (Tagged groups piece)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep)

set_option maxHeartbeats 3100000

def outside (ports : List Nat) (xs : List Coupling) : List Coupling :=
  xs.filter (fun r => !(ports.contains r.1.1) && !(ports.contains r.1.2))

abbrev Route := List Nat × (List Nat × List Key)

def routing (ports : List Nat) (xs : List Coupling) : Route :=
  let ys := outside ports xs
  (ports,liveNames ys,ys.map Prod.fst)

def zone (q : Route) (v : Nat) : Nat := rep q.2.1 q.2.2 v

def owner (q : Route) (r : Coupling) : Nat := zone q (if q.1.contains r.1.1 then r.1.2 else r.1.1)

def tag (q : Route) (xs : List Coupling) : Tagged := xs.map (fun r => (owner q r,r))

def pieces (ports : List Nat) (xs : List Coupling) : Articulation.Blocks :=
  let ts := tag (routing ports xs) xs
  (groups ts).map (piece ts)

private theorem owner_endpoints {ports : List Nat} {xs : List Coupling} {r : Coupling} (hr : r ∈ xs) :
    (ports.contains r.1.1 = false → zone (routing ports xs) r.1.1 = owner (routing ports xs) r) ∧
      (ports.contains r.1.2 = false → zone (routing ports xs) r.1.2 = owner (routing ports xs) r) := by
  let q := routing ports xs
  constructor
  · intro h
    change zone q r.1.1 = zone q (if ports.contains r.1.1 then r.1.2 else r.1.1)
    simp only [h,Bool.false_eq_true,ite_false]
  · intro h
    change zone q r.1.2 = zone q (if ports.contains r.1.1 then r.1.2 else r.1.1)
    cases first : ports.contains r.1.1
    · have seen : r ∈ outside ports xs := List.mem_filter.mpr ⟨hr,by simp only [first,h,Bool.not_false,Bool.and_true]⟩
      rw [ite_eq_right (by decide : ¬ false = true)]
      exact (ComponentMinimum.same_representative seen).symm
    · rfl

private theorem part_source {q : Route} {xs : List Coupling} {k : Nat} {r : Coupling}
    (h : r ∈ piece (tag q xs) k) : r ∈ xs ∧ owner q r = k := by
  obtain ⟨entry,hit,rfl⟩ := List.mem_map.mp h
  obtain ⟨tagged,key⟩ := List.mem_filter.mp hit
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp tagged
  exact ⟨hr,beq_iff_eq.mp key⟩

theorem pieces_nodup (ports : List Nat) (xs : List Coupling) : (pieces ports xs).Nodup := by
  let q := routing ports xs
  let ts := tag q xs
  have inject {k l : Nat} (hk : k ∈ groups ts) (eq : piece ts k = piece ts l) : k = l := by
    change k ∈ (ts.map Prod.fst).eraseDups at hk
    obtain ⟨row,used,name⟩ := List.mem_map.mp (List.mem_eraseDups.mp hk)
    have r : row.2 ∈ piece ts k :=
      List.mem_map.mpr ⟨row,List.mem_filter.mpr ⟨used,beq_iff_eq.mpr name⟩,rfl⟩
    have a := (part_source (q := q) (xs := xs) r).2
    have b := (part_source (q := q) (xs := xs) (show row.2 ∈ piece ts l from eq ▸ r)).2
    exact a.symm.trans b
  exact (List.nodup_eraseDups ..).map_on (fun _ hk _ _ eq => inject hk eq)

theorem row_source {ports : List Nat} {xs ys : List Coupling} {r : Coupling}
    (block : ys ∈ pieces ports xs) (row : r ∈ ys) : r ∈ xs := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp block
  exact (part_source row).1

theorem sum_pieces {A : Type} [AddCommMonoid A] (ports : List Nat) (xs : List Coupling) (f : Coupling → A) :
    ((pieces ports xs).map (fun ys => (ys.map f).sum)).sum = (xs.map f).sum := by
  simpa only [pieces,tag,List.map_map,Function.comp_def] using
    ComponentMinimum.partition_sum (tag (routing ports xs) xs) f

theorem eval_pieces (ports : List Nat) (xs : List Coupling) (a : Nat → Bool) :
    ((pieces ports xs).map (fun ys => evalInteger ys a)).sum = evalInteger xs a :=
  sum_pieces ports xs (fun r => intSpin (a r.1.1 == a r.1.2) r.2)

def orient (root : Nat) (a : Nat → Bool) (v : Nat) : Bool := a v ^^ a root

theorem orient_value (root : Nat) (a : Nat → Bool) (xs : List Coupling) :
    evalInteger xs (orient root a) = evalInteger xs a := by
  unfold evalInteger
  congr 1
  apply List.map_congr_left
  intro r _
  have next (x y t : Bool) : ((x ^^ t) == (y ^^ t)) = (x == y) := by cases x <;> cases y <;> cases t <;> rfl
  simp only [orient,next]

theorem realize_each {ports : List Nat} {xs : List Coupling} {pins : Nat → Bool} {cost : List Coupling → Int}
    (h : ∀ ys ∈ pieces ports xs, ∃ a, (∀ v ∈ ports,a v = pins v) ∧ evalInteger ys a = cost ys) :
    ∃ a, (∀ v ∈ ports,a v = pins v) ∧ ∀ ys ∈ pieces ports xs, evalInteger ys a = cost ys := by
  classical
  let q := routing ports xs
  let ts := tag q xs
  let ks := groups ts
  have each (k : Nat) (hk : k ∈ ks) : ∃ a, (∀ v ∈ ports,a v = pins v) ∧ evalInteger (piece ts k) a = cost (piece ts k) :=
    h _ (List.mem_map_of_mem hk)
  let model (k : Nat) := if hk : k ∈ ks then (each k hk).choose else fun _ => false
  have data (k : Nat) (hk : k ∈ ks) : (∀ v ∈ ports,model k v = pins v) ∧
      evalInteger (piece ts k) (model k) = cost (piece ts k) := by
    simpa only [model,dite_eq_left hk] using (each k hk).choose_spec
  let joined (v : Nat) := if ports.contains v then pins v else model (zone q v) v
  refine ⟨joined,?_,?_⟩
  · intro v hv
    simp only [joined,List.contains_iff_mem.mpr hv,ite_true]
  · intro ys seen
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp seen
    rw [← (data k hk).2]
    unfold evalInteger
    congr 1
    apply List.map_congr_left
    intro r hr
    obtain ⟨source,known⟩ := part_source hr
    have ends := owner_endpoints (ports := ports) source
    have agree (v : Nat) (locate : ports.contains v = false → zone q v = owner q r) :
        joined v = model k v := by
      cases boundary : ports.contains v
      · simp only [joined,boundary,Bool.false_eq_true,ite_false,(locate boundary).trans known]
      · simpa only [joined,boundary,ite_true] using ((data k hk).1 v (List.contains_iff_mem.mp boundary)).symm
    rw [agree _ ends.1,agree _ ends.2]

theorem realize {ports : List Nat} {xs : List Coupling} {pins : Nat → Bool} {cost : List Coupling → Int}
    (h : ∀ ys ∈ pieces ports xs, ∃ a, (∀ v ∈ ports,a v = pins v) ∧ evalInteger ys a = cost ys) :
    ∃ a, (∀ v ∈ ports,a v = pins v) ∧ evalInteger xs a = ((pieces ports xs).map cost).sum := by
  obtain ⟨a,pinned,costed⟩ := realize_each h
  refine ⟨a,pinned,?_⟩
  rw [← eval_pieces ports xs a]
  exact congrArg List.sum (List.map_congr_left costed)

#print axioms eval_pieces
#print axioms realize
#print axioms pieces_nodup
#print axioms realize_each

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.PortPartition
