import ResidualNAEQuadraticCliqueGaugeComponents

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Articulation

open Iteration (evalInteger)
open ComponentMinimum (Tagged groups piece IsMinimum)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (rep)

set_option maxHeartbeats 3600000

abbrev Blocks := List (List Coupling)
abbrev Route := Nat × (List Nat × List Key)

def offPort (es : List Coupling) (p : Nat) : List Coupling :=
  es.filter (fun r => (r.1.1 != p) && (r.1.2 != p))

def routing (es : List Coupling) (p : Nat) : Route :=
  let outside := offPort es p
  (p,liveNames outside,outside.map Prod.fst)

def zone (q : Route) (v : Nat) : Nat := rep q.2.1 q.2.2 v

def owner (q : Route) (r : Coupling) : Nat := zone q (if r.1.1 == q.1 then r.1.2 else r.1.1)

def tag (q : Route) (xs : List Coupling) : Tagged := xs.map (fun r => (owner q r,r))

def parts (q : Route) (xs : List Coupling) : Blocks :=
  let ts := tag q xs
  (groups ts).map (piece ts)

def sameZone (q : Route) (xs : List Coupling) : Prop := ∀ r ∈ xs,∀ s ∈ xs,owner q r = owner q s

theorem mem_part {q : Route} {xs : List Coupling} {k : Nat} {r : Coupling} :
    r ∈ piece (tag q xs) k ↔ r ∈ xs ∧ owner q r = k := by
  constructor
  · intro used
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp used
    obtain ⟨seen,here⟩ := List.mem_filter.mp ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp seen
    exact ⟨hr,beq_iff_eq.mp here⟩
  · rintro ⟨hr,key⟩
    exact List.mem_map.mpr ⟨(owner q r,r),List.mem_filter.mpr ⟨List.mem_map_of_mem hr,beq_iff_eq.mpr key⟩,rfl⟩

theorem part_sublist (q : Route) (xs : List Coupling) (k : Nat) : (piece (tag q xs) k).Sublist xs := by
  have keep := (List.filter_sublist (l := tag q xs) (p := fun r => r.1 == k)).map Prod.snd
  simpa [piece,tag,List.map_map,Function.comp_def] using keep

theorem parts_sublist {q : Route} {xs b : List Coupling} (found : b ∈ parts q xs) : b.Sublist xs := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp found
  exact part_sublist q xs k

theorem parts_nonempty {q : Route} {xs b : List Coupling} (found : b ∈ parts q xs) : b ≠ [] := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp found
  obtain ⟨r,hr,rfl⟩ : ∃ r ∈ xs,owner q r = k := by
    simpa [groups,tag,List.map_map,Function.comp_def,List.mem_map] using hk
  exact List.ne_nil_of_mem (mem_part.mpr ⟨hr,rfl⟩)

theorem parts_zone {q : Route} {xs b : List Coupling} (found : b ∈ parts q xs) : sameZone q b := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp found
  exact fun r hr s hs => (mem_part.mp hr).2.trans (mem_part.mp hs).2.symm

theorem homogeneous_parts {q : Route} {xs : List Coupling} (nonempty : xs ≠ []) (h : sameZone q xs) :
    parts q xs = [xs] := by
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil xs nonempty
  let k := owner q r
  have group : groups (tag q xs) = [k] := by
    have eq : (tag q xs).map Prod.fst = xs.map (fun _ => k) := by
      rw [tag,List.map_map]
      exact List.map_congr_left (fun s hs => h s hs r hr)
    have only : groups (tag q xs) ⊆ [k] := by
      intro v hv
      have mapped : v ∈ xs.map (fun _ => k) := by simpa only [groups,List.mem_eraseDups,eq] using hv
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp mapped
      exact List.mem_cons_self
    have hit : k ∈ groups (tag q xs) := by
      simpa only [groups,List.mem_eraseDups,eq] using (List.mem_map_of_mem (f := fun _ => k) hr)
    have unique : (groups (tag q xs)).Nodup := List.nodup_eraseDups ..
    exact ((unique.subperm only).perm_of_length_le (List.length_pos_of_mem hit)).eq_singleton
  have block : piece (tag q xs) k = xs := by
    have all : (tag q xs).filter (fun t => t.1 == k) = tag q xs := by
      apply List.filter_eq_self.mpr
      intro t seen
      obtain ⟨s,hs,rfl⟩ := List.mem_map.mp seen
      exact beq_iff_eq.mpr (h s hs r hr)
    rw [piece,all]
    simp [tag,List.map_map,Function.comp_def]
  simp [parts,group,block]

private theorem owner_endpoints {es : List Coupling} {p : Nat} {r : Coupling} (hr : r ∈ es) :
    (r.1.1 ≠ p → zone (routing es p) r.1.1 = owner (routing es p) r) ∧
      (r.1.2 ≠ p → zone (routing es p) r.1.2 = owner (routing es p) r) := by
  have first (apart : r.1.1 ≠ p) : owner (routing es p) r = zone (routing es p) r.1.1 := by
    simp [owner,routing,apart]
  constructor
  · exact fun apart => (first apart).symm
  · intro apart
    by_cases touches : r.1.1 = p
    · simp [owner,routing,touches]
    · rw [first touches]
      have inOutside : r ∈ offPort es p := List.mem_filter.mpr
        ⟨hr,Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr touches,bne_iff_ne.mpr apart⟩⟩
      exact (ComponentMinimum.same_representative inOutside).symm

private theorem split_energy (q : Route) (xs : List Coupling) (a : Nat → Bool) :
    ((groups (tag q xs)).map (fun k => evalInteger (piece (tag q xs) k) a)).sum = evalInteger xs a := by
  let cost (r : Coupling) := intSpin (a r.1.1 == a r.1.2) r.2
  change ((groups (tag q xs)).map (fun k => ((piece (tag q xs) k).map cost).sum)).sum = _
  rw [ComponentMinimum.partition_sum]
  simp [evalInteger,cost,tag,List.map_map,Function.comp_def]

private def orient (p : Nat) (a : Nat → Bool) (v : Nat) : Bool := a v ^^ a p

private theorem orient_port (p : Nat) (a : Nat → Bool) : orient p a p = false := by
  unfold orient
  cases a p <;> rfl

private theorem orient_energy (p : Nat) (a : Nat → Bool) (xs : List Coupling) :
    evalInteger xs (orient p a) = evalInteger xs a := by
  unfold evalInteger
  congr 1
  apply List.map_congr_left
  intro r _
  have preserves (x y b : Bool) : ((x ^^ b) == (y ^^ b)) = (x == y) := by
    cases x <;> cases y <;> cases b <;> rfl
  dsimp [orient]
  rw [preserves]

theorem split_minima {es xs : List Coupling} {p : Nat} {cost : Nat → Int} (inside : xs ⊆ es)
    (each : ∀ k ∈ groups (tag (routing es p) xs), IsMinimum (piece (tag (routing es p) xs) k) (cost k)) :
    IsMinimum xs (((groups (tag (routing es p) xs)).map cost).sum) := by
  classical
  let q := routing es p
  let tags := tag q xs
  let ks := groups tags
  let model (k : Nat) := if seen : k ∈ ks then (each k seen).1.choose else fun _ => false
  let joined (v : Nat) := if v = p then false else orient p (model (zone q v)) v
  have cooked (k : Nat) (hk : k ∈ ks) : evalInteger (piece tags k) (orient p (model k)) = cost k := by
    rw [orient_energy]
    simpa only [model,dite_eq_left hk] using (each k hk).1.choose_spec
  have costEq (k : Nat) (hk : k ∈ ks) : evalInteger (piece tags k) joined = cost k := by
    rw [← cooked k hk]
    unfold evalInteger
    congr 1
    apply List.map_congr_left
    intro r hr
    obtain ⟨src,ownerKey⟩ := mem_part.mp hr
    have ends := owner_endpoints (inside src) (p := p)
    have agrees (x : Nat) (h : x ≠ p → zone q x = owner q r) : joined x = orient p (model k) x := by
      by_cases same : x = p
      · subst x
        simp [joined,orient_port]
      · simp [joined,same,h same,ownerKey]
    rw [agrees _ ends.1,agrees _ ends.2]
  refine ⟨⟨joined,?_⟩,fun a => ?_⟩
  · rw [← split_energy q xs joined]
    congr 1
    exact List.map_congr_left costEq
  · rw [← split_energy q xs a]
    exact List.sum_le_sum (fun k hk => (each k hk).2 a)

#print axioms split_minima

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.Recover.Articulation
