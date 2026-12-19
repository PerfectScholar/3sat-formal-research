import ResidualJointBoundaryUnateFourPairScan

namespace CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan

open Cslib.Logic.PL

set_option maxHeartbeats 1800000
set_option maxRecDepth 15000

private theorem pair_factor {p q : Packet} {s t u : Row}
    (sizeS : s.card = 2) (sizeT : t.card = 2) (sizeU : u.card = 2)
    (apartT : Disjoint s t) (apartU : Disjoint s u)
    (first : s ∪ t = packetScope p) (second : s ∪ u = packetScope q) :
    HasFactor (sets (normalized (board [p,q]))) := by
  refine ⟨{s},{t,u},?_,?_,?_,?_⟩
  · simpa
  · intro row seen
    rcases (show row = t ∨ row = u from by simpa using seen) with rfl | rfl
    · exact sizeT
    · exact sizeU
  · intro a ha b hb
    have : a = s := by simpa using ha
    subst a
    rcases (show b = t ∨ b = u from by simpa using hb) with rfl | rfl
    · exact apartT
    · exact apartU
  · ext z
    rw [mem_board_scope,mem_product]
    simp only [List.mem_cons,List.not_mem_nil,or_false,Finset.mem_singleton,Finset.mem_insert]
    constructor
    · rintro ⟨x,rfl | rfl,eq⟩
      · exact ⟨s,rfl,t,Or.inl rfl,first.trans eq⟩
      · exact ⟨s,rfl,u,Or.inr rfl,second.trans eq⟩
    · rintro ⟨_,rfl,_,rfl | rfl,eq⟩
      · exact ⟨p,Or.inl rfl,first.symm.trans eq⟩
      · exact ⟨q,Or.inr rfl,second.symm.trans eq⟩

private theorem same_right {s t u : Row} (dt : Disjoint s t) (du : Disjoint s u)
    (eq : s ∪ t = s ∪ u) : t = u := by
  ext v
  constructor
  · intro on
    have here : v ∈ s ∪ u := eq ▸ Finset.mem_union_right s on
    exact (Finset.mem_union.mp here).resolve_left (fun wrong => Finset.disjoint_left.mp dt wrong on)
  · intro on
    have here : v ∈ s ∪ t := eq.symm ▸ Finset.mem_union_right s on
    exact (Finset.mem_union.mp here).resolve_left (fun wrong => Finset.disjoint_left.mp du wrong on)

theorem rectangle_has_pair {ps : Catalog} (count : 2 ≤ ps.length) (unique : (pivots ps).Nodup)
    (rectangle : HasFactor (sets (normalized (board ps)))) :
    ∃ p ∈ ps,∃ q ∈ ps,p.1 ≠ q.1 ∧ HasFactor (sets (normalized (board [p,q]))) := by
  obtain ⟨p,q,tail,rfl⟩ : ∃ p q tail,ps = p :: q :: tail := by
    rcases ps with _ | ⟨p,_ | ⟨q,tail⟩⟩ <;> simp_all
  let ps := p :: q :: tail
  have hp : p ∈ ps := by simp [ps]
  have hq : q ∈ ps := by simp [ps]
  have pq : p.1 ≠ q.1 := by
    intro same
    exact (List.nodup_cons.mp unique).1 (by simp [same])
  obtain ⟨L,R,fact⟩ := rectangle
  have covers (x : Packet) (hx : x ∈ ps) : packetScope x ∈ product L R := by
    rw [← fact.2.2.2]
    exact mem_board_scope.mpr ⟨x,hx,rfl⟩
  obtain ⟨lp,hLp,rp,hRp,ep⟩ := mem_product.mp (covers p hp)
  obtain ⟨lq,hLq,rq,hRq,eq⟩ := mem_product.mp (covers q hq)
  have pSep := fact.2.2.1 lp hLp rp hRp
  by_cases same : rp = rq
  · subst rq
    have qSep := fact.2.2.1 lq hLq rp hRp
    exact ⟨p,hp,q,hq,pq,pair_factor (fact.2.1 rp hRp) (fact.1 lp hLp) (fact.1 lq hLq)
      pSep.symm qSep.symm ((Finset.union_comm ..).trans ep) ((Finset.union_comm ..).trans eq)⟩
  · have cross : lp ∪ rq ∈ sets (normalized (board ps)) := by
      rw [fact.2.2.2]
      exact mem_product.mpr ⟨lp,hLp,rq,hRq,rfl⟩
    obtain ⟨m,hm,em⟩ := mem_board_scope.mp cross
    have mSep := fact.2.2.1 lp hLp rq hRq
    have apart : p.1 ≠ m.1 := by
      intro sameName
      have inject := (List.nodup_map_iff_inj_on (f := Prod.fst) (List.Nodup.of_map Prod.fst unique)).mp unique
      have equal := inject p hp m hm sameName
      have equalUnion : lp ∪ rp = lp ∪ rq := ep.trans ((congrArg packetScope equal).trans em)
      exact same (same_right pSep mSep equalUnion)
    exact ⟨p,hp,m,hm,apart,pair_factor (fact.1 lp hLp) (fact.2.1 rp hRp) (fact.2.1 rq hRq)
      pSep mSep ep em.symm⟩

private theorem coherent_subset {ls ms : Clause Nat} (sub : ls ⊆ ms) (good : coherent ms = true) :
    coherent ls = true := by
  apply List.all_eq_true.mpr
  intro l used
  have no : (l.1,!l.2) ∉ ms := by simpa using (List.all_eq_true.mp good l (sub used))
  have off : (l.1,!l.2) ∉ ls := fun here => no (sub here)
  simpa using off

private theorem pair_ready {p q : Packet} {ps : Catalog} (hp : p ∈ ps) (hq : q ∈ ps)
    (good : coherent (board ps).flatten = true)
    (rectangle : HasFactor (sets (normalized (board [p,q])))) :
    gate (board [p,q]).flatten (normalized (board [p,q])) = true := by
  let f := board [p,q]
  have sub : f.flatten ⊆ (board ps).flatten := by
    intro l hl
    obtain ⟨row,used,seen⟩ := List.mem_flatten.mp hl
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp used
    have listed : x ∈ ps := by
      rcases (show x = p ∨ x = q from by simpa using hx) with rfl | rfl
      · exact hp
      · exact hq
    exact List.mem_flatten.mpr ⟨join x,List.mem_map_of_mem listed,seen⟩
  have live : normalized f ≠ [] := by
    have present : packetScope p ∈ sets (normalized f) := mem_board_scope.mpr ⟨p,by simp,rfl⟩
    intro h
    rw [h] at present
    simp [sets] at present
  obtain ⟨L,R,factorization⟩ := rectangle
  change gate f.flatten (normalized f) = true
  rw [gate,Bool.and_eq_true,Bool.and_eq_true]
  refine ⟨⟨coherent_subset sub good,by simpa using live⟩,List.all_eq_true.mpr ?_⟩
  intro r hr
  have unique := canonical_nodup ((normalized_canonical f).2 r hr) (CNF.nodup_distinctVars f)
  have present : r.toFinset ∈ product L R := by
    rw [← factorization.2.2.2]
    exact mem_sets.mpr ⟨r,hr,rfl⟩
  obtain ⟨s,hs,t,ht,eq⟩ := mem_product.mp present
  apply beq_iff_eq.mpr
  rw [← List.toFinset_card_of_nodup unique,← eq,Finset.card_union_of_disjoint (factorization.2.2.1 s hs t ht),
    factorization.1 s hs,factorization.2.1 t ht]

theorem reduce_detects_rectangle {f : CNF Nat} {ps : Catalog} (sub : ps ⊆ catalog f)
    (unique : (pivots ps).Nodup) (count : 2 ≤ ps.length) (off : Independent ps)
    (ready : gate (board ps).flatten (normalized (board ps)) = true)
    (rectangle : HasFactor (sets (normalized (board ps)))) :
    (reduce f).isSome = true := by
  obtain ⟨p,hp,q,hq,apart,localFactor⟩ := rectangle_has_pair count unique rectangle
  have smaller : [p,q] ⊆ ps := by
    intro x hx
    rcases (show x = p ∨ x = q from by simpa using hx) with rfl | rfl
    · exact hp
    · exact hq
  have free : Independent [p,q] := by
    intro x hx l hl seen
    obtain ⟨t,ht,same⟩ := List.mem_map.mp seen
    exact off x (smaller hx) l hl (same ▸ List.mem_map_of_mem (smaller ht))
  have full : coherent (board ps).flatten = true := by
    rw [gate,Bool.and_eq_true,Bool.and_eq_true] at ready
    exact ready.1.1
  have gatePass := pair_ready hp hq full localFactor
  have localAccept := compile_at_accepts (selectorName f) gatePass localFactor
  apply scan_some.mpr
  refine ⟨p,sub hp,q,sub hq,?_⟩
  rw [tryPair,ite_eq_left (allowed_exact.mpr ⟨apart,free⟩),spliceBoard,
    ite_eq_left (show 2 ≤ [p,q].length from Nat.le_refl 2),Option.isSome_map]
  exact localAccept

private theorem compile_shapes {x : Nat} {f : CNF Nat} (okay : (compileAt x f).isSome = true) :
    gate f.flatten (normalized f) = true ∧ HasFactor (sets (normalized f)) := by
  change (if gate f.flatten (normalized f) then
    (discover (normalized f)).map (emitAt x f.flatten) else none).isSome = true at okay
  split at okay
  · rename_i passes
    rw [Option.isSome_map] at okay
    obtain ⟨p,seen⟩ := Option.isSome_iff_exists.mp okay
    obtain ⟨_,_,spec⟩ := discover_exact (CNF.nodup_distinctVars f) (normalized_canonical f) seen
    exact ⟨passes,_,_,spec⟩
  · contradiction

theorem splice_shapes {f : CNF Nat} {ps : Catalog} (okay : (spliceBoard f ps).isSome = true) :
    2 ≤ ps.length ∧ gate (board ps).flatten (normalized (board ps)) = true ∧
      HasFactor (sets (normalized (board ps))) := by
  unfold spliceBoard at okay
  split at okay
  · rename_i count
    rw [Option.isSome_map] at okay
    exact ⟨count,compile_shapes okay⟩
  · contradiction

def Admissible (f : CNF Nat) (ps : Catalog) : Prop :=
  ps ⊆ catalog f ∧ (pivots ps).Nodup ∧ Independent ps ∧ (spliceBoard f ps).isSome = true

theorem reduce_detects_batch (f : CNF Nat) :
    (reduce f).isSome = true ↔ ∃ ps,Admissible f ps := by
  constructor
  · intro okay
    obtain ⟨g,hit⟩ := Option.isSome_iff_exists.mp okay
    obtain ⟨p,hp,q,hq,apart,off,_,compiled⟩ := reduce_spec hit
    refine ⟨[p,q],?_,by simpa [pivots] using apart,off,Option.isSome_iff_exists.mpr ⟨g,compiled⟩⟩
    intro x used
    rcases (show x = p ∨ x = q from by simpa using used) with rfl | rfl
    · exact hp
    · exact hq
  · rintro ⟨ps,sub,unique,off,okay⟩
    obtain ⟨count,ready,factorization⟩ := splice_shapes okay
    exact reduce_detects_rectangle sub unique count off ready factorization

def preferBatch (f : CNF Nat) : Option (CNF Nat) :=
  (PrivateSplits.reduce f).orElse (fun _ => reduce f)

theorem prefer_sat {f g : CNF Nat} (hit : preferBatch f = some g) : g.Satisfiable ↔ f.Satisfiable := by
  cases h : PrivateSplits.reduce f with
  | none => exact reduce_sat (by simpa [preferBatch,h] using hit)
  | some r => exact PrivateSplits.reduce_sat (h.trans (by simpa [preferBatch,h] using hit))

theorem prefer_width {f g : CNF Nat} (hit : preferBatch f = some g) (width : ∀ r ∈ f,r.length ≤ 3) :
    ∀ r ∈ g,r.length ≤ 3 := by
  cases h : PrivateSplits.reduce f with
  | none => exact reduce_width (by simpa [preferBatch,h] using hit) width
  | some r => exact PrivateSplits.reduce_width (h.trans (by simpa [preferBatch,h] using hit)) width

theorem prefer_progress {f g : CNF Nat} (hit : preferBatch f = some g) :
    g.vars.toFinset.card + 1 ≤ f.vars.toFinset.card := by
  cases h : PrivateSplits.reduce f with
  | none => exact reduce_progress (by simpa [preferBatch,h] using hit)
  | some r => exact PrivateSplits.reduce_progress (h.trans (by simpa [preferBatch,h] using hit))

theorem batch_pass_is_covered {f g : CNF Nat} (done : PrivateSplits.reduce f = some g) :
    (reduce f).isSome = true := by
  let all := isolated (catalog f)
  change all.findSome? (attempt (f,all)) = some g at done
  obtain ⟨_,p,_,_,produced,_⟩ := List.findSome?_eq_some_iff.mp done
  let ps := around all p
  let sub := (around_sublist all p).trans (isolated_sublist (catalog f))
  have unique := ((sub.map Prod.fst).trans (catalog_pivots f)).nodup (CNF.nodup_distinctVars f)
  have off : Independent ps := by
    intro q hq l hl seen
    have found := (around_sublist all p).subset hq
    exact isolated_independent (catalog f) q found l hl (((around_sublist all p).map Prod.fst).subset seen)
  exact (reduce_detects_batch f).mpr ⟨ps,sub.subset,unique,off,Option.isSome_iff_exists.mpr ⟨g,produced⟩⟩

theorem prefer_detects_batch (f : CNF Nat) :
    (preferBatch f).isSome = true ↔ ∃ ps,Admissible f ps := by
  cases h : PrivateSplits.reduce f with
  | none => simpa [preferBatch,h] using reduce_detects_batch f
  | some g =>
    have someBatch := (reduce_detects_batch f).mp (batch_pass_is_covered h)
    simp [preferBatch,h,someBatch]

end CanonicalResidual.WideAuxiliary.JointBoundary.UnateFour.PrivateSplits.PairScan
