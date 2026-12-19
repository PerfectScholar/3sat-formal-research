import ResidualNAEQuadraticCliqueSymmetricPairExceptionBudget
import ResidualNAEQuadraticCliqueDensePairsKeys

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint

open DensePairs.SoftLock.PairBand (endpoints)

set_option maxHeartbeats 1150000

abbrev Loads := List (Key × Int)

def taps (ls : Loads) : List (Nat × Int) :=
  ls.flatMap fun l => [(l.1.1,l.2),(l.1.2,0)]

def install (es : List Coupling) (u : Nat) (ts : List (Nat × Int)) : List Coupling :=
  (ts.map fun t => uniformRow t.2 (u,t.1)) ++ es

private theorem anchored_injective (u : Nat) : Function.Injective (edge u) := by
  intro v w eq
  rcases (DensePairs.edge_matches u v u w).mp eq with direct | swapped
  · exact direct.2
  · exact swapped.2.trans swapped.1

theorem installed_away (es : List Coupling) (u : Nat) (ts : List (Nat × Int)) (x y : Nat)
    (hx : x ≠ u) (hy : y ≠ u) :
    TwoClasses.lookupWeight (install es u ts) x y = TwoClasses.lookupWeight es x y := by
  have no : (ts.map fun t => uniformRow t.2 (u,t.1)).find? (fun r => r.1 == edge x y) = none := by
    apply List.find?_eq_none.mpr
    intro r hr
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
    intro eq
    have same : edge u t.1 = edge x y := beq_iff_eq.mp eq
    rcases (DensePairs.edge_matches u t.1 x y).mp same with a | b
    · exact hx a.1.symm
    · exact hy b.1.symm
  simp only [TwoClasses.lookupWeight,install,List.find?_append,no]
  rfl

theorem installed_hit {es : List Coupling} {u : Nat} {ts : List (Nat × Int)} {v : Nat} {w : Int}
    (nd : (ts.map Prod.fst).Nodup) (h : (v,w) ∈ ts) :
    TwoClasses.lookupWeight (install es u ts) u v = w := by
  let rows := ts.map fun t => uniformRow t.2 (u,t.1)
  have clean : (rows.map Prod.fst).Nodup := by
    simpa only [rows,uniformRow,List.map_map,Function.comp_def] using
      nd.map (anchored_injective u)
  have seen : uniformRow w (u,v) ∈ rows := List.mem_map_of_mem h
  have hit := Recover.find_key (key := Prod.fst) clean seen
  change rows.find? (fun r => r.1 == edge u v) = some (uniformRow w (u,v)) at hit
  simp only [TwoClasses.lookupWeight,install,List.find?_append]
  change (((rows.find? (fun r => r.1 == edge u v)).or _).map Prod.snd).getD 0 = w
  rw [hit]
  rfl

theorem taps_keys (ls : Loads) : (taps ls).map Prod.fst = endpoints (ls.map Prod.fst) := by
  simp only [taps,endpoints,List.map_flatMap,List.map_cons,List.map_nil,List.flatMap_map]

private theorem tap_seen {ls : Loads} {p : Key} {w : Int} (h : (p,w) ∈ ls) :
    (p.1,w) ∈ taps ls ∧ (p.2,0) ∈ taps ls := by
  exact ⟨List.mem_flatMap.mpr ⟨_,h,by simp⟩,List.mem_flatMap.mpr ⟨_,h,by simp⟩⟩

def setFields (es : List Coupling) (root : Key) (ls : Loads) : List Coupling :=
  install es root.1 (taps ls)

theorem fields_read {es : List Coupling} {root : Key} {ls : Loads}
    (nd : (endpoints (ls.map Prod.fst)).Nodup) {p : Key} {w : Int} (found : (p,w) ∈ ls) :
    bias (setFields es root ls) root p = w := by
  have ⟨h,q⟩ := tap_seen found
  have clean : ((taps ls).map Prod.fst).Nodup := by rwa [taps_keys]
  rw [bias,parallel,crossed,setFields,installed_hit clean h,installed_hit clean q,sub_zero]

private theorem away_of_mem {ps : List Key} {u : Nat} {p : Key}
    (off : u ∉ endpoints ps) (hp : p ∈ ps) : p.1 ≠ u ∧ p.2 ≠ u := by
  obtain ⟨l,r⟩ := endpoint_used hp
  exact ⟨fun h => off (h ▸ l),fun h => off (h ▸ r)⟩

theorem penalty_unchanged {es : List Coupling} {root : Key} {ls : Loads} {ps : List Key}
    (off : root.1 ∉ endpoints ps) {p : Key} (hp : p ∈ ps) :
    penalty (setFields es root ls) p = penalty es p := by
  have ⟨a,b⟩ := away_of_mem off hp
  simp only [penalty,lock,setFields,installed_away es root.1 (taps ls) p.1 p.2 a b]

theorem bias_unchanged {es : List Coupling} {root : Key} {ls : Loads} {ps : List Key}
    (off : root.1 ∉ endpoints ps) {p q : Key} (hp : p ∈ ps) (hq : q ∈ ps) :
    bias (setFields es root ls) p q = bias es p q := by
  have a := (away_of_mem off hp).1
  have ⟨b,c⟩ := away_of_mem off hq
  simp only [bias,parallel,crossed,setFields,installed_away es root.1 (taps ls) p.1 q.1 a b,
    installed_away es root.1 (taps ls) p.1 q.2 a c]

theorem wired_fits {es : List Coupling} {root : Key} {ls : Loads} {ps : List Key} {m : Model}
    (off : root.1 ∉ endpoints ps) (h : fits es ps m = true) :
    fits (setFields es root ls) ps m = true := by
  obtain ⟨diag,other⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr ?_⟩
  · intro p hp
    rw [penalty_unchanged off hp]
    exact List.all_eq_true.mp diag p hp
  · intro pq hp
    rw [bias_unchanged off (pair_members hp).1 (pair_members hp).2]
    exact List.all_eq_true.mp other pq hp

theorem wired_tail_defect {es : List Coupling} {root : Key} {ls : Loads} {ps : List Key}
    (off : root.1 ∉ endpoints ps) (a : Nat → Bool) :
    defectEnergy (setFields es root ls) ps a = defectEnergy es ps a := by
  have left : (ps.map fun p => penalty (setFields es root ls) p*(difference a p)^2) =
      ps.map (fun p => penalty es p*(difference a p)^2) :=
    List.map_congr_left (fun _ hp => by rw [penalty_unchanged off hp])
  have right : ((pairs ps).map fun pq => 2*bias (setFields es root ls) pq.1 pq.2*
      difference a pq.1*difference a pq.2) =
      (pairs ps).map (fun pq => 2*bias es pq.1 pq.2*difference a pq.1*difference a pq.2) :=
    List.map_congr_left (fun _ hp => by rw [bias_unchanged off (pair_members hp).1 (pair_members hp).2])
  simpa only [defectEnergy,penalty] using congrArg₂ (· + ·) (congrArg List.sum left) (congrArg List.sum right)

#print axioms installed_away
#print axioms installed_hit
#print axioms fields_read
#print axioms wired_fits
#print axioms wired_tail_defect

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint
