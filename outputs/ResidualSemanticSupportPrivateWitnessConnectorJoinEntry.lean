import ResidualSemanticSupportPrivateWitnessConnectorJoinNative

namespace CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open PairProjectionSupport (masks masks_poly masks_capture)
open BinaryBankHull.UnitAnchor.Adaptive.ScopeProjection (width_iff width_poly)

set_option maxHeartbeats 1900000
set_option maxRecDepth 18500
attribute [local irreducible] ComputableInPolyTime

def Interval (s : Names) : Prop := ∃ lo hi : Nat, ∀ v, v ∈ s ↔ lo ≤ v ∧ v < hi

private theorem finite_min {α : Type} (key : α → Nat) {xs : List α} (live : xs ≠ []) :
    ∃ x ∈ xs, ∀ y ∈ xs,key x ≤ key y := by
  classical
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil xs live
  have available : ∃ n, ∃ t ∈ xs,key t = n := ⟨key x,x,hx,rfl⟩
  obtain ⟨t,seen,value⟩ := Nat.find_spec available
  refine ⟨t,seen,fun y hy => ?_⟩
  rw [value]
  exact Nat.find_min' available ⟨y,hy,rfl⟩

private theorem interval_pair {ts : Board} (shape : ∀ t ∈ ts,Interval t.1)
    (many : 1 < ts.dedup.length) :
    ∃ leaf ∈ ts, ∃ parent ∈ ts, leaf ≠ parent ∧
      ∀ v ∈ common leaf.1 (remainder ts leaf),v ∈ parent.1 := by
  classical
  have live : ts ≠ [] := by
    rintro rfl
    simp at many
  have bounded (t : Factor) (ht : t ∈ ts) :
      ∃ z : Nat × Nat,∀ v, v ∈ t.1 ↔ z.1 ≤ v ∧ v < z.2 := by
    obtain ⟨l,h,all⟩ := shape t ht
    exact ⟨(l,h),all⟩
  let bounds (t : Factor) : Nat × Nat :=
    if ht : t ∈ ts then (bounded t ht).choose else (0,0)
  have inside (t : Factor) (ht : t ∈ ts) (v : Nat) :
      v ∈ t.1 ↔ (bounds t).1 ≤ v ∧ v < (bounds t).2 := by
    simpa only [bounds,dite_eq_left ht] using (bounded t ht).choose_spec v
  obtain ⟨leaf,hl,first⟩ := finite_min (fun t => (bounds t).2) live
  have restLive : remainder ts leaf ≠ [] := by
    intro bad
    have small : ts.dedup ⊆ [leaf] := by
      intro t ht
      by_cases same : t = leaf
      · simp [same]
      · have remains : t ∈ remainder ts leaf := mem_remainder.mpr ⟨List.mem_dedup.mp ht,same⟩
        rw [bad] at remains
        exact (List.not_mem_nil remains).elim
    have size := (List.nodup_dedup _).length_le_of_subset small
    simp at size
    omega
  obtain ⟨parent,hp,firstStart⟩ := finite_min (fun t => (bounds t).1) restLive
  have parentLive := (mem_remainder.mp hp).1
  refine ⟨leaf,hl,parent,parentLive,Ne.symm (mem_remainder.mp hp).2,?_⟩
  intro v hv
  obtain ⟨inLeaf,other,seen,inOther⟩ := mem_common.mp hv
  have otherLive := (mem_remainder.mp seen).1
  have lo := (firstStart other seen).trans ((inside other otherLive v).mp inOther).1
  have hi := (((inside leaf hl v).mp inLeaf).2).trans_le (first parent parentLive)
  exact (inside parent parentLive v).mpr ⟨lo,hi⟩

theorem step_scopes {ts us : Board} (hit : step ts = some us) {t : Factor} (live : t ∈ us) :
    ∃ old ∈ ts,t.1 = old.1 := by
  obtain ⟨l,_,p,_,found⟩ := step_found hit
  unfold trial at found
  dsimp only at found
  split at found
  · contradiction
  · split at found
    · cases Option.some.inj found
      obtain ⟨old,seen,rfl⟩ := List.mem_map.mp live
      refine ⟨old,(mem_remainder.mp seen).1,?_⟩
      cases h : old == p
      · simp
      · have same := beq_iff_eq.mp h
        simp [semijoin,same]
    · contradiction

theorem run_preserves_interval (ts : Board) (shape : ∀ t ∈ ts,Interval t.1) :
    ∀ t ∈ run ts,Interval t.1 := by
  have persists (n : Nat) : ∀ t ∈ (advance^[n]) ts,Interval t.1 := by
    induction n with
    | zero => exact shape
    | succ n ih =>
      intro t ht
      rw [Function.iterate_succ_apply'] at ht
      cases h : step ((advance^[n]) ts) with
      | none => exact ih _ (by simpa [advance,h] using ht)
      | some rest =>
        have live : t ∈ rest := by simpa [advance,h] using ht
        obtain ⟨old,seen,same⟩ := step_scopes h live
        rw [same]
        exact ih old seen
  exact persists ts.length

theorem solve_total_on_intervals {ts : Board} (shape : ∀ t ∈ ts,Interval t.1) :
    (solve ts).isSome = true := by
  let endBoard := run ts
  have fixed := run_fixed ts
  have atMost : endBoard.dedup.length ≤ 1 := by
    by_contra over
    obtain ⟨leaf,hl,parent,hp,diff,cover⟩ :=
      interval_pair (run_preserves_interval ts shape) (Nat.lt_of_not_ge over)
    have missed := List.findSome?_eq_none_iff.mp fixed (leaf,parent) (mem_pairs.mpr ⟨hl,hp⟩)
    have gate : (common leaf.1 (remainder endBoard leaf)).all parent.1.contains = true :=
      List.all_eq_true.mpr fun v hv => List.contains_iff_mem.mpr (cover v hv)
    change trial endBoard (leaf,parent) = none at missed
    have hit : trial endBoard (leaf,parent) = some (relocate endBoard leaf parent
        (semijoin (common leaf.1 (remainder endBoard leaf)) leaf parent)) := by
      simp only [trial,beq_iff_eq,diff,ite_false,gate,ite_true]
    rw [hit] at missed
    contradiction
  change (finish endBoard).isSome = true
  cases empty : endBoard.any (fun t => t.2.isEmpty) <;> simp [finish,atMost,empty]

def rowScope (r : Clause Nat) : Names := (r.map Prod.fst).dedup

def rowFactor (r : Clause Nat) : Factor :=
  let scope := rowScope r
  (scope,(masks 3 scope).filter (fun w => r.eval w.contains))

def fromCNF (f : CNF Nat) : Board := f.map rowFactor

theorem row_factor_exact {r : Clause Nat} (narrow : r.length ≤ 3) (a : Nat → Bool) :
    Holds a (rowFactor r) ↔ r.eval a = true := by
  have size : (rowScope r).length ≤ 3 := ((List.dedup_sublist _).length_le.trans_eq (List.length_map _)).trans narrow
  have contained (l : Literal Nat) (hl : l ∈ r) : l.1 ∈ rowScope r :=
    List.mem_dedup.mpr (List.mem_map_of_mem hl)
  constructor
  · rintro ⟨w,available,agrees⟩
    obtain ⟨l,hl,p⟩ := (Clause.eval_eq_true_iff ..).mp (List.mem_filter.mp available).2
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(agrees l.1 (contained l hl)).trans p⟩
  · intro yes
    let w := (rowScope r).filter a
    have capture (v : Nat) (hv : v ∈ rowScope r) : a v = w.contains v := by
      apply Bool.eq_iff_iff.mpr
      simp [w,hv]
    obtain ⟨l,hl,p⟩ := (Clause.eval_eq_true_iff ..).mp yes
    have model : r.eval w.contains = true :=
      (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(capture l.1 (contained l hl)).symm.trans p⟩
    exact ⟨w,List.mem_filter.mpr ⟨masks_capture 3 _ _ size,model⟩,capture⟩

theorem from_cnf_exact {f : CNF Nat} (narrow : ∀ r ∈ f,r.length ≤ 3) (a : Nat → Bool) :
    Models (fromCNF f) a ↔ f.eval a = true := by
  unfold Models fromCNF
  rw [List.forall_mem_map,CNF.eval_eq_true_iff]
  exact forall₂_congr (fun r hr => row_factor_exact (narrow r hr) a)

def raw (f : CNF Nat) : Option Bool :=
  if NAE.SharedSelectors.widthCheck f then solve (fromCNF f) else some false

theorem raw_exact {f : CNF Nat} {b : Bool} (hit : raw f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  by_cases narrow : NAE.SharedSelectors.widthCheck f = true
  · have width := (width_iff _).mp narrow
    have good := solve_exact (show solve (fromCNF f) = some b from by simpa [raw,narrow] using hit)
    exact good.trans ((exists_congr (from_cnf_exact width)).trans (and_iff_right width).symm)
  · rw [raw,ite_eq_right narrow] at hit
    cases Option.some.inj hit
    exact ⟨fun h => Bool.noConfusion h,fun h => (narrow ((width_iff _).mpr h.1)).elim⟩

theorem raw_total_on_intervals (f : CNF Nat) (shape : ∀ r ∈ f,Interval (rowScope r)) :
    (raw f).isSome = true := by
  by_cases wide : NAE.SharedSelectors.widthCheck f = true
  · rw [raw,ite_eq_left wide]
    apply solve_total_on_intervals
    intro t used
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
    exact shape r hr
  · simp [raw,wide]

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev B := encBoard
private abbrev Q := encNames
private abbrev N := encNat

theorem row_scope_poly : ComputableInPolyTime rowScope R Q := by
  unfold rowScope
  exact (AutarkyProfile.dedup_poly N).comp (map (fst N encBool))

attribute [local irreducible] rowScope in
theorem row_factor_poly : ComputableInPolyTime rowFactor R encFactor := by
  let env := encPair R Q
  let input := fst env Q
  let word := snd env Q
  let single := cons' (fst R Q) (const ([] : CNF Nat))
  have checker := CNF.computableInPolyTime_eval (σ := fun (p : Clause Nat × Names) => p.2.contains)
    single (contains (fst env N).snd' (snd env N))
  have test : ComputableInPolyTime (fun p : Clause Nat × Names => p.1.eval p.2.contains) env encBool :=
    checker.of_enc_eq (fun p => by simp [CNF.eval_cons,CNF.eval_nil])
  let scope := snd R Q
  have phases := (masks_poly 3).comp scope
  have keep := filterWithInput (test := fun (p : Clause Nat × Names) (w : Names) => p.1.eval w.contains)
    phases (test.comp (input.fst'.prod word))
  unfold rowFactor
  exact (scope.prod keep).comp ((id' (encIn := R)).prod row_scope_poly)

theorem from_cnf_poly : ComputableInPolyTime fromCNF C B := map row_factor_poly

attribute [local irreducible] solve fromCNF in
theorem raw_poly : ComputableInPolyTime raw C (encOption encBool) := by
  unfold raw
  exact width_poly.ite (solve_poly.comp from_cnf_poly) (const (some false))

def attempt (s k : Nat) (f : CNF Nat) : Option Bool :=
  (raw f).orElse (fun _ => Connector.attempt s k f)

theorem attempt_exact {s k : Nat} {f : CNF Nat} {b : Bool} (known : attempt s k f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases new : raw f with
  | none => exact Connector.attempt_exact (by simpa [attempt,new] using known)
  | some r => exact raw_exact (new.trans (by simpa [attempt,new] using known))

theorem attempt_preserves {s k : Nat} {f : CNF Nat} {b : Bool}
    (known : Connector.attempt s k f = some b) : attempt s k f = some b := by
  cases fresh : raw f with
  | none => simp [attempt,fresh,known]
  | some r =>
    have same : r = b := Bool.eq_iff_iff.mpr ((raw_exact fresh).trans (Connector.attempt_exact known).symm)
    simp [attempt,fresh,same]

attribute [local irreducible] Connector.attempt raw in
theorem attempt_poly (s k : Nat) : ComputableInPolyTime (attempt s k) C (encOption encBool) := by
  let sure := (optionSome encBool).comp (snd C encBool)
  let flow := optionElimWithInput (body := fun (_ : CNF Nat) v => some v)
    raw_poly (Connector.attempt_poly s k) sure
  apply flow.of_enc_eq
  intro f
  cases h : raw f <;> simp [attempt,h]

end CanonicalResidual.SemanticSupport.PrivateWitness.Phases.Connector.Join
