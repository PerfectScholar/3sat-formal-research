import ResidualProbeSharedSeedPairCoverEliminateOrder
import ResidualProbeSharedSeedPairCoverEliminateScopeNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime Function
open CoverEliminate.Scope (Scopes)

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev S := encList Ns
private abbrev Trace := encPair S Ns
private abbrev TraceIn := encPair N S
private abbrev T := encPair Ns (encList (encPair Ns N))
private abbrev F := encList T
private abbrev Maybe := encOption F
private abbrev K := encPair N F
private abbrev Request := encPair K Ns

set_option maxHeartbeats 1450000

private theorem record_poly :
    ComputableInPolyTime (fun p : Nat × (Scopes × List Nat) => record p.1 p.2) (encPair N Trace) Trace := by
  let job := encPair N Trace
  let ctx := fst job N
  let v := snd job N
  let ss := (snd N Trace).fst'
  have chosen := Scope.select_poly.comp ((fst N Trace).prod ss)
  have args := ctx.snd'.fst'.prod v
  have updated := cons' (Scope.boundary_poly.comp args) (Scope.outsideTime.comp args)
  have saved := cons' v ctx.snd'.snd'
  have built := optionElimWithInput (body := fun (p : Nat × (Scopes × List Nat)) v =>
    (Scope.boundary p.2.1 v :: Scope.outside p.2.1 v,v :: p.2.2)) chosen (snd N Trace) (updated.prod saved)
  exact built.of_enc_eq (fun p => by cases pick : Scope.select p.1 p.2.1 <;> simp [record,pick])

private theorem trace_poly : ComputableInPolyTime
    (fun p : Nat × Scopes => trace p.1 (Scope.names p.2).length p.2) TraceIn Trace := by
  let source := snd N S
  let declared := Scope.names_poly.comp source
  let count := (length_list N).comp declared
  let labelBits (p : Nat × Scopes) := (Ns (Scope.names p.2)).length
  let row (p : Nat × Scopes) := 2*labelBits p+1
  let growth (p : Nat × Scopes) := 2*((Scope.names p.2).length*row p)+1
  let invariant (p : Nat × Scopes) (used : List Nat) (s : Scopes × List Nat) :=
    Scope.names s.1 ⊆ Scope.names p.2 ∧
      (S s.1).length ≤ (S p.2).length + used.length*growth p ∧
      (Ns s.2).length ≤ used.length*row p
  have rowSize : PolyBounded (fun p => (TraceIn p).length) row :=
    ((PolyBounded.const 2).mul declared.polyBounded_length).add (.const 1)
  have each : PolyBounded (fun p => (TraceIn p).length) growth :=
    ((PolyBounded.const 2).mul (count.polyBounded.mul rowSize)).add (.const 1)
  have shape := source.polyBounded_length.add (count.polyBounded.mul each)
  have traceBits := (((PolyBounded.const 2).mul shape).add (.const 1)).add (count.polyBounded.mul rowSize)
  let state := encPair N Trace
  have tick := record_poly.comp (fst state N)
  have step := (foldlWith_spec (step := fun width s (_ : Nat) => record width s)
    (fst N S) declared (source.prod (const (encOut := Ns) [])) tick invariant ?_ ?_ traceBits ?_).1
  · exact step.of_enc_eq (fun _ => by rw [List.foldl_const]; rfl)
  · intro p
    exact ⟨fun _ h => h,by simp,by simp⟩
  · intro p used s v _ ih
    obtain ⟨sub,old,order⟩ := ih
    have labels (x : Nat) (hx : x ∈ Scope.names s.1) : (N x).length ≤ labelBits p :=
      length_le_encList_of_mem N (sub hx)
    have width := (List.nodup_dedup _).length_le_of_subset sub
    have grows := Scope.advance_storage p.1 s.1 _ _ width labels
    rw [← record_scope p.1 s] at grows
    change _ ≤ (S s.1).length+growth p at grows
    have keeps : Scope.names (record p.1 s).1 ⊆ Scope.names p.2 := by
      rw [record_scope]
      exact fun _ h => sub (Scope.advance_inside _ _ h)
    have saved : (Ns (record p.1 s).2).length ≤ (Ns s.2).length+row p := by
      cases hit : Scope.select p.1 s.1 with
      | none => simp [record,hit]
      | some x =>
        have bits := labels x (List.mem_of_find?_eq_some hit)
        simp only [record,hit,length_encList,List.map_cons,List.sum_cons] at ⊢
        simp only [length_encList] at order
        unfold row
        omega
    exact ⟨keeps,by
      rw [List.length_append,List.length_singleton,Nat.succ_mul]
      exact (grows.trans (Nat.add_le_add_right old _)).trans_eq (Nat.add_assoc ..),by
      rw [List.length_append,List.length_singleton,Nat.succ_mul]
      exact saved.trans (Nat.add_le_add_right order _)⟩
  · intro p used s h inv
    have bound := h.length_le
    rw [length_encPair]
    exact Nat.add_le_add
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (inv.2.1.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _))) _)
      (inv.2.2.trans (Nat.mul_le_mul_right _ bound))

attribute [local irreducible] trace

theorem schedule_poly : ComputableInPolyTime (fun p : Nat × Scopes => schedule p.1 p.2) TraceIn (encOption Ns) := by
  have names := Scope.names_poly.comp (fst S Ns)
  have empty := (listIsEmpty' N).comp names
  have order := (listReverse N).comp (snd S Ns)
  exact ((empty.ite ((optionSome Ns).comp order) (const none)).comp trace_poly).of_enc_eq (fun _ => rfl)

theorem takePivot_poly (width : Nat) : ComputableInPolyTime
    (fun p : (Nat × Network) × Nat => takePivot p.1.1 width p.1.2 p.2) (encPair K N) Maybe := by
  let cap := fst K N
  let v := snd K N
  let ctx := cap.snd'.prod v
  have emitTail := cons' (emit_poly width) (CoverEliminate.outsideTime.comp ctx)
  have room := unary_le' ((length_list N).comp (CoverEliminate.boundary_poly.comp ctx)) (const width)
  exact (room.ite ((optionSome F).comp emitTail) (const none)).of_enc_eq (fun _ => by
    simp [takePivot,Function.comp_def])

private theorem replay_step_poly (width : Nat) :
    ComputableInPolyTime (fun p : (Nat × Option Network) × Nat =>
      p.1.2.bind (fun ts => takePivot p.1.1 width ts p.2)) (encPair (encPair N Maybe) N) Maybe := by
  let task := encPair (encPair N Maybe) N
  let state := fst (encPair N Maybe) N
  let ctx := fst task F
  let target := ((ctx.fst'.fst'.prod (snd task F)).prod ctx.snd')
  have branch := (takePivot_poly width).comp target
  exact (optionElimWithInput (body := fun (p : (Nat × Option Network) × Nat) ts =>
    takePivot p.1.1 width ts p.2) state.snd' (const none) branch).of_enc_eq (fun p => by cases p.1.2 <;> rfl)

attribute [local irreducible] takePivot

theorem replay_poly (width : Nat) : ComputableInPolyTime
    (fun p : (Nat × Network) × List Nat => replay p.1.1 width p.2 p.1.2) Request Maybe := by
  let q := fst K Ns
  let base := q.snd'
  let schedule := snd K Ns
  let count := (length_list N).comp schedule
  let label := CoverEliminate.names_poly.comp base
  let price := binary_add' q.fst' (const 1)
  let delta (p : (Nat × Network) × List Nat) :=
    emissionBits width (Ns (CoverEliminate.names p.1.2)).length (N (p.1.1+1)).length
  let invariant (p : (Nat × Network) × List Nat) (seen : List Nat) (o : Option Network) :=
    ∀ ts, o = some ts → CoverEliminate.names ts ⊆ CoverEliminate.names p.1.2 ∧
      (F ts).length ≤ (F p.1.2).length+seen.length*delta p
  have space := (base.polyBounded_length.add (count.polyBounded.mul
    (emission_polyBounded width label.polyBounded_length price.polyBounded_length))).add (.const 1)
  refine (foldlWith_spec (step := fun limit o v => o.bind (fun ts => takePivot limit width ts v))
    q.fst' schedule ((optionSome F).comp base) (replay_step_poly width) invariant ?_ ?_ space ?_).1
  · intro p ts h
    obtain rfl := Option.some.inj h
    exact ⟨fun _ hx => hx,by simp⟩
  · intro p seen o v _ prior result successful
    cases o with
    | none => simp at successful
    | some ts =>
      obtain ⟨sub,size⟩ := prior ts rfl
      have steps : takePivot p.1.1 width ts v = some result := successful
      unfold takePivot at steps
      split at steps <;> rename_i fits
      · obtain rfl := Option.some.inj steps
        have labels (x : Nat) (hx : x ∈ CoverEliminate.names ts) :
            (N x).length ≤ (Ns (CoverEliminate.names p.1.2)).length :=
          length_le_encList_of_mem N (sub hx)
        have grows := emission_growth (limit := p.1.1) fits labels
        have included : CoverEliminate.names (emit p.1.1 width ts v :: outside ts v) ⊆ CoverEliminate.names ts := by
          intro x active
          obtain ⟨q,hq,hx⟩ := CoverEliminate.mem_names.mp active
          rcases List.mem_cons.mp hq with rfl | remains
          · obtain ⟨z,hz,known⟩ := CoverEliminate.mem_names.mp ((CoverEliminate.mem_boundary.mp hx).1)
            exact CoverEliminate.mem_names.mpr ⟨z,(CoverEliminate.mem_bucket.mp hz).1,known⟩
          · exact CoverEliminate.mem_names.mpr ⟨q,(CoverEliminate.mem_outside.mp remains).1,hx⟩
        refine ⟨fun _ hx => sub (included hx),?_⟩
        change _ ≤ (F ts).length+delta p at grows
        rw [List.length_append,List.length_singleton,Nat.succ_mul]
        exact (grows.trans (Nat.add_le_add_right size _)).trans_eq (Nat.add_assoc ..)
      · contradiction
  · intro p seen o h inv
    cases o with
    | none => simp only [encOption_none,List.length_nil]; omega
    | some ts =>
      have size := (inv ts rfl).2
      simp only [encOption_some,List.length_cons]
      exact Nat.succ_le_succ (size.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.length_le) _))

attribute [local irreducible] replay

theorem answer_poly (width : Nat) : ComputableInPolyTime
    (fun p : (Nat × Network) × List Nat => answer p.1.1 width p.2 p.1.2) Request (encOption B) := by
  let out := snd Request F
  let budget := (fst Request F).fst'.fst'
  have empty := (listIsEmpty' N).comp (CoverEliminate.names_poly.comp out)
  have value := energy_poly.comp (out.prod (const (encOut := Ns) []))
  have good := (optionSome B).comp (binary_le' value budget)
  have out := optionElimWithInput (body := fun (p : (Nat × Network) × List Nat) result =>
    if (CoverEliminate.names result).isEmpty then some (decide (energy result [] ≤ p.1.1)) else none)
    (replay_poly width) (const none) (empty.ite good (const none))
  exact out.of_enc_eq (fun p => by cases h : replay p.1.1 width p.2 p.1.2 <;> simp [answer,h])

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order
