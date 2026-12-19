import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickIntervalNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

abbrev ThickBudget := Nat × (Nat × Nat)
abbrev ThickState := Option (List FieldInterval)

def thickEndpointOK (limit : Nat) (p : FieldInterval) : Bool :=
  decide (p.1.natAbs≤limit) && decide (p.2.natAbs≤limit)

def boundedThickExtend (b : ThickBudget) (st : ThickState) (w : Int) : ThickState :=
  st.bind fun ps =>
    let out := thickExtend w ps
    if decide (out.length≤b.2.1) && out.all (thickEndpointOK b.2.2) then some out else none

def boundedThickReach (p : ThickBudget × List Int) : ThickState :=
  p.2.foldr (fun w st => boundedThickExtend p.1 st w)
    (if 1≤p.1.2.1 then some [(0,(p.1.1:Int))] else none)

theorem thick_union_point_abs (D : Nat) (ws : List Int) {x : Int} (mem : intervalUnion (thickReach D ws) x) :
    x.natAbs≤fieldLimit ws+D := by
  obtain ⟨h,hmem,lo,hi⟩ := (thick_reach_exact D ws x).mp mem
  have rad := values_bound ws hmem
  omega

theorem thick_endpoint_abs (D : Nat) (ws : List Int) {p : FieldInterval} (mem : p∈thickReach D ws) :
    p.1.natAbs≤fieldLimit ws+D ∧ p.2.natAbs≤fieldLimit ws+D := by
  have width := (thick_reach_valid D ws).1 p mem
  have le : p.1≤p.2 := by omega
  exact ⟨thick_union_point_abs D ws ⟨p,mem,le_rfl,le⟩,thick_union_point_abs D ws ⟨p,mem,le,le_rfl⟩⟩

theorem bounded_thick_exact (b : ThickBudget) (ws : List Int) (lim : fieldLimit ws+b.1≤b.2.2) :
    boundedThickReach (b,ws)=cappedThickReach b.1 b.2.1 ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have rad : fieldLimit (w::ws)=w.natAbs+fieldLimit ws := rfl
    have lower : fieldLimit ws+b.1≤b.2.2 := by omega
    unfold boundedThickReach at ih ⊢
    rw [List.foldr_cons,ih lower,cappedThickReach]
    cases h : cappedThickReach b.1 b.2.1 ws with
    | none => simp [boundedThickExtend]
    | some ps =>
      have eq := (capped_thick_sound b.1 b.2.1 ws h).1
      have all : (thickExtend w ps).all (thickEndpointOK b.2.2)=true := by
        apply List.all_eq_true.mpr
        intro p hp
        have hit : p∈thickReach b.1 (w::ws) := by rwa [eq] at hp
        have e := thick_endpoint_abs b.1 (w::ws) hit
        simp [thickEndpointOK,e.1.trans lim,e.2.trans lim]
      simp [boundedThickExtend,all]

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev B := encPair N (encPair U N)
private abbrev O := encOption Vs
private abbrev P := encPair B Is
private abbrev S := encPair (encPair B O) I
private abbrev Query := encPair (encPair N U) (encPair Is (encPair I I))

theorem thick_endpoint_ok_poly :
    ComputableInPolyTime (fun p : Nat×FieldInterval => thickEndpointOK p.1 p.2) (encPair N V) encBool := by
  let lim := fst N V
  let a := intBin_natAbs.comp (snd N V).fst'
  let b := intBin_natAbs.comp (snd N V).snd'
  exact bool_and' (binary_le' a lim) (binary_le' b lim)

theorem bounded_thick_extend_poly :
    ComputableInPolyTime (fun p : (ThickBudget×ThickState)×Int => boundedThickExtend p.1.1 p.1.2 p.2) S O := by
  let ctx := fst S Vs
  let b := ctx.fst'.fst'
  let ps := snd S Vs
  let out := thick_extend_poly.comp (ctx.snd'.prod ps)
  let limit := b.snd'.snd'
  let cap := b.snd'.fst'
  have check : ComputableInPolyTime (fun p : ((ThickBudget×ThickState)×Int)×List FieldInterval =>
      (thickExtend p.1.2 p.2).all (thickEndpointOK p.1.1.1.2.2)) (encPair S Vs) encBool :=
    allWithInput (test := fun (p : ((ThickBudget×ThickState)×Int)×List FieldInterval) x =>
      thickEndpointOK p.1.1.1.2.2 x) out
      (thick_endpoint_ok_poly.comp ((limit.comp (fst (encPair S Vs) V)).prod (snd (encPair S Vs) V)))
  let pass := bool_and' (unary_le' ((length_list V).comp out) cap) check
  let body := pass.ite ((optionSome Vs).comp out) (const none)
  exact (optionElimWithInput (body := fun p ps =>
      let out := thickExtend p.2 ps
      if decide (out.length≤p.1.1.2.1) && out.all (thickEndpointOK p.1.1.2.2) then some out else none)
    (fst (encPair B O) I).snd' (const none) body).of_enc_eq
    (fun p => by cases p.1.2 <;> simp [boundedThickExtend])

private def thickStateBound (n : Nat) : Nat := n*(2*(3*(n+1)+1)+1)+1

private theorem thick_state_bound_poly : PolyBounded (fun p : ThickBudget×List Int => (P p).length)
    (fun p => thickStateBound (P p).length) := by
  unfold thickStateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul
    (((PolyBounded.const 3).mul (PolyBounded.self.add (.const 1))).add (.const 1))).add (.const 1))).add (.const 1)

private theorem bounded_thick_step_growth (p : ThickBudget×List Int) (st : ThickState) (w : Int)
    (_ : w∈p.2.reverse) :
    (O (boundedThickExtend p.1 st w)).length≤(O st).length+thickStateBound (P p).length := by
  let n := (P p).length
  have cap : p.1.2.1≤n := by
    have h := (length_le_encPair_left U N p.1.2).trans
      ((length_le_encPair_right N (encPair U N) p.1).trans (length_le_encPair_left B Is p))
    change p.1.2.1≤(P p).length
    simpa only [encUnary_apply,List.length_replicate] using h
  have limit : (N p.1.2.2).length≤n :=
    (length_le_encPair_right U N p.1.2).trans
      ((length_le_encPair_right N (encPair U N) p.1).trans (length_le_encPair_left B Is p))
  cases st with
  | none => simp [boundedThickExtend,encOption_none]
  | some ps =>
    change (O (if decide ((thickExtend w ps).length≤p.1.2.1) &&
      (thickExtend w ps).all (thickEndpointOK p.1.2.2) then some (thickExtend w ps) else none)).length≤_
    split
    next pass =>
      let out := thickExtend w ps
      have h : out.length≤p.1.2.1 ∧ ∀ x∈out,thickEndpointOK p.1.2.2 x=true := by
        simpa [out,Bool.and_eq_true,List.all_eq_true] using pass
      have endpoint (x : Int) (h : x.natAbs≤p.1.2.2) : (I x).length≤n+1 := by
        have le := (length_encNat_mono h).trans limit
        rw [length_encNat_eq_size] at le
        rw [length_encIntBin]
        omega
      have width (x : FieldInterval) (hx : x∈out) : (V x).length≤3*(n+1)+1 := by
        have both := h.2 x hx
        simp only [thickEndpointOK,Bool.and_eq_true,decide_eq_true_eq] at both
        have a := endpoint x.1 both.1
        have b := endpoint x.2 both.2
        rw [length_encPair]
        omega
      have size := (length_encList_le V out width).trans (Nat.mul_le_mul_right _ (h.1.trans cap))
      change (Vs out).length≤n*(2*(3*(n+1)+1)+1) at size
      rw [encOption_some,List.length_cons]
      change (Vs out).length+1≤(O (some ps)).length+thickStateBound n
      unfold thickStateBound
      omega
    next => simp only [encOption_none,List.length_nil]; omega

theorem bounded_thick_reach_poly : ComputableInPolyTime boundedThickReach P O := by
  let b := fst B Is
  let d := intBin_natCast.comp b.fst'
  let row := (const (encOut := I) 0).prod d
  let start := (unary_le' (const 1) b.snd'.fst').ite
    ((optionSome Vs).comp (cons' row (const []))) (const none)
  have run := foldlWith_of_bounded_growth (step := boundedThickExtend) (fst B Is)
    ((listReverse I).comp (snd B Is)) start bounded_thick_extend_poly thick_state_bound_poly bounded_thick_step_growth
  exact run.of_enc_eq (fun p => by
    simp only [boundedThickReach,List.foldr_eq_foldl_reverse,Function.comp_def,decide_eq_true_eq])

theorem capped_thick_reach_poly :
    ComputableInPolyTime (fun p : (Nat×Nat)×List Int => cappedThickReach p.1.1 p.1.2 p.2)
      (encPair (encPair N U) Is) O := by
  let h := fst (encPair N U) Is
  let ws := snd (encPair N U) Is
  let limit := binary_add' (field_limit_poly.comp ws) h.fst'
  exact (bounded_thick_reach_poly.comp ((h.fst'.prod (h.snd'.prod limit)).prod ws)).of_enc_eq
    (fun p => by
      change O (cappedThickReach p.1.1 p.1.2 p.2)=
        O (boundedThickReach ((p.1.1,p.1.2,fieldLimit p.2+p.1.1),p.2))
      rw [bounded_thick_exact (p.1.1,p.1.2,fieldLimit p.2+p.1.1) p.2 (by rfl)])

theorem interval_hit_poly :
    ComputableInPolyTime (fun p : List FieldInterval×(Int×Int) => intervalHit p.1 p.2.1 p.2.2)
      (encPair Vs V) encBool := by
  let Q := encPair Vs V
  let args := (fst Q V).snd'
  let row := snd Q V
  exact anyWithInput (test := fun (p : List FieldInterval×(Int×Int)) q =>
      decide (q.1≤p.2.2) && decide (p.2.1≤q.2))
    (fst Vs V) (bool_and' (intBin_le' row.fst' args.snd') (intBin_le' args.fst' row.snd'))

theorem wide_field_query_poly :
    ComputableInPolyTime (fun p : (Nat×Nat)×(List Int×(Int×Int)) =>
      wideFieldQuery p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) Query (encOption encBool) := by
  let h := fst (encPair N U) (encPair Is V)
  let ws := snd (encPair N U) (encPair Is V)
  let start := intBin_add' ws.snd'.fst' (intBin_natCast.comp h.fst')
  let finish := ws.snd'.snd'
  let go := capped_thick_reach_poly.comp (h.prod ws.fst')
  let ctx := fst Query Vs
  let ps := snd Query Vs
  let hit := interval_hit_poly.comp (ps.prod ((start.comp ctx).prod (finish.comp ctx)))
  let run := optionElimWithInput (body := fun (p : (Nat×Nat)×(List Int×(Int×Int))) ps =>
      some (intervalHit ps (p.2.2.1+(p.1.1:Int)) p.2.2.2)) go (const none)
    ((optionSome encBool).comp hit)
  exact ((intBin_le' start finish).ite run (const none)).of_enc_eq
    (fun p => by unfold wideFieldQuery; cases h : cappedThickReach p.1.1 p.1.2 p.2.1 <;> simp [h])

#print axioms capped_thick_reach_poly
#print axioms wide_field_query_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

