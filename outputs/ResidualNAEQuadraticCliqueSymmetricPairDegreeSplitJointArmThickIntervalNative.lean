import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFieldQuery

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

abbrev IntervalInsertState := Option FieldInterval × List FieldInterval

def intervalInsertTick (st : IntervalInsertState) (q : FieldInterval) : IntervalInsertState :=
  match st.1 with
  | none => (none,q::st.2)
  | some p =>
    if p.2<q.1 then (none,q::p::st.2)
    else if q.2<p.1 then (some p,q::st.2)
    else (some (intervalHull p q),st.2)

def intervalInsertFinish (st : IntervalInsertState) : List FieldInterval :=
  st.2.reverse++st.1.toList

theorem insert_finish_none (ps acc : List FieldInterval) :
    intervalInsertFinish (ps.foldl intervalInsertTick (none,acc))=acc.reverse++ps := by
  induction ps generalizing acc with
  | nil => simp [intervalInsertFinish]
  | cons q qs ih => simp [intervalInsertTick,List.foldl_cons,ih,List.reverse_cons,List.append_assoc]

theorem insert_finish_some (p : FieldInterval) (ps acc : List FieldInterval) :
    intervalInsertFinish (ps.foldl intervalInsertTick (some p,acc))=acc.reverse++insertFieldInterval p ps := by
  induction ps generalizing p acc with
  | nil => simp [intervalInsertFinish,insertFieldInterval]
  | cons q qs ih =>
    rw [List.foldl_cons,intervalInsertTick,insertFieldInterval]
    by_cases left : p.2<q.1
    · simp [left,insert_finish_none,List.reverse_cons,List.append_assoc]
    · by_cases right : q.2<p.1
      · simp [left,right,ih,List.reverse_cons,List.append_assoc]
      · simp [left,right,ih]

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev OV := encOption V
private abbrev S := encPair OV Vs
private abbrev B := encBool
private abbrev K := encPair S V
private abbrev P := encPair V Vs

theorem interval_hull_poly : ComputableInPolyTime (fun p : FieldInterval×FieldInterval => intervalHull p.1 p.2)
    (encPair V V) V := by
  let a := fst V V
  let b := snd V V
  let low := (intBin_le' a.fst' b.fst').ite a.fst' b.fst'
  let high := (intBin_le' a.snd' b.snd').ite b.snd' a.snd'
  exact (low.prod high).of_enc_eq (fun p => by simp [intervalHull,min_def,max_def])

theorem interval_insert_tick_poly :
    ComputableInPolyTime (fun p : IntervalInsertState×FieldInterval => intervalInsertTick p.1 p.2) K S := by
  let absent := (const (encOut := OV) none).prod (cons' (snd S V) (fst S V).snd')
  let k := fst K V
  let p := snd K V
  let q := k.snd'
  let acc := k.fst'.snd'
  let left := intBin_lt' p.snd' q.fst'
  let right := intBin_lt' q.snd' p.fst'
  let someP := (optionSome V).comp p
  let noneP := const (encIn := encPair K V) (encOut := OV) none
  let hull := (optionSome V).comp (interval_hull_poly.comp (p.prod q))
  have body : ComputableInPolyTime (fun x : (IntervalInsertState×FieldInterval)×FieldInterval =>
      if x.2.2<x.1.2.1 then (none,x.1.2::x.2::x.1.1.2)
      else if x.1.2.2<x.2.1 then (some x.2,x.1.2::x.1.1.2)
      else (some (intervalHull x.2 x.1.2),x.1.1.2)) (encPair K V) S :=
    (left.ite (noneP.prod (cons' q (cons' p acc)))
      (right.ite (someP.prod (cons' q acc)) (hull.prod acc))).of_enc_eq (fun x => by simp)
  exact (optionElimWithInput (body := fun (q : IntervalInsertState×FieldInterval) p =>
      if p.2<q.2.1 then (none,q.2::p::q.1.2)
      else if q.2.2<p.1 then (some p,q.2::q.1.2)
      else (some (intervalHull p q.2),q.1.2))
    (fst S V).fst' absent body).of_enc_eq (fun p => by cases h : p.1.1 <;> simp [intervalInsertTick,h])

private theorem hull_encoding_length (p q : FieldInterval) :
    (V (intervalHull p q)).length≤(V p).length+(V q).length := by
  rcases p with ⟨a,b⟩
  rcases q with ⟨c,d⟩
  simp only [intervalHull,length_encPair]
  by_cases lo : a≤c <;> by_cases hi : b≤d <;>
    simp [min_def,max_def,lo,hi] <;> omega

private theorem interval_list_cons_size (q : FieldInterval) (ps : List FieldInterval) :
    (Vs (q::ps)).length=2*(V q).length+1+(Vs ps).length := by
  change ((encList V) (q::ps)).length=_
  rw [encList_cons,List.length_append,length_frame]

private theorem insert_state_none_size (ps : List FieldInterval) :
    (S (none,ps)).length=1+(Vs ps).length := by
  rw [length_encPair,encOption_none]
  rfl

private theorem insert_state_some_size (p : FieldInterval) (ps : List FieldInterval) :
    (S (some p,ps)).length=2*(1+(V p).length)+1+(Vs ps).length := by
  rw [length_encPair,encOption_some,List.length_cons]
  change 2*((V p).length+1)+1+(Vs ps).length=_
  omega

private theorem insert_tick_growth (st : IntervalInsertState) (q : FieldInterval) :
    (S (intervalInsertTick st q)).length≤(S st).length+2*(V q).length+1 := by
  rcases st with ⟨pending,acc⟩
  cases pending with
  | none =>
    change (S (none,q::acc)).length≤(S (none,acc)).length+2*(V q).length+1
    rw [insert_state_none_size,insert_state_none_size,interval_list_cons_size]
    omega
  | some p =>
    have bound := hull_encoding_length p q
    change (S (if p.2<q.1 then (none,q::p::acc) else if q.2<p.1 then (some p,q::acc)
      else (some (intervalHull p q),acc))).length≤_
    by_cases left : p.2<q.1
    · rw [ite_eq_left left,insert_state_none_size,insert_state_some_size,
        interval_list_cons_size,interval_list_cons_size]
      omega
    · by_cases right : q.2<p.1
      · rw [ite_eq_right left,ite_eq_left right,insert_state_some_size,insert_state_some_size,
          interval_list_cons_size]
        omega
      · rw [ite_eq_right left,ite_eq_right right,insert_state_some_size,insert_state_some_size]
        omega

private theorem member_interval_encoding (ps : List FieldInterval) {q : FieldInterval} (hq : q∈ps) :
    (V q).length≤(Vs ps).length := by
  have hit : (V q).length∈ps.map (fun a => (V a).length) := List.mem_map_of_mem hq
  exact (List.single_le_sum (fun _ _ => Nat.zero_le _) _ hit).trans (sum_length_le_length_encList V ps)

theorem interval_insert_poly :
    ComputableInPolyTime (fun p : FieldInterval×List FieldInterval => insertFieldInterval p.1 p.2) P Vs := by
  let init := ((optionSome V).comp (fst V Vs)).prod (const (encOut := Vs) [])
  have tick : ComputableInPolyTime (fun p : (Bool×IntervalInsertState)×FieldInterval =>
      intervalInsertTick p.1.2 p.2) (encPair (encPair B S) V) S :=
    interval_insert_tick_poly.comp ((fst (encPair B S) V).snd'.prod (snd (encPair B S) V))
  have run := foldlWith_of_bounded_growth (step := fun (_ : Bool) st q => intervalInsertTick st q)
    (const (encIn := P) (encOut := B) false) (snd V Vs) init tick
    (growth := fun p => 2*(P p).length+1)
    ((PolyBounded.const 2).mul .self |>.add (.const 1))
    (fun p st q hq => by
      have bound : (V q).length≤(P p).length :=
        (member_interval_encoding p.2 hq).trans (length_le_encPair_right V Vs p)
      have step := insert_tick_growth st q
      change (S (intervalInsertTick st q)).length≤(S st).length+(2*(P p).length+1)
      omega)
  have finish : ComputableInPolyTime intervalInsertFinish S Vs := by
    let pending := (fst OV Vs)
    let tail := (listReverse V).comp (snd OV Vs)
    have list : ComputableInPolyTime (fun q : IntervalInsertState => q.1.toList) S Vs :=
      (optionElimWithInput (body := fun (_ : IntervalInsertState) p => [p]) pending
        (const []) (cons' (snd S V) (const []))).of_enc_eq (fun p => by cases p.1 <;> rfl)
    exact listAppend' tail list
  exact (finish.comp run).of_enc_eq (fun p => by simp [insert_finish_some])

theorem interval_insert_encoding_bound (p : FieldInterval) (ps : List FieldInterval) :
    (Vs (insertFieldInterval p ps)).length≤(Vs ps).length+2*(V p).length+1 := by
  induction ps generalizing p with
  | nil => rw [insertFieldInterval,interval_list_cons_size]; omega
  | cons q qs ih =>
    by_cases left : p.2<q.1
    · rw [insertFieldInterval,ite_eq_left left,interval_list_cons_size]
      omega
    · by_cases right : q.2<p.1
      · have old := ih p
        rw [insertFieldInterval,ite_eq_right left,ite_eq_left right,interval_list_cons_size,interval_list_cons_size]
        omega
      · have old := ih (intervalHull p q)
        have hull := hull_encoding_length p q
        rw [insertFieldInterval,ite_eq_right left,ite_eq_right right,interval_list_cons_size]
        omega

theorem interval_normalize_poly : ComputableInPolyTime normalizeFieldIntervals Vs Vs := by
  have step : ComputableInPolyTime (fun p : (Bool×List FieldInterval)×FieldInterval =>
      insertFieldInterval p.2 p.1.2) (encPair (encPair B Vs) V) Vs :=
    interval_insert_poly.comp ((snd (encPair B Vs) V).prod (fst (encPair B Vs) V).snd')
  have run := foldlWith_of_bounded_growth (step := fun (_ : Bool) ps q => insertFieldInterval q ps)
    (const (encIn := Vs) (encOut := B) false) (listReverse V) (const []) step
    (growth := fun ps => 2*(Vs ps).length+1) ((PolyBounded.const 2).mul .self |>.add (.const 1))
    (fun ps st q hq => by
      have mem := member_interval_encoding ps (List.mem_reverse.mp hq)
      have bound := interval_insert_encoding_bound q st
      omega)
  have eq (ps : List FieldInterval) : normalizeFieldIntervals ps=ps.foldr insertFieldInterval [] := by
    induction ps with
    | nil => rfl
    | cons p ps ih => simp [normalizeFieldIntervals,ih]
  exact run.of_enc_eq (fun ps => by rw [eq,List.foldr_eq_foldl_reverse])

theorem thick_extend_poly :
    ComputableInPolyTime (fun p : Int×List FieldInterval => thickExtend p.1 p.2) (encPair I Vs) Vs := by
  let ctx := encPair I Vs
  let w := (fst ctx V).fst'
  let q := snd ctx V
  let plus := mapWithInput (f := fun (p : Int×List FieldInterval) q => (q.1+p.1,q.2+p.1))
    (snd I Vs) ((intBin_add' q.fst' w).prod (intBin_add' q.snd' w))
  let minus := mapWithInput (f := fun (p : Int×List FieldInterval) q => (q.1+ -p.1,q.2+ -p.1))
    (snd I Vs) ((intBin_add' q.fst' (intBin_neg.comp w)).prod (intBin_add' q.snd' (intBin_neg.comp w)))
  exact interval_normalize_poly.comp (listAppend' (listAppend' (snd I Vs) plus) minus)

#print axioms interval_insert_poly
#print axioms interval_normalize_poly
#print axioms thick_extend_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

