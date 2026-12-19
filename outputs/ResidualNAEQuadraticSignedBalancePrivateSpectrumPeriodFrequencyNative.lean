import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodFrequency

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Frequency

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (TallyRow encVector encTallyRow)
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev V := encVector
private abbrev WeightEnc := encPair N I
private abbrev T := encTallyRow
private abbrev M := encList N
private abbrev E := encPair I I
private abbrev Tab := encList E
private abbrev Pt := JointReach.encPoint
private abbrev Pts := JointReach.encPoints
private abbrev X := encPair U (encPair T M)
private abbrev W := encPair V (encPair Tab (encPair B M))
private abbrev Param := encPair U M
private abbrev O := encOption M

theorem lookup_poly : ComputableInPolyTime (fun p : Table×Int=>lookup p.1 p.2) (encPair Tab I) I := by
  let A := encPair Tab I
  let p := fst A E
  let e := snd A E
  let found := findWithInput (test:=fun (q : Table×Int) e=>e.1==q.2) (fst Tab I) (beq e.fst' p.snd')
  apply (optionElimWithInput (body:=fun (_ : Table×Int) e=>e.2) found (const (encOut:=I) 0) e.snd').of_enc_eq
  intro p
  cases h : p.1.find? (fun e=>e.1==p.2) <;> simp [lookup,h]

theorem seed_poly : ComputableInPolyTime (fun p : Nat×List Int=>seed p.1 p.2) (encPair U Is) Tab := by
  let p := fst (encPair U Is) I
  let z := snd (encPair U Is) I
  let value := (contains p.snd' z).ite (const (encOut:=I) 1) (const 0)
  exact mapWithInput (f:=fun (p : Nat×List Int) z=>(z,indicator p.2 z))
    (TallyProject.box_poly.comp (fst U Is)) (z.prod value)

private abbrev Update := encPair U (encPair Tab (encPair I B))

theorem update_poly : ComputableInPolyTime (fun p : Nat×Table×Int×Bool=>update p.1 p.2.1 p.2.2.1 p.2.2.2) Update Tab := by
  let ctx := (fst Update I).snd'
  let z := snd Update I
  let w := ctx.snd'.fst'
  let x := lookup_poly.comp (ctx.fst'.prod (intBin_sub' z w))
  let y := lookup_poly.comp (ctx.fst'.prod (intBin_add' w z))
  let value := intBin_add' x (ctx.snd'.snd'.ite (intBin_neg.comp y) y)
  have entry : ComputableInPolyTime (fun p : (Nat×Table×Int×Bool)×Int=>(p.2,advance (lookup p.1.2.1) p.1.2.2.1 p.1.2.2.2 p.2)) (encPair Update I) E := by
    exact (z.prod value).of_enc_eq (fun _=>by simp [advance,signed,sub_eq_add_neg,add_comm])
  exact mapWithInput (f:=fun p z=>(z,advance (lookup p.2.1) p.2.2.1 p.2.2.2 z))
    (TallyProject.box_poly.comp (fst U (encPair Tab (encPair I B)))) entry

private abbrev A := encPair U (encPair M (encPair V (encPair Tab B)))

attribute [local irreducible] lookup in
theorem active_poly : ComputableInPolyTime (fun p : Nat×Mask×Vector×Table×Bool=>active p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) A B := by
  let src := snd U (encPair M (encPair V (encPair Tab B)))
  let points := split_points_poly.comp ((fst U (encPair M (encPair V (encPair Tab B)))).prod (src.snd'.fst'.prod src.fst'))
  let p := (fst A Pt).snd'.snd'.snd'
  let z := snd A Pt
  let x := lookup_poly.comp (p.fst'.prod (intBin_add' z.fst' z.snd'))
  let y := lookup_poly.comp (p.fst'.prod (intBin_sub' z.snd' z.fst'))
  let check := bool_not.comp (beq x (p.snd'.ite (intBin_neg.comp y) y))
  have test : ComputableInPolyTime (fun p : (Nat×Mask×Vector×Table×Bool)×JointReach.Point=>
      lookup p.1.2.2.2.1 (p.2.1+p.2.2)!=signed p.1.2.2.2.2 (lookup p.1.2.2.2.1 (-p.2.1+p.2.2))) (encPair A Pt) B := by
    exact check.of_enc_eq (fun _=>by simp [signed,sub_eq_add_neg,add_comm]; rfl)
  exact anyWithInput points test

attribute [local irreducible] update active in
theorem walk_step_poly : ComputableInPolyTime (fun p : (Nat×Mask)×Walk=>walkStep p.1.1 p.1.2 p.2) (encPair Param W) W := by
  let par := fst Param W
  let s := snd Param W
  let v := s.fst'
  let t := s.snd'.fst'
  let phase := s.snd'.snd'.fst'
  let acc := s.snd'.snd'.snd'
  let head := (headD (encA:=WeightEnc) (encL:=V) (0,0)).comp v
  let rest := listDropWithInput v (const 1)
  let zero := update_poly.comp (par.fst'.prod (t.prod (head.snd'.prod (const false))))
  let one := update_poly.comp (par.fst'.prod (t.prod (head.snd'.prod (const true))))
  let live := active_poly.comp (par.fst'.prod (par.snd'.prod (rest.prod (zero.prod phase))))
  let newPhase := bool_xor.comp (phase.prod (contains par.snd' head.fst'))
  let next0 := rest.prod (zero.prod (phase.prod acc))
  let next1 := rest.prod (one.prod (newPhase.prod (cons' head.fst' acc)))
  let empty := (listIsEmpty' WeightEnc).comp v
  apply (empty.ite s (live.ite next0 next1)).of_enc_eq
  intro z
  rcases z with ⟨⟨cap,m⟩,⟨v,t,phase,acc⟩⟩
  cases v with
  | nil => rfl
  | cons p v =>
    cases h : active cap m v (update cap t p.2 false) phase with
    | false => simp [walkStep,Function.comp_apply,h]; rfl
    | true => simp [walkStep,Function.comp_apply,h]

def Magnitude (t : Table) (n : Nat) : Prop :=
  ∀ p∈t,p.2.natAbs≤2^n

theorem lookup_magnitude (t : Table) (n : Nat) (valid : Magnitude t n) (z : Int) :
    (lookup t z).natAbs≤2^n := by
  unfold lookup
  cases h : t.find? (fun p=>p.1==z) with
  | none => simp
  | some p => exact valid p (List.mem_of_find?_eq_some h)

theorem magnitude_update (cap : Nat) (t : Table) (n : Nat) (valid : Magnitude t n) (w : Int) (b : Bool) :
    Magnitude (update cap t w b) (n+1) := by
  intro p pm
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp pm
  change (lookup t (-w+z)+signed b (lookup t (w+z))).natAbs≤_
  have x := lookup_magnitude t n valid (-w+z)
  have y := lookup_magnitude t n valid (w+z)
  have add := Int.natAbs_add_le (lookup t (-w+z)) (signed b (lookup t (w+z)))
  apply add.trans
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,Int.natAbs_neg,pow_succ] <;> omega

theorem magnitude_seed (cap : Nat) (ds : List Int) : Magnitude (seed cap ds) 0 := by
  intro p pm
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp pm
  change (indicator ds z).natAbs≤2^0
  by_cases h : z∈ds <;> simp [indicator,h]

def Shaped (cap : Nat) (t : Table) : Prop :=
  t.length=2*cap+1 ∧ ∀ p∈t,p.1∈TallyProject.box cap

theorem made_shape (cap : Nat) (h : Int→Int) : Shaped cap (makeTable cap h) := by
  constructor
  · simp [makeTable,TallyProject.box]
  · intro p pm
    obtain ⟨z,zm,rfl⟩ := List.mem_map.mp pm
    exact zm

def Bounded (cap : Nat) (v : Vector) (i : Nat) (s : Walk) : Prop :=
  s.1.Sublist v ∧ s.2.2.2.length ≤ i ∧ s.2.2.2 ⊆ TallyProject.names v ∧
    Shaped cap s.2.1 ∧ Magnitude s.2.1 i

theorem bounded_step (cap : Nat) (m : Mask) (v : Vector) (i : Nat) (s : Walk)
    (ok : Bounded cap v i s) : Bounded cap v (i+1) (walkStep cap m s) := by
  rcases s with ⟨ws,t,phase,acc⟩
  obtain ⟨sub,len,names,shape,mag⟩ := ok
  cases ws with
  | nil =>
    change Bounded cap v (i+1) ([],t,phase,acc)
    refine ⟨sub,len.trans (Nat.le_succ _),names,shape,?_⟩
    intro p pm
    exact (mag p pm).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  | cons p ws =>
    have tail : ws.Sublist v := (List.sublist_cons_self ..).trans sub
    have key : p.1∈TallyProject.names v := List.mem_map_of_mem (sub.subset List.mem_cons_self)
    cases h : active cap m ws (update cap t p.2 false) phase with
    | true =>
      simp only [walkStep,h,ite_true]
      exact ⟨tail,len.trans (Nat.le_succ _),names,made_shape cap _,magnitude_update cap t i mag p.2 false⟩
    | false =>
      simp only [walkStep,h,Bool.false_eq_true,ite_false]
      have accScope : p.1::acc⊆TallyProject.names v := by
        intro x xm
        rcases List.mem_cons.mp xm with rfl|old
        · exact key
        · exact names old
      exact ⟨tail,by simp; omega,accScope,made_shape cap _,magnitude_update cap t i mag p.2 true⟩

theorem bounded_run (cap : Nat) (r : TallyRow) (m : Mask) (i : Nat) :
    Bounded cap r.1 i ((walkStep cap m)^[i] (r.1,seed cap r.2,false,[])) := by
  induction i with
  | zero => exact ⟨List.Sublist.refl _,Nat.le_refl 0,fun _ h=>False.elim (List.not_mem_nil h),made_shape cap _,magnitude_seed cap r.2⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact bounded_step cap m _ _ _ ih

private def capacity (n : Nat) : Nat := 2*n+2*((2*n+1)*(6*n+11))+n*(2*n+1)+5

theorem storage_bound (cap : Nat) (r : TallyRow) (m : Mask) (i : Nat) (room : i≤r.1.length) :
    (W ((walkStep cap m)^[i] (r.1,seed cap r.2,false,[]))).length≤capacity (X (cap,r,m)).length := by
  let n := (X (cap,r,m)).length
  let s := (walkStep cap m)^[i] (r.1,seed cap r.2,false,[])
  obtain ⟨sub,count,scope,shape,mag⟩ := bounded_run cap r m i
  have capLe : cap≤n := by
    simpa only [encUnary_apply,List.length_replicate] using (length_le_encPair_left U (encPair T M) (cap,r,m))
  have vLe : (V r.1).length≤n :=
    (length_le_encPair_left V Is r).trans ((length_le_encPair_left T M (r,m)).trans (length_le_encPair_right U (encPair T M) (cap,r,m)))
  have num : i≤n := room.trans ((length_le_length_encList WeightEnc r.1).trans vLe)
  have vBits : (V s.1).length≤n := (length_encList_sublist WeightEnc sub).trans vLe
  have nameBits (x : Nat) (xm : x∈s.2.2.2) : (N x).length≤n := by
    obtain ⟨p,pm,eq⟩ := List.mem_map.mp (scope xm)
    rw [←eq]
    exact (length_le_encPair_left N I p).trans ((length_le_encList_of_mem WeightEnc pm).trans vLe)
  have freqBits : (M s.2.2.2).length≤n*(2*n+1) :=
    (length_encList_le N _ nameBits).trans (Nat.mul_le_mul_right _ (count.trans num))
  have entryBits (p : Entry) (pm : p∈s.2.1) : (E p).length≤3*n+5 := by
    have key := (TallyProject.box_exact cap _).mp (shape.2 p pm)
    have keyAbs : p.1.natAbs≤cap := by
      rw [Int.abs_eq_natAbs] at key
      exact_mod_cast key
    have keySize : (I p.1).length≤n+1 := by
      rw [length_encIntBin]
      exact Nat.add_le_add_right ((Nat.size_le_self _).trans (keyAbs.trans capLe)) 1
    have value := (mag p pm).trans (Nat.pow_le_pow_right (by decide) num)
    have valueSize : (I p.2).length≤n+2 := by
      rw [length_encIntBin]
      have high : 2^n < (2:Nat)^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
      have bits := Nat.size_le.mpr (value.trans_lt high)
      omega
    rw [length_encPair]
    omega
  have tabBits : (Tab s.2.1).length≤(2*n+1)*(6*n+11) := by
    have bound := length_encList_le E s.2.1 entryBits
    have len : s.2.1.length≤2*n+1 := by rw [shape.1]; omega
    have next := bound.trans (Nat.mul_le_mul_right _ len)
    simpa only [show 2*(3*n+5)+1=6*n+11 by omega] using next
  change (W s).length≤capacity n
  simp only [W,length_encPair,encBool_apply,List.length_singleton,capacity]
  omega

theorem run_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>run p.1 p.2.1 p.2.2) X M := by
  let cap := fst U (encPair T M)
  let row := (snd U (encPair T M)).fst'
  let m := (snd U (encPair T M)).snd'
  let init := row.fst'.prod ((seed_poly.comp (cap.prod row.snd')).prod ((const (encOut:=B) false).prod (const (encOut:=M) [])))
  let fuel := (length_list WeightEnc).comp row.fst'
  have n : PolyBounded (fun p : Nat×TallyRow×Mask=>(X p).length) (fun p=>(X p).length) := .self
  let pair := ((PolyBounded.const 2).mul n).add (.const 1)
  let cells := pair.mul (((PolyBounded.const 6).mul n).add (.const 11))
  have size : PolyBounded (fun p : Nat×TallyRow×Mask=>(X p).length) (fun p=>capacity (X p).length) :=
    (((PolyBounded.const 2).mul n).add ((PolyBounded.const 2).mul cells)).add (n.mul pair) |>.add (.const 5)
  have iter := iterateWith (par:=fun p : Nat×TallyRow×Mask=>(p.1,p.2.2)) (step:=fun q=>walkStep q.1 q.2)
    (cap.prod m) fuel init walk_step_poly size (fun p i hi=>storage_bound p.1 p.2.1 p.2.2 i hi)
  exact (listReverse N).comp iter.snd'.snd'.snd'

attribute [local irreducible] run splitCheck in
theorem separate_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>separate p.1 p.2.1 p.2.2) X O := by
  apply (split_check_poly.ite (const (encOut:=O) none) ((optionSome M).comp run_poly)).of_enc_eq
  intro p
  cases h : splitCheck p.1 p.2.1 p.2.2 <;> simp [separate,Function.comp_apply,h,run_eq]

#print axioms lookup_poly
#print axioms active_poly
#print axioms walk_step_poly
#print axioms storage_bound
#print axioms run_poly
#print axioms separate_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Frequency

