import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineObservation

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineObservation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector)
open Direction (TallyRow encVector encTallyRow)
open Period (Mask)
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach (Point Columns)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev M := encList N
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev P := JointReach.encPoint
private abbrev Ps := JointReach.encPoints
private abbrev C := JointReach.encColumn
private abbrev Cs := JointReach.encColumns
private abbrev X := encPair U (encPair T M)
private abbrev Y := encPair U (encPair T (encPair M B))
private abbrev W := encPair Cs (encPair P M)
private abbrev Z := encPair U (encPair Cs P)

theorem unit_vector_poly : ComputableInPolyTime unitVector M V :=
  map ((id' (encIn:=N)).prod (const (encOut:=I) 1))

theorem budget_poly : ComputableInPolyTime (fun p : Nat×Mask=>budget p.1 p.2) (encPair U M) U :=
  unary_add' (fst U M) ((length_list N).comp (snd U M))

theorem hits_poly : ComputableInPolyTime (fun p : TallyRow×Mask×Bool×Point=>hits p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair T (encPair M (encPair B P))) B := by
  let s := snd T (encPair M (encPair B P))
  let v := unit_vector_poly.comp s.fst'
  let bit := s.snd'.fst'
  let point := s.snd'.snd'
  let residue := TallyAffine.residue_poly.comp (v.prod (bit.prod point.snd'))
  exact bool_and' (contains (fst T (encPair M (encPair B P))).snd' point.fst') residue

theorem points_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>points p.1 p.2.1 p.2.2) X Ps := by
  let r := (snd U (encPair T M)).fst'
  let m := (snd U (encPair T M)).snd'
  let cap := budget_poly.comp ((fst U (encPair T M)).prod m)
  exact JointReach.aligned_reach_poly.comp (cap.prod (r.fst'.prod (unit_vector_poly.comp m)))

attribute [local irreducible] points hits in
theorem possible_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask×Bool=>possible p.1 p.2.1 p.2.2.1 p.2.2.2) Y B := by
  let s := snd U (encPair T (encPair M B))
  let data := points_poly.comp ((fst U (encPair T (encPair M B))).prod (s.fst'.prod s.snd'.fst'))
  let ctx := (fst Y P).snd'
  let test := hits_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (ctx.snd'.snd'.prod (snd Y P))))
  exact anyWithInput (test:=fun (p : Nat×TallyRow×Mask×Bool) z=>hits p.2.1 p.2.2.1 p.2.2.2 z) data test

attribute [local irreducible] JointReach.reach in
theorem advance_poly : ComputableInPolyTime (fun p : Nat×Walk=>advance p.1 p.2) (encPair U W) W := by
  let cap := fst U W
  let s := snd U W
  let cs := s.fst'
  let p := s.snd'.fst'
  let acc := s.snd'.snd'
  let head := (headD (encA:=C) (encL:=Cs) (0,(0,0))).comp cs
  let rest := listDropWithInput cs (const 1)
  let tail := JointReach.reach_poly.comp (cap.prod rest)
  let pos := JointReach.minus_poly.comp (p.prod head.snd')
  let neg := JointReach.plus_poly.comp (p.prod head.snd')
  let plus := rest.prod (pos.prod (cons' head.fst' acc))
  let minus := rest.prod (neg.prod acc)
  let stop := (const (encOut:=Cs) []).prod ((const (encOut:=P) (0,0)).prod acc)
  let choose := (contains tail pos).ite plus ((contains tail neg).ite minus stop)
  apply (((listIsEmpty' C).comp cs).ite s choose).of_enc_eq
  intro q
  rcases q with ⟨cap,cs,p,acc⟩
  cases cs with
  | nil => rfl
  | cons c cs =>
    simp [advance,Function.comp_apply]

theorem reach_box (cap : Nat) (cs : Columns) (p : Point) (pm : p∈JointReach.reach cap cs) : p∈JointReach.box cap := by
  cases cs with
  | nil =>
    have eq : p=(0,0) := by simpa [JointReach.reach] using pm
    subst p
    exact (JointReach.box_exact cap _).mpr (by simp)
  | cons c cs =>
    rw [JointReach.reach_cons,JointReach.step] at pm
    exact (List.mem_filter.mp pm).1

def Bounded (cap : Nat) (cs : Columns) (p : Point) (i : Nat) (s : Walk) : Prop :=
  s.1.Sublist cs ∧ s.2.2.length ≤ i ∧ s.2.2 ⊆ JointReach.names cs ∧
    (s.2.1=p ∨ s.2.1∈JointReach.box cap)

theorem bounded_step (cap : Nat) (cs : Columns) (p : Point) (i : Nat) (s : Walk)
    (before : Bounded cap cs p i s) : Bounded cap cs p (i+1) (advance cap s) := by
  rcases s with ⟨rows,z,acc⟩
  obtain ⟨sub,len,names,point⟩ := before
  cases rows with
  | nil => exact ⟨sub,len.trans (Nat.le_succ _),names,point⟩
  | cons c rows =>
    have rest : rows.Sublist cs := (List.sublist_cons_self ..).trans sub
    cases h : (JointReach.reach cap rows).contains (JointReach.minus z c.2) with
    | true =>
      simp only [advance,h,ite_true]
      have scope : c.1::acc⊆JointReach.names cs := by
        intro x xm
        rcases List.mem_cons.mp xm with rfl|old
        · exact List.mem_map_of_mem (sub.subset List.mem_cons_self)
        · exact names old
      exact ⟨rest,by simp; omega,scope,Or.inr (reach_box _ _ _ (List.contains_iff_mem.mp h))⟩
    | false =>
      cases j : (JointReach.reach cap rows).contains (JointReach.plus z c.2) with
      | true =>
        simp only [advance,h,j,Bool.false_eq_true,ite_false,ite_true]
        exact ⟨rest,len.trans (Nat.le_succ _),names,Or.inr (reach_box _ _ _ (List.contains_iff_mem.mp j))⟩
      | false =>
        simp only [advance,h,j,Bool.false_eq_true,ite_false]
        exact ⟨List.nil_sublist _,len.trans (Nat.le_succ _),names,Or.inr ((JointReach.box_exact cap _).mpr (by simp))⟩

theorem bounded_run (cap : Nat) (cs : Columns) (p : Point) (i : Nat) :
    Bounded cap cs p i ((advance cap)^[i] (cs,p,[])) := by
  induction i with
  | zero => exact ⟨List.Sublist.refl _,Nat.le_refl 0,fun _ h=>False.elim (List.not_mem_nil h),Or.inl rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact bounded_step _ _ _ _ _ ih

private def capacity (n : Nat) : Nat := 8*n+10+n*(2*n+1)

theorem storage_bound (cap : Nat) (cs : Columns) (p : Point) (i : Nat) (room : i≤cs.length) :
    (W ((advance cap)^[i] (cs,p,[]))).length≤capacity (Z (cap,cs,p)).length := by
  let n := (Z (cap,cs,p)).length
  let s := (advance cap)^[i] (cs,p,[])
  obtain ⟨sub,len,scope,point⟩ := bounded_run cap cs p i
  have capLe : cap≤n := by
    simpa only [encUnary_apply,List.length_replicate] using (length_le_encPair_left U (encPair Cs P) (cap,cs,p))
  have csLe : (Cs cs).length≤n := (length_le_encPair_left Cs P (cs,p)).trans (length_le_encPair_right U (encPair Cs P) (cap,cs,p))
  have pLe : (P p).length≤n := (length_le_encPair_right Cs P (cs,p)).trans (length_le_encPair_right U (encPair Cs P) (cap,cs,p))
  have count := room.trans ((length_le_length_encList C cs).trans csLe)
  have remaining : (Cs s.1).length≤n := (length_encList_sublist C sub).trans csLe
  have per (v : Nat) (vm : v∈s.2.2) : (N v).length≤n := by
    obtain ⟨c,cm,eq⟩ := List.mem_map.mp (scope vm)
    rw [←eq]
    exact (length_le_encPair_left N P c).trans ((length_le_encList_of_mem C cm).trans csLe)
  have acc : (M s.2.2).length≤n*(2*n+1) := (length_encList_le N _ per).trans (Nat.mul_le_mul_right _ (len.trans count))
  have pt : (P s.2.1).length≤3*n+4 := by
    rcases point with same|inside
    · rw [same]; omega
    · have both := (JointReach.box_exact cap _).mp inside
      have width (z : Int) (h : |z|≤(cap:Int)) : (I z).length≤n+1 := by
        rw [Int.abs_eq_natAbs] at h
        have q : z.natAbs≤cap := by exact_mod_cast h
        rw [length_encIntBin]
        exact Nat.add_le_add_right ((Nat.size_le_self _).trans (q.trans capLe)) 1
      have a := width _ both.1
      have b := width _ both.2
      rw [length_encPair]
      change 2*(I s.2.1.1).length+1+(I s.2.1.2).length≤3*n+4
      change (I s.2.1.1).length≤n+1 at a
      change (I s.2.1.2).length≤n+1 at b
      omega
  change (W s).length≤capacity n
  change (encPair Cs (encPair P M) s).length≤capacity n
  rw [length_encPair,length_encPair]
  change 2*(Cs s.1).length+1+(2*(P s.2.1).length+1+(M s.2.2).length)≤capacity n
  unfold capacity
  omega

attribute [local irreducible] advance in
theorem run_backtrack_poly : ComputableInPolyTime (fun p : Nat×Columns×Point=>runBacktrack p.1 p.2.1 p.2.2) Z M := by
  let cap := fst U (encPair Cs P)
  let start := (snd U (encPair Cs P)).fst'.prod ((snd U (encPair Cs P)).snd'.prod (const (encOut:=M) []))
  let fuel := (length_list C).comp (snd U (encPair Cs P)).fst'
  have n : PolyBounded (fun p : Nat×Columns×Point=>(Z p).length) (fun p=>(Z p).length) := .self
  have size : PolyBounded (fun p : Nat×Columns×Point=>(Z p).length) (fun p=>capacity (Z p).length) :=
    (((PolyBounded.const 8).mul n).add (.const 10)).add (n.mul (((PolyBounded.const 2).mul n).add (.const 1)))
  have walk := iterateWith (par:=Prod.fst) (step:=advance) cap fuel start advance_poly size
    (fun p i hi=>storage_bound p.1 p.2.1 p.2.2 i hi)
  exact (listReverse N).comp walk.snd'.snd'

attribute [local irreducible] points hits runBacktrack in
theorem witness_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask×Bool=>witness p.1 p.2.1 p.2.2.1 p.2.2.2) Y (encOption M) := by
  let s := snd U (encPair T (encPair M B))
  let data := points_poly.comp ((fst U (encPair T (encPair M B))).prod (s.fst'.prod s.snd'.fst'))
  let ctx := (fst Y P).snd'
  let test := hits_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (ctx.snd'.snd'.prod (snd Y P))))
  let found := findWithInput (test:=fun (p : Nat×TallyRow×Mask×Bool) z=>hits p.2.1 p.2.2.1 p.2.2.2 z) data test
  let m := ctx.snd'.fst'
  let cap := budget_poly.comp ((fst Y P).fst'.prod m)
  let cs := JointReach.align_poly.comp (ctx.fst'.fst'.prod (unit_vector_poly.comp m))
  let read := run_backtrack_poly.comp (cap.prod (cs.prod (snd Y P)))
  apply (optionMapWithInput (f:=fun (p : Nat×TallyRow×Mask×Bool) z=>runBacktrack (budget p.1 p.2.2.1)
    (JointReach.align p.2.1.1 (unitVector p.2.2.1)) z) found read).of_enc_eq
  intro p
  unfold witness
  simp [run_eq,Function.comp_apply]

#print axioms unit_vector_poly
#print axioms possible_poly
#print axioms advance_poly
#print axioms storage_bound
#print axioms run_backtrack_poly
#print axioms witness_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineObservation

