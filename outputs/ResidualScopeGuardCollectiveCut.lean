import ResidualScopeGuardMiddleCutBarrier
import ResidualCommonPivotNative

/-! Project selected middle guards through the full binary frame. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Collective

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open ComputableInPolyTime
open GuardAnchorChain (Lit)
open GuardManyChains (original first last block carry)

def selected (f : CNF Nat) (keep : Nat → Bool) : CNF Nat :=
  (f.zipIdx.filter fun p => keep p.2).map Prod.fst

def rows (p : Clause Nat × Nat) (keep : Nat → Bool) : CNF Nat :=
  if keep p.2 then block p else (block p).filter GuardFactor.short

def relaxed (f : CNF Nat) (keep : Nat → Bool) : CNF Nat :=
  f.zipIdx.flatMap fun p => rows p keep

theorem frame_subset (f : CNF Nat) (keep : Nat → Bool) :
    GuardFactor.frame (GuardManyChains.encode f).1 ⊆ relaxed f keep := by
  intro r hr
  obtain ⟨emitted,short⟩ := List.mem_filter.mp hr
  obtain ⟨p,source,output⟩ := List.mem_flatMap.mp emitted
  refine List.mem_flatMap.mpr ⟨p,source,?_⟩
  cases h : keep p.2 with
  | false => simpa [rows,h] using List.mem_filter.mpr ⟨output,short⟩
  | true => simpa [rows,h] using output

private theorem triple {r : Clause Nat} (h : r.length = 3) :
    ∃ x y z : Lit, r = [x,y,z] := by
  rcases r with _ | ⟨x,_ | ⟨y,_ | ⟨z,_ | ⟨w,t⟩⟩⟩⟩ <;> simp at h
  exact ⟨x,y,z,rfl⟩

private def liftAssignment (f : CNF Nat) (keep : Nat → Bool) (a : Nat → Bool) (v : Nat) : Bool :=
  let i := v / 3
  let r := f.getD i []
  if v % 3 = 0 then a i else
  if !keep i then decide (v % 3 = 2) else
  if v % 3 = 1 then (GuardManyChains.head r).eval a else
    (GuardManyChains.head r).eval a || (GuardManyChains.middle r).eval a

private theorem lift_original (f : CNF Nat) (keep : Nat → Bool) (a : Nat → Bool) :
    GuardManyChains.restrict (liftAssignment f keep a) = a := by
  funext v
  have q : original v / 3 = v := by unfold original; omega
  have k : original v % 3 = 0 := by unfold original; omega
  simp [GuardManyChains.restrict,liftAssignment,q,k]

private theorem lift_phases {f : CNF Nat} {r : Clause Nat} {i : Nat} (atRow : (r,i) ∈ f.zipIdx)
    (keep : Nat → Bool) (a : Nat → Bool) :
    liftAssignment f keep a (first i) = (keep i && (GuardManyChains.head r).eval a) ∧
    liftAssignment f keep a (last i) = (!keep i || ((GuardManyChains.head r).eval a || (GuardManyChains.middle r).eval a)) := by
  have found : f[i]?.getD [] = r := by
    rw [List.mem_zipIdx_iff_getElem?.mp atRow]
    rfl
  have fq : first i / 3 = i := by unfold first; omega
  have fk : first i % 3 = 1 := by unfold first; omega
  have lq : last i / 3 = i := by unfold last; omega
  have lk : last i % 3 = 2 := by unfold last; omega
  cases h : keep i <;> simp [liftAssignment,fq,fk,lq,lk,h,found]

private theorem shortBlock {r : Clause Nat} {i : Nat} {a : Nat → Bool}
    (middle : a (first i) = false ∧ a (last i) = true) :
    CNF.eval a ((block (r,i)).filter GuardFactor.short) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro c used
  obtain ⟨found,short⟩ := List.mem_filter.mp used
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl | rfl | rfl | rfl <;>
    simp [GuardManyChains.link,Clause.eval_cons,Clause.eval_nil,Literal.eval,middle.1,middle.2,GuardFactor.short] at short ⊢

private theorem block_has_row {x y z : Lit} {i : Nat} {a : Nat → Bool}
    (model : (block ([x,y,z],i)).eval a = true) :
    Clause.eval (GuardManyChains.restrict a) [x,y,z] = true := by
  rw [GuardManyChains.block_exact] at model
  cases h : a (first i) <;> cases k : a (last i) <;>
    simp [h,k,Clause.eval_cons,Clause.eval_nil] at model ⊢ <;> simp [model]

private theorem restrict_model {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3)
    {keep : Nat → Bool} {b : Nat → Bool} (model : (relaxed f keep).eval b = true) :
    (selected f keep).eval (GuardManyChains.restrict b) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r hr
  obtain ⟨⟨c,i⟩,seen,rfl⟩ := List.mem_map.mp hr
  obtain ⟨found,on⟩ := List.mem_filter.mp seen
  obtain ⟨x,y,z,rfl⟩ := triple (shape c (List.fst_mem_of_mem_zipIdx found))
  apply block_has_row (i := i)
  simpa [rows,on] using (CNF.eval_flatMap_eq_true_iff ..).mp model _ found

theorem selected_projection {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3)
    (keep : Nat → Bool) (a : Nat → Bool) :
    (selected f keep).eval a = true ↔
      ∃ b, (relaxed f keep).eval b = true ∧ GuardManyChains.restrict b = a ∧
        ∀ r i, (r,i) ∈ f.zipIdx → keep i = false → b (first i) = false ∧ b (last i) = true := by
  constructor
  · intro model
    let b := liftAssignment f keep a
    refine ⟨b,(CNF.eval_flatMap_eq_true_iff ..).mpr ?_,lift_original f keep a,?_⟩
    · rintro ⟨r,i⟩ found
      have phase := lift_phases found keep a
      cases h : keep i with
      | false =>
        simpa [rows,h] using (shortBlock (r := r) (by simpa [h,b] using phase))
      | true =>
        have seen : r ∈ selected f keep := List.mem_map.mpr ⟨(r,i),List.mem_filter.mpr ⟨found,h⟩,rfl⟩
        have sat := (CNF.eval_eq_true_iff ..).mp model r seen
        obtain ⟨x,y,z,rfl⟩ := triple (shape r (List.fst_mem_of_mem_zipIdx found))
        dsimp only [b]
        rw [rows,ite_eq_left h,GuardManyChains.block_exact,phase.1,phase.2,lift_original]
        simp only [h,Bool.true_and,Bool.not_true,Bool.false_or,GuardManyChains.head,GuardManyChains.middle,
          List.getD_cons_zero,List.getD_cons_succ]
        cases hx : x.eval a <;> cases hy : y.eval a <;>
          simp [Clause.eval_cons,Clause.eval_nil,hx,hy] at sat ⊢
        exact sat
    · intro r i found off
      simpa [off,b] using lift_phases found keep a
  · rintro ⟨b,model,rfl,_⟩
    exact restrict_model shape model

theorem middle_countermodel {f : CNF Nat} (shape : ∀ r ∈ f, r.length = 3)
    {x y z : Lit} {i : Nat} (target : ([x,y,z],i) ∈ f.zipIdx)
    {keep : Nat → Bool} (on : keep i = true) :
    (∃ b, (relaxed f keep).eval b = true ∧ b (first i) = false ∧ b (last i) = true ∧
      x.eval (GuardManyChains.restrict b) = false ∧ z.eval (GuardManyChains.restrict b) = false) ↔
    ∃ a, (selected f keep).eval a = true ∧ x.eval a = false ∧ z.eval a = false := by
  constructor
  · rintro ⟨b,model,_,_,xOff,zOff⟩
    exact ⟨GuardManyChains.restrict b,restrict_model shape model,xOff,zOff⟩
  · rintro ⟨a,model,xOff,zOff⟩
    obtain ⟨b,valid,projection,_⟩ := (selected_projection shape keep a).mp model
    have guard : (block ([x,y,z],i)).eval b = true := by
      simpa [rows,on] using (CNF.eval_flatMap_eq_true_iff ..).mp valid _ target
    rw [GuardManyChains.block_exact,projection] at guard
    refine ⟨b,valid,?_,?_,by simpa only [projection],by simpa only [projection]⟩
    · cases h : b (first i) <;> cases k : b (last i) <;> simp_all
    · cases h : b (first i) <;> cases k : b (last i) <;> simp_all

def CommonMiddle (f : CNF Nat) (v : Nat) : Prop :=
  ∀ r ∈ f, (GuardManyChains.middle r).1 = v

theorem common_middle_pending {f : CNF Nat} {v : Nat} (shared : CommonMiddle f v) :
    CommonPivot.common (LocalBinary.start (GuardManyChains.encode f).1).2 (original v) = true := by
  apply (CommonPivot.common_iff ..).mpr
  intro r used
  obtain ⟨emitted,wide⟩ := List.mem_filter.mp used
  obtain ⟨⟨c,i⟩,source,output⟩ := List.mem_flatMap.mp emitted
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at output
  rcases output with rfl | rfl | rfl | rfl
  · simp [LocalBinary.isBinary,GuardManyChains.link] at wide
  · simp [LocalBinary.isBinary] at wide
  · exact ⟨carry (GuardManyChains.middle c),by simp,congrArg original (shared c (List.fst_mem_of_mem_zipIdx source))⟩
  · simp [LocalBinary.isBinary] at wide

theorem common_middle_decides {f : CNF Nat} {v : Nat} (shape : ∀ r ∈ f, r.length = 3)
    (nonempty : f ≠ []) (shared : CommonMiddle f v) :
    ∃ b, CommonPivot.tryCommon (GuardManyChains.encode f).1 = some b ∧ (b = true ↔ f.Satisfiable) := by
  let encoded := (GuardManyChains.encode f).1
  let q := LocalBinary.start encoded
  have width := (GuardManyChains.encode_shape shape).width
  have ready : BatchBinary.shape q = true := by
    apply (BatchBinary.shape_iff q).mpr
    constructor
    · exact fun r hr => of_decide_eq_true (List.mem_filter.mp hr).2
    · intro r hr
      obtain ⟨used,small⟩ := List.mem_filter.mp hr
      have more : ¬ r.length ≤ 2 := by simpa [LocalBinary.isBinary] using small
      have atMost := width r used
      omega
  have pending : q.2 ≠ [] := by
    obtain ⟨r,rest,rfl⟩ := List.exists_cons_of_ne_nil nonempty
    have used : (r,0) ∈ (r :: rest).zipIdx := by simp [List.zipIdx_cons]
    have ternary : [(first 0,true),(last 0,false),carry (GuardManyChains.middle r)] ∈ q.2 :=
      List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨(r,0),used,by simp [block]⟩,rfl⟩
    intro empty
    simp [empty] at ternary
  obtain ⟨r,rest,pendingRows⟩ := List.exists_cons_of_ne_nil pending
  have found : (CommonPivot.find q.2).isSome = true := by
    rw [pendingRows]
    apply CommonPivot.find_exists (v := original v)
    simpa only [← pendingRows] using common_middle_pending shared
  cases picked : CommonPivot.find q.2 with
  | none => simp [picked] at found
  | some l =>
    have answer : CommonPivot.tryCommon encoded = some (CommonPivot.solveAt q l.1) := by
      change CommonPivot.tryPivot q = _
      simp [CommonPivot.tryPivot,ready,picked]
    refine ⟨_,answer,(CommonPivot.tryCommon_sound answer).trans ?_⟩
    change ((∀ r ∈ encoded, r.length ≤ 3) ∧ encoded.Satisfiable) ↔ f.Satisfiable
    rw [and_iff_right width,GuardManyChains.encode_satisfiable shape]

theorem common_middle_poly : ComputableInPolyTime CommonPivot.tryCommon encCNF (encOption encBool) :=
  CommonPivot.tryCommon_poly

def phaseSolve (f : CNF Nat) (v : Nat) (b : Bool) : Bool :=
  let q := LocalBinary.start f
  TwoSAT.solve (q.1 ++ CommonPivot.branch q.2 v b)

theorem phaseSolve_exact {f : CNF Nat} {v : Nat} (width : ∀ r ∈ f, r.length ≤ 3)
    (shared : CommonPivot.common (LocalBinary.start f).2 v = true) (b : Bool) :
    phaseSolve f v b = true ↔ ∃ a : Nat → Bool, a v = b ∧ f.eval a = true := by
  let q := LocalBinary.start f
  have headWidth : LocalBinary.Binary q.1 := fun _ hr => of_decide_eq_true (List.mem_filter.mp hr).2
  have tailWidth : ∀ r ∈ q.2, r.length ≤ 3 := fun r hr => width r (List.mem_filter.mp hr).1
  have binary : ∀ r ∈ q.1 ++ CommonPivot.branch q.2 v b, (r : Clause Nat).length ≤ 2 :=
    fun r hr => (List.mem_append.mp hr).elim (headWidth r) (CommonPivot.branch_binary shared tailWidth b r)
  change TwoSAT.solve (q.1 ++ CommonPivot.branch q.2 v b) = true ↔ _
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right binary]
  apply exists_congr
  intro a
  have joined := Bool.eq_iff_iff.mp (LocalBinary.start_eval f a)
  rw [← joined]
  simp only [LocalBinary.output,CNF.eval_append,Bool.and_eq_true,CommonPivot.branch_eval]
  exact ⟨fun ⟨base,pin,tail⟩ => ⟨pin,base,tail⟩,fun ⟨pin,base,tail⟩ => ⟨base,pin,tail⟩⟩

theorem phaseSolve_poly (b : Bool) : ComputableInPolyTime
    (fun p : CNF Nat × Nat => phaseSolve p.1 p.2 b) (encPair encCNF encNat) encBool := by
  have started := LocalBinary.start_poly.comp (fst encCNF encNat)
  have branch := (CommonPivot.branch_poly b).comp (started.snd'.prod (snd encCNF encNat))
  have query : ComputableInPolyTime
      (fun p : CNF Nat × Nat => (LocalBinary.start p.1).1 ++
        CommonPivot.branch (LocalBinary.start p.1).2 p.2 b) (encPair encCNF encNat) encCNF := by
    change ComputableInPolyTime _ _ (encList BatchBinary.encRow)
    exact listAppend' started.fst' branch
  exact TwoSAT.computableInPolyTime_solve.comp query

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.Collective
