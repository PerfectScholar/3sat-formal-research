import ResidualColourNeighbourhoodBoundaryNAELowOccurrenceNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

abbrev WeightedRow := Row×Int
abbrev WeightedFormula := List WeightedRow

def penalty (w : Int) (r : Row) (a : Nat→Bool) : Int :=
  if r.eval a && r.eval (fun v=> !(a v)) then 0 else w

def cost (f : WeightedFormula) (a : Nat→Bool) : Int :=
  (f.map (fun r=>penalty r.2 r.1 a)).sum

theorem penalty_of_mix {r : Row} {a : Nat→Bool} (w : Int) (mix : Mix a r) :
    penalty w r a=0 := by
  obtain ⟨pos,neg⟩ := mix
  simp [penalty,pos,neg]

theorem penalty_of_not_mix {r : Row} {a : Nat→Bool} (w : Int) (no : ¬Mix a r) :
    penalty w r a=w := by
  have h : ¬(r.eval a && r.eval (fun v=> !(a v)))=true := by
    simpa [Mix,Bool.and_eq_true_iff] using no
  simp [penalty,h]

theorem penalty_nonnegative {w : Int} (nn : 0≤w) (r : Row) (a : Nat→Bool) :
    0≤penalty w r a := by
  by_cases mixed : Mix a r
  · rw [penalty_of_mix w mixed]
  · rw [penalty_of_not_mix w mixed]; exact nn

def fuseWeighted (v : Nat) (r s : WeightedRow) : WeightedRow :=
  (fused v r.1 s.1,min r.2 s.2)

theorem weighted_single_free {r : WeightedRow} {v : Nat} (shape : (r.1.map Prod.fst).Nodup)
    (hit : carries v r.1=true) (wide : 2≤r.1.length) (a : Nat→Bool) :
    ∃ b,penalty r.2 r.1 (assignAt a v b)=0 := by
  obtain ⟨b,mix⟩ := single_row_free shape hit wide a
  exact ⟨b,penalty_of_mix r.2 mix⟩

theorem weighted_fusion_lower {r s : WeightedRow} {v : Nat} (rshape : (r.1.map Prod.fst).Nodup)
    (sshape : (s.1.map Prod.fst).Nodup) (rhit : carries v r.1=true) (shit : carries v s.1=true)
    (rwide : 2 ≤ r.1.length) (swide : 2 ≤ s.1.length) (rn : 0 ≤ r.2) (sn : 0 ≤ s.2)
    (a : Nat→Bool) (b : Bool) :
    penalty (fuseWeighted v r s).2 (fuseWeighted v r s).1 a ≤
      penalty r.2 r.1 (assignAt a v b)+penalty s.2 s.1 (assignAt a v b) := by
  let c := assignAt a v b
  have lowR := penalty_nonnegative rn r.1 c
  have lowS := penalty_nonnegative sn s.1 c
  by_cases mix : Mix a (fused v r.1 s.1)
  · rw [fuseWeighted,penalty_of_mix _ mix]
    change 0 ≤ penalty r.2 r.1 c+penalty s.2 s.1 c
    omega
  · rw [fuseWeighted,penalty_of_not_mix _ mix]
    change min r.2 s.2 ≤ penalty r.2 r.1 c+penalty s.2 s.1 c
    by_cases rm : Mix c r.1
    · have sm : ¬Mix c s.1 := fun works=>mix ((two_rows_fuse rshape sshape rhit shit rwide swide a).mp ⟨b,rm,works⟩)
      rw [penalty_of_mix _ rm,penalty_of_not_mix _ sm,zero_add]
      exact min_le_right ..
    · rw [penalty_of_not_mix _ rm]
      have low := min_le_left r.2 s.2
      omega

theorem weighted_fusion_attained {r s : WeightedRow} {v : Nat}
    (rshape : (r.1.map Prod.fst).Nodup) (sshape : (s.1.map Prod.fst).Nodup)
    (rhit : carries v r.1=true) (shit : carries v s.1=true) (rwide : 2 ≤ r.1.length) (swide : 2 ≤ s.1.length)
    (a : Nat→Bool) :
    ∃ b,penalty r.2 r.1 (assignAt a v b)+penalty s.2 s.1 (assignAt a v b)=
      penalty (fuseWeighted v r s).2 (fuseWeighted v r s).1 a := by
  by_cases mix : Mix a (fused v r.1 s.1)
  · obtain ⟨b,rm,sm⟩ := (two_rows_fuse rshape sshape rhit shit rwide swide a).mpr mix
    exact ⟨b,by rw [penalty_of_mix _ rm,penalty_of_mix _ sm,fuseWeighted,penalty_of_mix _ mix]; rfl⟩
  · by_cases order : r.2 ≤ s.2
    · obtain ⟨b,sm⟩ := single_row_free sshape shit swide a
      have rm : ¬Mix (assignAt a v b) r.1 := fun yes=>mix
        ((two_rows_fuse rshape sshape rhit shit rwide swide a).mp ⟨b,yes,sm⟩)
      refine ⟨b,?_⟩
      rw [penalty_of_mix _ sm,penalty_of_not_mix _ rm,fuseWeighted,penalty_of_not_mix _ mix]
      simp [min_eq_left order]
    · obtain ⟨b,rm⟩ := single_row_free rshape rhit rwide a
      have sm : ¬Mix (assignAt a v b) s.1 := fun yes=>mix
        ((two_rows_fuse rshape sshape rhit shit rwide swide a).mp ⟨b,rm,yes⟩)
      refine ⟨b,?_⟩
      rw [penalty_of_mix _ rm,penalty_of_not_mix _ sm,fuseWeighted,penalty_of_not_mix _ mix]
      simp [min_eq_right (le_of_not_ge order)]

def cleanWeighted (r : WeightedRow) : WeightedFormula :=
  (clean r.1).map fun row=>(row,r.2)

theorem clean_weighted_cost (r : WeightedRow) (a : Nat→Bool) :
    cost (cleanWeighted r) a=penalty r.2 r.1 a := by
  have eq := clean_exact a r.1
  cases h : tautology r.1 with
  | true =>
    have mixed : Mix a r.1 := eq.mp (by simp [clean,h,CNF.evalNAE,CNF.eval_nil])
    simp [cost,cleanWeighted,clean,h,penalty_of_mix r.2 mixed]
  | false =>
    have mixed : Mix a r.1.dedup↔Mix a r.1 := by
      have e := eq
      rw [clean,h] at e
      simpa [models_iff] using e
    by_cases yes : Mix a r.1
    · have m := mixed.mpr yes
      simp [cost,cleanWeighted,clean,h,penalty_of_mix r.2 m,penalty_of_mix r.2 yes]
    · have m := fun y=>yes (mixed.mp y)
      simp [cost,cleanWeighted,clean,h,penalty_of_not_mix r.2 m,penalty_of_not_mix r.2 yes]

def FeasibleAt (f : WeightedFormula) (t : Int) : Prop := ∃ a : Nat→Bool,cost f a≤t

private theorem clause_eval_agree (r : Row) (a c : Nat→Bool)
    (agree : ∀ l∈r,c l.1=a l.1) : r.eval c=r.eval a := by
  induction r with
  | nil => rfl
  | cons l rs ih =>
    have eq : l.eval c=l.eval a := by simp [Literal.eval,agree l List.mem_cons_self]
    rw [Clause.eval_cons,Clause.eval_cons,eq,ih (fun q hq=>agree q (List.mem_cons_of_mem _ hq))]

theorem weighted_penalty_assign_outside (r : WeightedRow) (a : Nat→Bool) (v : Nat) (b : Bool)
    (off : carries v r.1=false) : penalty r.2 r.1 (assignAt a v b)=penalty r.2 r.1 a := by
  have agree : ∀ l∈r.1,assignAt a v b l.1=a l.1 := by
    intro l lm
    have ne : l.1≠v := fun eq=>Bool.false_ne_true (off.symm.trans (carries_exact.mpr ⟨l,lm,eq⟩))
    simp [assignAt,ne]
  have pos := clause_eval_agree r.1 a (assignAt a v b) agree
  have neg := clause_eval_agree r.1 (fun x=> !(a x)) (fun x=> !(assignAt a v b x))
    (fun l lm=>congrArg (!·) (agree l lm))
  simp [penalty,pos,neg]

theorem weighted_cost_assign_outside (f : WeightedFormula) (a : Nat→Bool) (v : Nat) (b : Bool)
    (off : ∀ r∈f,carries v r.1=false) : cost f (assignAt a v b)=cost f a := by
  unfold cost
  congr 1
  apply List.map_congr_left
  intro r rm
  exact weighted_penalty_assign_outside r a v b (off r rm)

theorem weighted_cost_append (f g : WeightedFormula) (a : Nat→Bool) :
    cost (f++g) a=cost f a+cost g a := by simp [cost]

theorem weighted_fusion_context_exact (r s : WeightedRow) (f : WeightedFormula) (v : Nat) (t : Int)
    (rshape : (r.1.map Prod.fst).Nodup) (sshape : (s.1.map Prod.fst).Nodup)
    (rhit : carries v r.1=true) (shit : carries v s.1=true)
    (rwide : 2 ≤ r.1.length) (swide : 2 ≤ s.1.length) (rn : 0≤r.2) (sn : 0 ≤ s.2)
    (off : ∀ q∈f,carries v q.1=false) :
    FeasibleAt (r::s::f) t↔FeasibleAt (cleanWeighted (fuseWeighted v r s)++f) t := by
  constructor
  · rintro ⟨a,paid⟩
    have same : assignAt a v (a v)=a := by
      funext u
      by_cases h : u=v <;> simp [assignAt,h]
    have low := weighted_fusion_lower rshape sshape rhit shit rwide swide rn sn a (a v)
    rw [same] at low
    refine ⟨a,?_⟩
    rw [weighted_cost_append,clean_weighted_cost]
    change penalty r.2 r.1 a+(penalty s.2 s.1 a+cost f a)≤t at paid
    omega
  · rintro ⟨a,paid⟩
    obtain ⟨b,read⟩ := weighted_fusion_attained rshape sshape rhit shit rwide swide a
    have same := weighted_cost_assign_outside f a v b off
    rw [weighted_cost_append,clean_weighted_cost] at paid
    refine ⟨assignAt a v b,?_⟩
    change penalty r.2 r.1 (assignAt a v b)+(penalty s.2 s.1 (assignAt a v b)+cost f (assignAt a v b))≤t
    rw [same]
    omega

theorem weighted_single_context_exact (r : WeightedRow) (f : WeightedFormula) (v : Nat) (t : Int)
    (shape : (r.1.map Prod.fst).Nodup) (hit : carries v r.1=true) (wide : 2≤r.1.length)
    (nn : 0≤r.2) (off : ∀ q∈f,carries v q.1=false) :
    FeasibleAt (r::f) t↔FeasibleAt f t := by
  constructor
  · rintro ⟨a,paid⟩
    have lower := penalty_nonnegative nn r.1 a
    change penalty r.2 r.1 a+cost f a≤t at paid
    exact ⟨a,by omega⟩
  · rintro ⟨a,paid⟩
    obtain ⟨b,free⟩ := weighted_single_free shape hit wide a
    refine ⟨assignAt a v b,?_⟩
    change penalty r.2 r.1 (assignAt a v b)+cost f (assignAt a v b)≤t
    rw [free,weighted_cost_assign_outside f a v b off,zero_add]
    exact paid

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev L := encClause N
private abbrev W := encPair L I
private abbrev Ws := encList W

theorem fuse_weighted_poly :
    ComputableInPolyTime (fun p : Nat×(WeightedRow×WeightedRow)=>fuseWeighted p.1 p.2.1 p.2.2)
      (encPair N (encPair W W)) W := by
  let x := fst N (encPair W W)
  let rows := snd N (encPair W W)
  let r := rows.fst'
  let s := rows.snd'
  let row := fused_poly.comp (x.prod (r.fst'.prod s.fst'))
  let weight := (intBin_le' r.snd' s.snd').ite r.snd' s.snd'
  refine (row.prod weight).of_enc_eq ?_
  intro p
  by_cases h : p.2.1.2≤p.2.2.2
  · simp [fuseWeighted,Function.comp_apply,h]
  · simp [fuseWeighted,Function.comp_apply,h,le_of_not_ge]

theorem clean_weighted_poly : ComputableInPolyTime cleanWeighted W Ws := by
  let rows := clean_poly.comp (fst L I)
  let emit := (snd W L).prod (fst W L).snd'
  exact mapWithInput (f:=fun (r : WeightedRow) row=>(row,r.2)) rows emit

def binaryCycleFirst : WeightedRow := ([(0,true),(1,true)],1)
def binaryCycleSecond : WeightedRow := ([(0,true),(2,true)],2)
def binaryCycleThird : WeightedRow := ([(1,true),(2,true)],3)

theorem binary_cycle_weighted_fusion :
    fuseWeighted 0 binaryCycleFirst binaryCycleSecond=([(1,true),(2,false)],1) ∧
      cleanWeighted (fuseWeighted 1 (fuseWeighted 0 binaryCycleFirst binaryCycleSecond) binaryCycleThird)
        =[([(2,false)],1)] := by decide +kernel

theorem binary_cycle_exact_weighted_min (t : Int) :
    FeasibleAt [binaryCycleFirst,binaryCycleSecond,binaryCycleThird] t↔1≤t := by
  let q := fuseWeighted 0 binaryCycleFirst binaryCycleSecond
  have first := weighted_fusion_context_exact binaryCycleFirst binaryCycleSecond [binaryCycleThird] 0 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro r mem; rcases List.mem_singleton.mp mem with rfl; decide +kernel)
  have cleaned : cleanWeighted (fuseWeighted 0 binaryCycleFirst binaryCycleSecond)=[q] := by decide +kernel
  rw [cleaned] at first
  have next := weighted_fusion_context_exact q binaryCycleThird [] 1 t
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by intro r mem; simp at mem)
  have final : cleanWeighted (fuseWeighted 1 q binaryCycleThird)=[([(2,false)],1)] :=
    binary_cycle_weighted_fusion.2
  rw [final] at next
  have constant (a : Nat→Bool) : cost [([(2,false)],1)] a=1 := by
    cases h : a 2 <;> simp [cost,penalty,Clause.eval_cons,Clause.eval_nil,Literal.eval,h]
  constructor
  · intro yes
    obtain ⟨a,paid⟩ := next.mp (first.mp yes)
    simpa [constant a] using paid
  · intro paid
    apply first.mpr
    apply next.mpr
    exact ⟨fun _=>false,by
      change cost [([(2,false)],1)] (fun _=>false)≤t
      rw [constant]
      exact paid⟩

#print axioms weighted_single_free
#print axioms weighted_fusion_lower
#print axioms weighted_fusion_attained
#print axioms clean_weighted_cost
#print axioms weighted_fusion_context_exact
#print axioms weighted_single_context_exact
#print axioms fuse_weighted_poly
#print axioms clean_weighted_poly
#print axioms binary_cycle_weighted_fusion
#print axioms binary_cycle_exact_weighted_min

end CanonicalResidual.NAE.LowOccurrence.Weighted

