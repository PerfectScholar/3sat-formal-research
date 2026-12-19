import ResidualPairCoveredErase

/-! Exact relative erasure for the fixed pair (0,1), with a satisfiable guarded reduction. -/
namespace CanonicalResidual.PairEraseSemantic

open Cslib.Logic.PL
open PairProjection (localRows outsideRows phase touches)

abbrev pair : Nat × Nat := (0,1)

def CanErase (f : CNF Nat) : Prop :=
  ∀ a : Nat → Bool, (outsideRows (f,pair)).eval a = true →
    ∃ x y : Bool, (phase (f,pair) x y).eval a = true

theorem canErase_iff_projection (f : CNF Nat) :
    CanErase f ↔ ∀ a : Nat → Bool, (outsideRows (f,pair)).eval a = true ↔
      ∃ b : Nat → Bool, (∀ v, v ≠ 0 → v ≠ 1 → b v = a v) ∧ f.eval b = true := by
  simp only [← PairProjection.project_exact (f,pair),PairProjection.project,CNF.eval_append,
    Bool.and_eq_true,PairProjection.localProjection_eval,iff_self_and,CanErase]

theorem covered_canErase {f : CNF Nat} (ready : PairCoveredErase.safe (f,pair) = true) : CanErase f :=
  (canErase_iff_projection f).mpr (PairCoveredErase.outside_exact ready)

def localBlock : CNF Nat :=
  [[(0,false),(1,false),(2,true)],[(0,false),(1,true),(2,true)],
   [(0,true),(1,false),(2,true)],[(0,true),(1,true),(2,true)]]

def home (v : Nat) : Nat := 2*v+4
def wire (i : Nat) : Nat := 2*i+3
def lift (l : Literal Nat) : Literal Nat := (home l.1,l.2)
def read (r : Clause Nat) (j : Nat) : Literal Nat := r.getD j (0,false)

def pack (p : Clause Nat × Nat) : CNF Nat :=
  [[(2,true),lift (read p.1 0),(wire p.2,true)],
   [(wire p.2,false),lift (read p.1 1),lift (read p.1 2)]]

def guarded (f : CNF Nat) : CNF Nat := f.zipIdx.flatMap pack
def raw (f : CNF Nat) : CNF Nat := localBlock ++ guarded f

theorem local_eval (a : Nat → Bool) : localBlock.eval a = a 2 := by
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;>
    simp [localBlock,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,h₀,h₁,h₂]

private theorem local_touches {r : Clause Nat} (hr : r ∈ localBlock) : touches pair r = true := by
  simp only [localBlock,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> rfl

private theorem pack_avoids (q : Clause Nat × Nat) {r : Clause Nat} (hr : r ∈ pack q) :
    touches pair r = false := by
  have h (v : Nat) : (home v == 0) = false ∧ (home v == 1) = false := by
    simp only [beq_eq_false_iff_ne,home]
    omega
  have w : (wire q.2 == 0) = false ∧ (wire q.2 == 1) = false := by
    simp only [beq_eq_false_iff_ne,wire]
    omega
  simp only [pack,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl <;>
    simp [touches,lift,(h _).1,(h _).2,w.1,w.2]

private theorem guarded_avoids {f : CNF Nat} {r : Clause Nat} (hr : r ∈ guarded f) :
    touches pair r = false := by
  obtain ⟨p,_,hp⟩ := List.mem_flatMap.mp hr
  exact pack_avoids p hp

theorem localRows_raw (f : CNF Nat) : localRows (raw f,pair) = localBlock := by
  have keep := List.filter_eq_self.mpr (fun _ => @local_touches _)
  have drop : (guarded f).filter (touches pair) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ h => by simp [guarded_avoids h])
  simpa only [localRows,raw,List.filter_append,drop,List.append_nil] using keep

theorem outsideRows_raw (f : CNF Nat) : outsideRows (raw f,pair) = guarded f := by
  have keep : (guarded f).filter (fun r => !touches pair r) = guarded f :=
    List.filter_eq_self.mpr (fun _ h => by simp [guarded_avoids h])
  have drop : localBlock.filter (fun r => !touches pair r) = [] :=
    List.filter_eq_nil_iff.mpr (fun _ h => by simp [local_touches h])
  simp [outsideRows,raw,List.filter_append,keep,drop]

theorem phase_raw (f : CNF Nat) (x y : Bool) : phase (raw f,pair) x y = [[(2,true)]] := by
  rw [phase,localRows_raw]
  cases x <;> cases y <;> rfl

private theorem pack_eval (a : Nat → Bool) (r : Clause Nat) (i : Nat) :
    (pack (r,i)).eval a =
      ((a 2 || (lift (read r 0)).eval a || a (wire i)) &&
        (!a (wire i) || (lift (read r 1)).eval a || (lift (read r 2)).eval a)) := by
  cases hz : a 2 <;> cases hw : a (wire i) <;>
    simp [pack,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,hz,hw]

private theorem lift_eval (b : Nat → Bool) (l : Literal Nat) :
    (lift l).eval b = l.eval (b ∘ home) := rfl

private theorem guarded_eval_iff (f : CNF Nat) (b : Nat → Bool) :
    (guarded f).eval b = true ↔ ∀ r i, (r,i) ∈ f.zipIdx → (pack (r,i)).eval b = true := by
  simp only [guarded,CNF.eval_eq_true_iff,List.mem_flatMap]
  constructor
  · intro h r i used c hc
    exact h c ⟨(r,i),used,hc⟩
  · intro h c hc
    obtain ⟨⟨r,i⟩,used,here⟩ := hc
    exact h r i used c here

private theorem witness_at_zero {f : CNF Nat} (well : f.IsExactThreeDistinct) (b : Nat → Bool)
    (off : b 2 = false) (model : (guarded f).eval b = true) : f.eval (b ∘ home) = true := by
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  obtain ⟨i,atIndex⟩ := List.mem_iff_getElem?.mp used
  have rows := (guarded_eval_iff f b).mp model r i (List.mk_mem_zipIdx_iff_getElem?.mpr atIndex)
  obtain ⟨l,m,n,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (well r used)
  simp only [pack_eval,lift_eval,read,off,Bool.false_or,Bool.and_eq_true] at rows
  simp only [Clause.eval_cons,Clause.eval_nil,Bool.or_false,Bool.or_eq_true]
  cases h : b (wire i) <;> simp [h] at rows
  · exact Or.inl (by simpa [Literal.eval] using rows)
  · exact Or.inr (by simpa [Literal.eval] using rows)

private def extend (f : CNF Nat) (a : Nat → Bool) (v : Nat) : Bool :=
  if v = 2 then false else
    if v % 2 = 0 then a ((v-4)/2)
    else !(read (f.getD ((v-3)/2) []) 0).eval a

private theorem extend_home (f : CNF Nat) (a : Nat → Bool) : extend f a ∘ home = a := by
  funext v
  change extend f a (home v) = a v
  unfold extend
  rw [ite_eq_right (by unfold home; omega),ite_eq_left (by unfold home; omega)]
  congr 1
  unfold home
  omega

private theorem extend_wire (f : CNF Nat) (a : Nat → Bool) {r : Clause Nat} {i : Nat}
    (used : (r,i) ∈ f.zipIdx) : extend f a (wire i) = !(read r 0).eval a := by
  unfold extend
  rw [ite_eq_right (by unfold wire; omega),ite_eq_right (by unfold wire; omega)]
  have index : (wire i-3)/2 = i := by unfold wire; omega
  simp only [index,List.getD_eq_getElem?_getD,List.mk_mem_zipIdx_iff_getElem?.mp used,Option.getD_some]

theorem guarded_at_zero {f : CNF Nat} (well : f.IsExactThreeDistinct) (a : Nat → Bool) :
    (∃ b, b 2 = false ∧ b ∘ home = a ∧ (guarded f).eval b = true) ↔ f.eval a = true := by
  constructor
  · rintro ⟨b,off,rfl,model⟩
    exact witness_at_zero well b off model
  · intro model
    refine ⟨extend f a,by simp [extend],extend_home f a,(guarded_eval_iff f _).mpr ?_⟩
    intro r i used
    have sat := (CNF.eval_eq_true_iff ..).mp model r (List.fst_mem_of_mem_zipIdx used)
    obtain ⟨l,m,n,rfl,_,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (well r (List.fst_mem_of_mem_zipIdx used))
    rw [pack_eval,lift_eval,lift_eval,lift_eval,extend_home,extend_wire f a used]
    have off : extend f a 2 = false := rfl
    simp only [off,Bool.false_or,Bool.not_not,read,List.getD_eq_getElem?_getD] at *
    change ((l.eval a || !l.eval a) && (l.eval a || m.eval a || n.eval a)) = true
    cases h : l.eval a
    · simpa [Clause.eval_cons,Clause.eval_nil,h,Bool.or_assoc] using sat
    · simp

theorem guarded_sat_when_on (f : CNF Nat) :
    (guarded f).eval (fun v => v == 2) = true := by
  apply (guarded_eval_iff f _).mpr
  intro r i _
  have off : (wire i == 2) = false := by
    apply beq_eq_false_iff_ne.mpr
    unfold wire
    omega
  simp [pack_eval,off]

theorem raw_sat (f : CNF Nat) : (raw f).Satisfiable :=
  ⟨fun v => v == 2,by simp [raw,CNF.eval_append,local_eval,guarded_sat_when_on]⟩

theorem raw_width {f : CNF Nat} (well : f.IsExactThreeDistinct) : (raw f).IsExactThreeDistinct := by
  intro r hr
  rcases List.mem_append.mp hr with inside | outside
  · simp only [localBlock,List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl | rfl | rfl <;> decide
  · obtain ⟨⟨source,i⟩,hs,hp⟩ := List.mem_flatMap.mp outside
    obtain ⟨l,m,n,rfl,_,_,different⟩ := Clause.isExactThreeDistinct_iff.mp
      (well source (List.fst_mem_of_mem_zipIdx hs))
    simp only [pack,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl
    · exact Clause.isExactThreeDistinct_iff.mpr ⟨_,_,_,rfl,
        by simp [lift,home,read],by simp [wire],by simp [lift,home,wire,read]; omega⟩
    · exact Clause.isExactThreeDistinct_iff.mpr ⟨_,_,_,rfl,
        by simp [lift,home,wire,read]; omega,by simp [lift,home,wire,read]; omega,
        by simp [lift,home,read] at *; omega⟩

theorem raw_exact {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    CanErase (raw f) ↔ ¬ f.Satisfiable := by
  have reduces : CanErase (raw f) ↔ ∀ b : Nat → Bool, (guarded f).eval b = true → b 2 = true := by
    simp [CanErase,outsideRows_raw,phase_raw,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,
      Clause.eval_nil,Literal.eval]
  rw [reduces]
  constructor
  · rintro entailment ⟨a,model⟩
    obtain ⟨b,off,_,valid⟩ := (guarded_at_zero well a).mpr model
    exact Bool.false_ne_true (off.symm.trans (entailment b valid))
  · intro unsat b good
    cases h : b 2
    · exact (unsat ⟨b ∘ home,witness_at_zero well b h good⟩).elim
    · rfl


theorem raw_count (f : CNF Nat) : (raw f).length = 2*f.length+4 := by
  have blocks (ps : List (Clause Nat × Nat)) : (ps.flatMap pack).length = 2*ps.length := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      simp [pack,List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm]
      omega
  unfold raw guarded
  rw [List.length_append,blocks,List.length_zipIdx]
  simp [localBlock,Nat.add_comm]

theorem coverage_declines_raw {f : CNF Nat} (well : f.IsExactThreeDistinct) :
    PairCoveredErase.safe (raw f,pair) = false := by
  apply Bool.eq_false_iff.mpr
  intro ready
  let unit : Clause Nat := [(2,true)]
  have single (x y : Bool) : unit ∈ phase (raw f,pair) x y := by simp [phase_raw,unit]
  have hit := (PairCoveredErase.safe_iff_four (raw f,pair)).mp ready unit (single false false)
    unit (single false true) unit (single true false) unit (single true true)
  rcases CoveredPivot.pair_exact.mp hit with taut | ⟨c,hc,sub⟩
  · have models := SignedPropagationSubstitution.tautology_true (unit ++ unit ++ unit ++ unit)
      (fun _ => false) ((SilentPivot.taut_iff _).mpr taut)
    simp [unit,Clause.eval_cons,Clause.eval_nil,Literal.eval] at models
  · have original : c ∈ raw f := (List.mem_filter.mp hc).1
    obtain ⟨l,m,n,rfl,apart,_,_⟩ := Clause.isExactThreeDistinct_iff.mp (raw_width well c original)
    have first := sub (a := l) (by simp)
    have second := sub (a := m) (by simp)
    simp [unit] at first second
    exact apart (congrArg Prod.fst (first.trans second.symm))

end CanonicalResidual.PairEraseSemantic
