import ResidualBinaryLookaheadNative
import ResidualBinaryPairEntry

/-! Independent ternary rows can survive either phase of any single pivot. -/
namespace CanonicalResidual.BinaryLookahead

open Cslib.Logic.PL Cslib.Complexity DistinctSupports SupportBlindReduction
open Turing.MultiTapeTM ComputableInPolyTime

private def shift (v : Nat) : Nat := v + 6

private def free (k : Nat) : Clause Nat := [(k,true),(k+1,true),(k+2,true)]

def protect (f : CNF Nat) : CNF Nat := free 0 :: free 3 :: f.relabel shift

private theorem free_range (k v : Nat) : v ∈ support (free k) ↔ k ≤ v ∧ v < k+3 := by
  simp [free,support_triple]
  omega

private theorem source_ge {f : CNF Nat} {r : Clause Nat} (hr : r ∈ f.relabel shift)
    {v : Nat} (hv : v ∈ support r) : 6 ≤ v := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
  rw [support_relabel] at hv
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hv
  simp [shift]

theorem protect_sat (f : CNF Nat) : (protect f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨x,hx⟩
    have core : (f.relabel shift).eval x = true := by
      simp only [protect,CNF.eval_cons,Bool.and_eq_true] at hx
      exact hx.2.2
    exact ⟨x ∘ shift,by rwa [CNF.eval_relabel] at core⟩
  · rintro ⟨x,hx⟩
    let y (v : Nat) := if v < 6 then true else x (v-6)
    have compose : y ∘ shift = x := funext fun v => by simp [y,shift]
    have core : (f.relabel shift).eval y = true := by rwa [CNF.eval_relabel,compose]
    have p : (free 0).eval y = true := by simp [free,Clause.eval_cons,y]
    have q : (free 3).eval y = true := by simp [free,Clause.eval_cons,y]
    exact ⟨y,by simp only [protect,CNF.eval_cons,p,q,core,Bool.and_self]⟩

private theorem protect_poly : ComputableInPolyTime protect encCNF encCNF := by
  have changeName : ComputableInPolyTime shift encNat encNat := by unfold shift; fun_prop
  have core := CNF.computableInPolyTime_relabel (encV := encNat) changeName
  change ComputableInPolyTime _ encCNF (encList BatchBinary.encRow) at core ⊢
  exact cons' (const (free 0)) (cons' (const (free 3)) core)

private theorem isolated_nonclosed {f : CNF Nat} {a b c : Literal Nat}
    (row : [a,b,c] ∈ f) (size : (support [a,b,c]).card = 3)
    (isolate : ∀ r ∈ f, r ≠ [a,b,c] → ∀ l ∈ r, l.1 ∉ support [a,b,c])
    (sat : f.Satisfiable) : ¬BoundaryStates.MajorityClosed (fun x => f.eval x = true) := by
  obtain ⟨y,model⟩ := sat
  have h := BinaryPairScan.no_binary_of_extendible_row (base := []) (todo := f)
    (by simp [LocalBinary.Binary]) row size
  simp only [List.nil_append] at h
  apply h
  intro x allowed
  let z (v : Nat) := if v ∈ support [a,b,c] then x v else y v
  have same (l : Literal Nat) (hl : l ∈ ([a,b,c] : Clause Nat)) : z l.1 = x l.1 := by
    simp [z,support_mem.mpr ⟨l,hl,rfl⟩]
  refine ⟨z,(CNF.eval_eq_true_iff ..).mpr ?_,fun l hl => by simp [Literal.eval,same l hl]⟩
  intro r hr
  by_cases special : r = [a,b,c]
  · subst r
    obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp allowed
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,(same l hl).trans hit⟩
  · obtain ⟨l,hl,hit⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp model r hr)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨l,hl,by simp [z,isolate r hr special l hl,hit]⟩

theorem protected_phase_nonclosed {f : CNF Nat} {v : Nat} {b : Bool}
    (sat : (pin (protect f) v b).Satisfiable) :
    ¬BoundaryStates.MajorityClosed (fun x => (pin (protect f) v b).eval x = true) := by
  let k := if v < 3 then 3 else 0
  have blocks : k = 0 ∨ k = 3 := by dsimp [k]; split <;> simp
  have vAway : v ∉ support (free k) := by
    rw [free_range]
    dsimp [k]
    split <;> omega
  have member : free k ∈ pin (protect f) v b := by
    rcases blocks with eq | eq <;> simp [pin,protect,eq]
  have size : (support (free k)).card = 3 := by
    rcases blocks with eq | eq <;> rw [eq] <;> decide
  refine isolated_nonclosed member size ?_ sat
  intro r hr other l hl
  change r ≠ free k at other
  change l.1 ∉ support (free k)
  change r ∈ [(v,b)] :: free 0 :: free 3 :: f.relabel shift at hr
  simp only [List.mem_cons] at hr
  rcases hr with rfl | rfl | rfl | core
  · obtain rfl := List.mem_singleton.mp hl
    exact vAway
  · have three : k = 3 := blocks.resolve_left (fun eq => other (congrArg free eq.symm))
    have seen : l.1 ∈ support (free 0) := support_mem.mpr ⟨l,hl,rfl⟩
    rw [three,free_range]
    rw [free_range] at seen
    omega
  · have zero : k = 0 := blocks.resolve_right (fun eq => other (congrArg free eq.symm))
    have seen : l.1 ∈ support (free 3) := support_mem.mpr ⟨l,hl,rfl⟩
    rw [zero,free_range]
    rw [free_range] at seen
    omega
  · have hi := source_ge core (support_mem.mpr ⟨l,hl,rfl⟩)
    rw [free_range]
    omega

theorem scan_of_nonclosed_phases {f : CNF Nat} (sat : f.Satisfiable)
    (bad : ∀ v b, (pin f v b).Satisfiable →
      ¬BoundaryStates.MajorityClosed (fun x => (pin f v b).eval x = true)) : scan f = none := by
  apply scan_declines
  intro v _
  cases h : tryAt f v with
  | none => rfl
  | some result =>
    have yes := (tryAt_sound h).mpr sat
    subst result
    have trial (b : Bool) : phase f v b ≠ some true := by
      intro h
      exact bad v b ((phase_sound h).mp rfl) (phase_closed h)
    simp [tryAt,combine,trial false,trial true] at h

theorem protected_declines {f : CNF Nat} (sat : f.Satisfiable) : scan (protect f) = none :=
  scan_of_nonclosed_phases ((protect_sat f).mpr sat) (fun _ _ => protected_phase_nonclosed)

private theorem prepend_distinct {f : CNF Nat} {r : Clause Nat} (shape : DistinctThree f)
    (row : r.length = 3 ∧ (support r).card = 3)
    (fresh : ∃ v ∈ support r, ∀ c ∈ f, v ∉ support c) : DistinctThree (r :: f) := by
  obtain ⟨v,hv,away⟩ := fresh
  constructor
  · intro c used
    rcases List.mem_cons.mp used with rfl | prev
    · exact row
    · exact shape.1 _ prev
  · intro c hc d hd same
    rcases List.mem_cons.mp hc with rfl | cOld <;> rcases List.mem_cons.mp hd with rfl | dOld
    · rfl
    · exact (away _ dOld (same ▸ hv)).elim
    · exact (away _ cOld (same.symm ▸ hv)).elim
    · exact shape.2 _ cOld _ dOld same

private theorem protect_shape {f : CNF Nat} (shape : DistinctThree f) : DistinctThree (protect f) := by
  have inj : Function.Injective shift := by intro a b h; simpa [shift] using h
  apply prepend_distinct (prepend_distinct (distinct_relabel shift inj f shape) (by decide) ?_) (by decide)
  · refine ⟨0,by decide,fun c used => ?_⟩
    rcases List.mem_cons.mp used with rfl | source
    · decide
    · intro h
      have bound := source_ge source (v := 0) h
      omega
  · refine ⟨3,by decide,fun c used h => ?_⟩
    have high := source_ge used h
    omega

def reduce (f : CNF Nat) : CNF Nat := protect (reduceThreeSAT f)

theorem reduce_poly : ComputableInPolyTime reduce encCNF encCNF :=
  protect_poly.comp reduceThreeSAT_poly

theorem reduceShape (f : CNF Nat) : DistinctThree (reduce f) :=
  protect_shape (reduceThreeSAT_shape f)

theorem reduce_sat (f : CNF Nat) : (reduce f).Satisfiable ↔ f ∈ ThreeSAT := by
  rw [reduce,protect_sat,reduceThreeSAT_correct]
  exact (and_iff_right (reduceThreeSAT_shape f)).symm

private theorem reduceWidth (f : CNF Nat) : ∀ r ∈ reduce f, r.length ≤ 3 :=
  fun r hr => ((reduceShape f).1 r hr).1.le

private theorem common_declines_on_reduce (f : CNF Nat) : CommonPivot.tryCommon (reduce f) = none := by
  let g := reduce f
  have no : CommonPivot.find g = none := by
    cases h : CommonPivot.find g with
    | none => rfl
    | some l =>
      have each := (CommonPivot.common_iff ..).mp (CommonPivot.find_sound h)
      have left := (free_range 0 l.1).mp (support_mem.mpr (each (free 0) (by simp [g,reduce,protect])))
      have right := (free_range 3 l.1).mp (support_mem.mpr (each (free 3) (by simp [g,reduce,protect])))
      omega
  unfold CommonPivot.tryCommon CommonPivot.tryPivot
  change (if BatchBinary.shape (LocalBinary.start g) then _ else none) = none
  rw [BinaryPairScan.start_ternary g (fun r hr => ((reduceShape f).1 r hr).1)]
  simp [no]

def RemainingSAT : Set (CNF Nat) :=
  {f | CommonPivot.tryCommon f = none ∧ tryLook f = none ∧ BinaryPairScan.tryGroups f = none ∧ f ∈ ThreeSAT}

theorem remaining_npHard : NPHard encCNF RemainingSAT := by
  apply ThreeSAT_npHard.trans
  refine ⟨reduce,reduce_poly,fun f => ?_⟩
  have width := reduceWidth f
  have length : 3 ≤ (reduce f).length := by
    simp only [reduce,protect,List.length_cons,CNF.relabel,List.length_map]
    have h : 0 < (reduceThreeSAT f).length := by
      unfold reduceThreeSAT native
      split <;> simp [CNF.relabel,DistinctSupportPins.pins_length]
    omega
  change f ∈ ThreeSAT ↔ CommonPivot.tryCommon (reduce f) = none ∧ tryLook (reduce f) = none ∧
    BinaryPairScan.tryGroups (reduce f) = none ∧ reduce f ∈ ThreeSAT
  refine ⟨fun sat => ⟨common_declines_on_reduce f,?_,
    BinaryPairScan.distinct_falls_through _ (reduceShape f) length,width,(reduce_sat f).mpr sat⟩,
    fun h => (reduce_sat f).mp h.2.2.2.2⟩
  have wide : widthTest (reduce f) = true := List.all_eq_true.mpr fun r hr => decide_eq_true (width r hr)
  have declined := protected_declines ((reduceThreeSAT_correct f).mp sat).2
  exact ite_eq_left wide |>.trans declined

/-- Recognizing a pivot with two semantically binary branches already recognizes UNSAT. -/
def SemanticallySplits (f : CNF Nat) : Prop :=
  ∃ v ∈ f.vars, ∀ b, BoundaryStates.MajorityClosed (fun x => (pin f v b).eval x = true)

theorem semantic_split_iff (f : CNF Nat) : SemanticallySplits (reduce f) ↔ f ∉ ThreeSAT := by
  constructor
  · rintro ⟨v,_,closed⟩ sat
    obtain ⟨x,hx⟩ := (reduce_sat f).mpr sat
    have branchSat : (pin (reduce f) v (x v)).Satisfiable := ⟨x,(pin_eval ..).mpr ⟨rfl,hx⟩⟩
    exact protected_phase_nonclosed branchSat (closed _)
  · intro no
    have occurs : 0 ∈ (reduce f).vars :=
      CNF.mem_vars.mpr ⟨free 0,by simp [reduce,protect],true,by simp [free]⟩
    refine ⟨0,occurs,fun b x _ _ hx _ _ => ?_⟩
    exact (no ((reduce_sat f).mp ⟨x,((pin_eval ..).mp hx).2⟩)).elim

theorem semantic_split_coNPHard : coNPHard encCNF {f | SemanticallySplits f} := by
  apply ThreeSAT_npHard.compl.trans
  exact ⟨reduce,reduce_poly,fun f => (semantic_split_iff f).symm⟩

end CanonicalResidual.BinaryLookahead

#print axioms CanonicalResidual.BinaryLookahead.remaining_npHard
#print axioms CanonicalResidual.BinaryLookahead.semantic_split_coNPHard
