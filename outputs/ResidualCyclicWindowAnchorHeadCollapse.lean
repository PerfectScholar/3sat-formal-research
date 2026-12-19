import ResidualCyclicWindowScheduleAnchors

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleAnchors

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.LowOccurrence (Formula)
open ScheduleSignedNAE (windowFirst windowFirst_exact windowFirst_poly)
open BinaryTorsoPath.Mixed (orElse_sound orElse_poly)

attribute [local irreducible] ComputableInPolyTime
set_option maxHeartbeats 6000000

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encClause N
private abbrev O := encOption B

def mate (r : Clause Nat) : Clause Nat :=
  let last := r.getD 2 (0,false)
  r.take 2 ++ [(last.1,!last.2)]

def shrinkRow (f : Formula) (r : Clause Nat) : Clause Nat :=
  if r.length == 3 && f.contains (mate r) then r.take 2 else r

def collapse (f : Formula) : Formula := f.map (shrinkRow f)

private theorem take_model {a : Nat → Bool} {r : Clause Nat} (three : r.length = 3)
    (full : r.eval a = true) (dual : (mate r).eval a = true) : Clause.eval a (r.take 2) = true := by
  have shape := List.eq_getElem_of_length_eq_three r three
  generalize r[0]'(by omega) = l at shape
  generalize r[1]'(by omega) = m at shape
  generalize r[2]'(by omega) = tail at shape
  obtain ⟨v,b⟩ := tail
  subst r
  cases value : a v <;> cases b <;>
    simp_all [mate,Clause.eval_cons,Literal.eval]

theorem collapse_eval (f : Formula) (a : Nat → Bool) : (collapse f).eval a = f.eval a := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro r hr
    have shortened := (CNF.eval_eq_true_iff ..).mp model _ (List.mem_map_of_mem hr)
    change (shrinkRow f r).eval a = true at shortened
    unfold shrinkRow at shortened
    split at shortened
    · obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp shortened
      exact (Clause.eval_eq_true_iff ..).mpr ⟨l,List.mem_of_mem_take hl,yes⟩
    · exact shortened
  · intro model
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have original := (CNF.eval_eq_true_iff ..).mp model r hr
    unfold shrinkRow
    split
    · rename_i matched
      obtain ⟨shape,other⟩ := Bool.and_eq_true_iff.mp matched
      exact take_model (beq_iff_eq.mp shape) original
        ((CNF.eval_eq_true_iff ..).mp model _ (List.contains_iff_mem.mp other))
    · exact original

private theorem mate_poly : ComputableInPolyTime mate R R := by
  let input := id' (encIn := R)
  let head := listTakeWithInput input (const (encOut := U) 2)
  let last := listGetDWithInput input (const (encOut := U) 2) (0,false)
  let turned := last.fst'.prod (bool_not.comp last.snd')
  exact listAppend' head (cons' turned (const []))

theorem collapse_poly : ComputableInPolyTime collapse C C := by
  let f := fst C R
  let r := snd C R
  let shape := beq ((length_list L).comp r) (const (encOut := U) 3)
  let hasMate := contains f (mate_poly.comp r)
  let head := listTakeWithInput r (const (encOut := U) 2)
  exact mapWithInput (f := shrinkRow) id' ((bool_and' shape hasMate).ite head r)

def fused (f : Formula) : Formula := (collapse f).dedup

theorem fused_eval (f : Formula) (a : Nat → Bool) : (fused f).eval a = f.eval a := by
  rw [← collapse_eval f a,Bool.eq_iff_iff,CNF.eval_eq_true_iff,CNF.eval_eq_true_iff]
  simp only [fused,List.mem_dedup]

theorem fused_poly : ComputableInPolyTime fused C C :=
  (AutarkyProfile.dedup_poly R).comp collapse_poly

def binaryAnswer (f : Formula) : Option Bool :=
  if f.all (fun r => decide (r.length ≤ 2)) then some (TwoSAT.solve f) else none

theorem binaryAnswer_exact {f : Formula} {b : Bool} (out : binaryAnswer f = some b) :
    b = true ↔ f.Satisfiable := by
  unfold binaryAnswer at out
  split at out
  · rename_i narrow
    obtain rfl := (Option.some.inj out).symm
    have wide : ∀ c ∈ f, c.length ≤ 2 := fun c hc =>
      of_decide_eq_true (List.all_eq_true.mp narrow c hc)
    rw [TwoSAT.solve_eq_true_iff,and_iff_right wide]
  · contradiction

private theorem binaryAnswer_poly : ComputableInPolyTime binaryAnswer C O := by
  let ok := allWithInput (test := fun (_ : Formula) r => decide (r.length ≤ 2)) (id' (encIn := C))
    (unary_le' ((length_list L).comp (snd C R)) (const 2))
  exact ok.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)

def headFirst (d : Nat) (q : CopyQuery) : Option Bool :=
  if wireDistinct q then
    (binaryAnswer (fused (wireQuotient q))).orElse (fun _ => windowFirst d q)
  else none

theorem headFirst_exact {d : Nat} {q : CopyQuery} {b : Bool} (out : headFirst d q = some b) :
    b = true ↔ (wiredFormula q).Satisfiable := by
  unfold headFirst at out
  split at out
  · rename_i distinct
    apply orElse_sound _ (fun _ => windowFirst_exact) out
    intro c got
    have preserves : (fused (wireQuotient q)).Satisfiable ↔ (wireQuotient q).Satisfiable :=
      exists_congr (fun a => by rw [fused_eval])
    exact (binaryAnswer_exact got).trans
      (preserves.trans (wireQuotient_exact ((wireDistinct_exact q).mp distinct)))
  · contradiction

theorem headFirst_poly (d : Nat) : ComputableInPolyTime (headFirst d) encCopyQuery O :=
  wireDistinct_poly.ite (orElse_poly ((binaryAnswer_poly.comp fused_poly).comp wireQuotient_poly)
    (windowFirst_poly d)) (const none)

private theorem row_mate (name : Nat → Nat) (flip b : Bool) (x : Nat) :
    mate ((row flip b x).relabel name) = (row (!flip) b x).relabel name := by
  cases flip <;> cases b <;> rfl

theorem collapse_head_forms (k : Nat) (name : Nat → Nat) :
    ∀ c ∈ collapse ((family k).relabel name), ∃ b, c = [(name 0,b),(name 1,b)] := by
  intro c used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  obtain ⟨i,hi,flip,b,rfl⟩ := family_row hs
  have other : mate ((row flip b (i+2)).relabel name) ∈ (family k).relabel name := by
    rw [row_mate]
    exact List.mem_map_of_mem (family_mem hi (!flip) b)
  have shape : ((row flip b (i+2)).relabel name).length = 3 := rfl
  refine ⟨b,?_⟩
  have hit := List.contains_iff_mem.mpr other
  simp only [shrinkRow,shape,beq_self_eq_true,hit,Bool.and_self,ite_true]
  rfl

theorem fused_size (k : Nat) (name : Nat → Nat) :
    (fused ((family k).relabel name)).length ≤ 2 := by
  let heads : Formula := [[(name 0,true),(name 1,true)],[(name 0,false),(name 1,false)]]
  have nd := List.nodup_dedup (collapse ((family k).relabel name))
  have sub : fused ((family k).relabel name) ⊆ heads := by
    intro r used
    obtain ⟨b,rfl⟩ := collapse_head_forms k name r (List.mem_dedup.mp used)
    cases b <;> simp [heads]
  exact nd.length_le_of_subset sub

theorem headFirst_accepts_family (d k : Nat) : headFirst d (input k) = some true := by
  let f := family k
  let g := f.relabel (copyLabel f)
  have same : wireQuotient (input k) = g := copy_quotient_relabel f
  have distinct : wireDistinct (input k) = true :=
    (wireDistinct_exact _).mpr (copy_cycles_disjoint f)
  have sat : (fused g).Satisfiable := by
    refine ⟨assignment (k := k) (fun _ => false) ∘ Function.invFun (copyLabel f),?_⟩
    rw [fused_eval,CNF.eval_relabel]
    have inv : (assignment (k := k) (fun _ => false) ∘ Function.invFun (copyLabel f)) ∘ copyLabel f =
        assignment (k := k) (fun _ => false) := by
      funext v
      simp [Function.leftInverse_invFun (copyLabel_injective f) v]
    rw [inv]
    exact model_family (assignment_anchors _) _
  have ready : ∀ r ∈ fused g, r.length ≤ 2 := by
    intro r hr
    obtain ⟨b,rfl⟩ := collapse_head_forms k (copyLabel f) r (List.mem_dedup.mp hr)
    exact le_rfl
  have narrow : ((fused g).all (fun r => decide (r.length ≤ 2))) = true :=
    List.all_eq_true.mpr (fun r hr => decide_eq_true (ready r hr))
  have yes : TwoSAT.solve (fused g) = true := (TwoSAT.solve_eq_true_iff _).mpr ⟨ready,sat⟩
  simp [headFirst,distinct,same,binaryAnswer,narrow,yes]

theorem headFirst_retains {d : Nat} {q : CopyQuery} {b : Bool} (old : windowFirst d q = some b) :
    headFirst d q = some b := by
  by_cases distinct : wireDistinct q = true
  · cases fast : binaryAnswer (fused (wireQuotient q)) with
    | none => simp [headFirst,distinct,fast,old]
    | some c =>
      have found : headFirst d q = some c := by simp [headFirst,distinct,fast]
      have same : c = b := Bool.eq_iff_iff.mpr ((headFirst_exact found).trans (windowFirst_exact old).symm)
      exact same ▸ found
  · simp [windowFirst,distinct] at old

#print axioms collapse_eval
#print axioms collapse_poly
#print axioms headFirst_exact
#print axioms headFirst_poly
#print axioms fused_size
#print axioms headFirst_accepts_family
#print axioms headFirst_retains

end CanonicalResidual.SettledCutBarriers.CyclicWindow.ScheduleAnchors
