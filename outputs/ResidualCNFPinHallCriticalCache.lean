import ResidualCNFPinHallCriticalUnion
import ResidualCNFPinHallBatch

/-! Retain the original row order while assembling a protected core from computed summaries. -/
namespace CanonicalResidual.CNFPinHall

open Cslib.Logic.PL Finset
open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal (encVertex encInstance)
open ConflictTransversal.ClassRelaxation (encInput)
open ChoiceCapacity.Transversal (encOptionLabel)
open ChoiceCapacity.Transversal.Deficit (measure measure_query_poly)
open ChoiceCapacity.Transversal.Deficit.HallProbe (core fullCore core_query_poly)

abbrev Summary := Nat × List Nat
abbrev CoreSummaries := Summary × List Summary
abbrev AddNames := Problem × List Nat
abbrev CriticalBatch := AddNames × List (Clause Nat)

def summarize (p : Problem) : Summary :=
  let g := encode p
  (measure g g.1.1.length).elim (0,[]) fun d => (d,core g d)

theorem summarize_exact (p : Problem) : summarize p = (deficit p,indices p) := by
  unfold summarize deficit indices fullCore
  dsimp only
  cases measure (encode p) (encode p).1.1.length <;> rfl

def summarizeNames (q : AddNames) : CoreSummaries :=
  (summarize q.1,q.2.map fun x => summarize (q.1.1,x :: q.1.2))

def admitsUnion (s : CoreSummaries) : Bool :=
  s.2.all fun r => r.1 == s.1.1 + 1

theorem admitsUnion_exact (p : Problem) (xs : List Nat) :
    admitsUnion (summarizeNames (p,xs)) = true ↔
      ∀ x ∈ xs.toFinset,
        reservedDeficit p.1 (insert x p.2.toFinset) = reservedDeficit p.1 p.2.toFinset + 1 := by
  simp only [admitsUnion,summarizeNames,List.all_map,List.all_eq_true,Function.comp_apply,
    summarize_exact,beq_iff_eq,List.mem_toFinset]
  constructor <;> intro h x hx
  · have v := h x hx
    have extra := reservedDeficit_list p.1 (x :: p.2)
    rw [List.toFinset_cons] at extra
    rw [extra,reservedDeficit_list,v]
    push_cast
    rfl
  · have v := h x hx
    rw [← List.toFinset_cons,reservedDeficit_list,reservedDeficit_list] at v
    exact_mod_cast v

def assembleCore (p : CNF Nat × CoreSummaries) : CNF Nat :=
  retain (p.1,p.2.1.2 ++ (p.2.2.map Prod.snd).flatten)

private theorem retain_congr_on_indices (f : CNF Nat) (xs ys : List Nat)
    (same : ∀ i : Index (f,[]), i.val ∈ xs ↔ i.val ∈ ys) :
    retain (f,xs) = retain (f,ys) := by
  unfold retain
  congr 1
  apply List.filter_congr
  intro row occurs
  obtain ⟨found,_⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp occurs)
  let i : Index (f,[]) := ⟨row.2,(encode_length _).symm ▸ found⟩
  apply Bool.eq_iff_iff.mpr
  simpa only [List.contains_iff_mem] using same i

theorem assembleCore_exact (p : Problem) (xs : List Nat)
    (admit : admitsUnion (summarizeNames (p,xs)) = true) :
    assembleCore (p.1,summarizeNames (p,xs)) = trim (p.1,p.2 ++ xs) := by
  have together := (critical_scope_union p.1 p.2.toFinset xs.toFinset
    ((admitsUnion_exact p xs).mp admit)).2
  unfold assembleCore summarizeNames trim
  simp only [summarize_exact,List.map_map]
  apply retain_congr_on_indices
  intro i
  rw [← coreRows_list, List.toFinset_append,together]
  simp only [List.mem_append,mem_union,mem_biUnion,List.mem_flatten,List.mem_map,
    List.mem_toFinset,coreRows_list]
  constructor
  · rintro (base | ⟨window,⟨v,hv,rfl⟩,hi⟩)
    · exact Or.inl base
    · exact Or.inr ⟨v,hv,by simpa only [List.toFinset_cons] using
        (coreRows_list p.1 (v :: p.2) i).mpr hi⟩
  · rintro (base | ⟨v,hv,hi⟩)
    · exact Or.inl base
    · exact Or.inr ⟨indices (p.1,v :: p.2),⟨v,hv,rfl⟩,by
        apply (coreRows_list p.1 (v :: p.2) i).mp
        simpa only [List.toFinset_cons] using hi⟩

def chooseCore (p : AddNames × CoreSummaries) : CNF Nat :=
  if admitsUnion p.2 then assembleCore (p.1.1.1,p.2)
  else trim (p.1.1.1,p.1.1.2 ++ p.1.2)

def prepareCritical (b : CriticalBatch) : Ready × List (Clause Nat) :=
  ((b.1.1.2 ++ b.1.2,chooseCore (b.1,summarizeNames b.1)),b.2)

def batchCritical (b : CriticalBatch) : List (Option Bool) := scan (prepareCritical b)

theorem prepareCritical_exact (b : CriticalBatch) :
    prepareCritical b = prepare ((b.1.1.1,b.1.1.2 ++ b.1.2),b.2) := by
  have chosen : chooseCore (b.1,summarizeNames b.1) = trim (b.1.1.1,b.1.1.2 ++ b.1.2) := by
    by_cases valid : admitsUnion (summarizeNames b.1) = true
    · rw [chooseCore,ite_eq_left valid]
      exact assembleCore_exact b.1.1 b.1.2 valid
    · rw [chooseCore,ite_eq_right valid]
  simp only [prepareCritical,prepare,chosen]

theorem batchCritical_exact (b : CriticalBatch) :
    batchCritical b = batch ((b.1.1.1,b.1.1.2 ++ b.1.2),b.2) :=
  congrArg scan (prepareCritical_exact b)

private abbrev U := encUnary
private abbrev N := encNat
private abbrev C := encCNF
private abbrev Names := encList N
private abbrev A := encPair C Names
private abbrev Q := encPair A Names
private abbrev Ids := encList U
private abbrev Stamp := encPair U Ids
private abbrev Stamps := encPair Stamp (encList Stamp)
private abbrev ReadyEncoding := encPair Names C
private abbrev O := encOption encBool

theorem summarize_poly : ComputableInPolyTime summarize A Stamp := by
  let blocks := (fst (encInstance encVertex) (encList encOptionLabel)).fst'
  let limit := (length_list (encList encVertex)).comp blocks
  let read := measure_query_poly.comp (id'.prod limit)
  let program := optionElimWithInput (body := fun g d => (d,core g d)) read
    (const (encOut := Stamp) (0,[])) ((snd encInput U).prod core_query_poly)
  exact program.comp encode_poly

theorem summarizeNames_poly : ComputableInPolyTime summarizeNames Q Stamps := by
  let p := fst Q N
  let x := snd Q N
  let names := cons' x p.fst'.snd'
  let data := p.fst'.fst'.prod names
  let parts := mapWithInput (f := fun (q : AddNames) x => summarize (q.1.1,x :: q.1.2))
    (snd A Names) (summarize_poly.comp data)
  exact (summarize_poly.comp (fst A Names)).prod parts

private theorem admitsUnion_poly : ComputableInPolyTime admitsUnion Stamps encBool := by
  let left := (fst Stamps Stamp).fst'.fst'
  let right := (snd Stamps Stamp).fst'
  let next := unary_add' left (const 1)
  exact allWithInput (test := fun (s : CoreSummaries) r => r.1 == s.1.1 + 1)
    (snd Stamp (encList Stamp)) (beq right next)

private theorem assembleCore_poly : ComputableInPolyTime assembleCore (encPair C Stamps) C := by
  let summaries := snd C Stamps
  let base := summaries.fst'.snd'
  let rest := (flatten U).comp ((map (snd U Ids)).comp summaries.snd')
  exact retain_poly.comp ((fst C Stamps).prod (listAppend' base rest))

private theorem chooseCore_poly : ComputableInPolyTime chooseCore (encPair Q Stamps) C := by
  let q := fst Q Stamps
  let f := q.fst'.fst'
  let stamps := snd Q Stamps
  let scope := listAppend' q.fst'.snd' q.snd'
  exact (admitsUnion_poly.comp stamps).ite (assembleCore_poly.comp (f.prod stamps))
    (trim_poly.comp (f.prod scope))

theorem prepareCritical_poly : ComputableInPolyTime prepareCritical (encPair Q C) (encPair ReadyEncoding C) := by
  let q := fst Q C
  let scope := listAppend' q.fst'.snd' q.snd'
  let ready := scope.prod (chooseCore_poly.comp (q.prod (summarizeNames_poly.comp q)))
  exact ready.prod (snd Q C)

theorem batchCritical_poly : ComputableInPolyTime batchCritical (encPair Q C) (encList O) := by
  let w := encPair ReadyEncoding C
  let each := solveOn_poly.comp ((fst w BatchBinary.encRow).fst'.prod (snd w BatchBinary.encRow))
  let replay := mapWithInput (f := fun (p : Ready × List (Clause Nat)) r => solveOn (p.1,r))
    (snd ReadyEncoding C) each
  exact replay.comp prepareCritical_poly

#print axioms summarize_exact
#print axioms admitsUnion_exact
#print axioms assembleCore_exact
#print axioms batchCritical_exact
#print axioms batchCritical_poly

end CanonicalResidual.CNFPinHall
