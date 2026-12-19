import ResidualPhaseRelativeBorderPortChainSparse

namespace CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Pointed

open Cslib.Logic.PL Cslib.Complexity
open ThreeSATThree (numberCopy numberCopy_injective)

abbrev Copy := Nat × Nat × Nat

def firstCopy (f : CNF Nat) (v : Nat) : Copy := (f.occurrenceCopies v).headD (v,0,0)

theorem firstCopy_source (f : CNF Nat) (v : Nat) : (firstCopy f v).1=v := by
  cases eq : f.occurrenceCopies v with
  | nil => simp [firstCopy,eq]
  | cons copy tail =>
    have hit : copy∈f.occurrenceCopies v := by simp [eq]
    simpa [firstCopy,eq] using (List.mem_filter.mp hit).2

theorem firstCopy_mem {f : CNF Nat} {v : Nat} (live : v∈f.vars) :
    firstCopy f v∈f.occurrenceCopies v := by
  have pos := List.count_pos_iff.mpr live
  rw [← CNF.length_occurrenceCopies] at pos
  cases eq : f.occurrenceCopies v with
  | nil => simp [eq] at pos
  | cons copy tail => simp [firstCopy,eq]

def rename (f : CNF Nat) (v : Nat) : Nat := numberCopy (firstCopy f v)

theorem rename_injective (f : CNF Nat) : Function.Injective (rename f) := by
  intro v w same
  have base := congrArg Prod.fst (numberCopy_injective same)
  simpa only [firstCopy_source] using base

theorem rename_live {f : CNF Nat} {v : Nat} (live : v∈f.vars) :
    rename f v ∈ (f.toThreeOccurrence.relabel numberCopy).vars := by
  have source : firstCopy f v∈f.occurrenceClauses.vars :=
    (List.mem_filter.mp (firstCopy_mem live)).1
  have pos := List.count_pos_iff.mpr source
  rw [CNF.vars_relabel]
  refine List.mem_map.mpr ⟨firstCopy f v, List.count_pos_iff.mp ?_, rfl⟩
  rw [CNF.count_vars_toThreeOccurrence]
  omega

theorem split_projection {I : Type} (f : CNF Nat) (names : I → Nat) (x : I → Bool) :
    (∃ a, (f.toThreeOccurrence.relabel numberCopy).eval a=true ∧
      ∀ i, a (rename f (names i))=x i) ↔
    (∃ a, f.eval a=true ∧ ∀ i, a (names i)=x i) := by
  simp only [CNF.eval_relabel]
  constructor
  · rintro ⟨a,model,phase⟩
    obtain ⟨b,hb,agree⟩ := (CNF.eval_toThreeOccurrence_iff f _).mp model
    have same (v : Nat) (live : v∈f.vars) : b v=a (rename f v) := by
      have appears := (List.mem_filter.mp (firstCopy_mem live)).1
      have h := agree (firstCopy f v) appears
      simpa only [firstCopy_source,Function.comp_apply,rename] using h
    exact ⟨a ∘ rename f,(CNF.eval_congr same).symm.trans hb,phase⟩
  · rintro ⟨a,model,phase⟩
    let b := Function.extend numberCopy (a ∘ Prod.fst) (fun _ => false)
    have value (c : Copy) : b (numberCopy c)=a c.1 :=
      numberCopy_injective.extend_apply _ _ c
    refine ⟨b,(CNF.eval_toThreeOccurrence_iff f _).mpr ⟨a,model,fun c _ => (value c).symm⟩,?_⟩
    intro i
    rw [rename,value,firstCopy_source,phase]

def network (f : CNF Nat) : Network := raw (toThreeSATThree f)

def port (f : CNF Nat) (v : Nat) : Nat := rename (toThreeSATThree f) (rename f v)

theorem port_injective (f : CNF Nat) : Function.Injective (port f) :=
  (rename_injective _).comp (rename_injective _)

def Projection {I : Type} (net : Network) (ports : I → Nat) (x : I → Bool) : Prop :=
  ∃ a : Nat → Bool, (∀ gs∈net, region a gs) ∧ ∀ i, a (ports i)=x i

private theorem split_eq {f : CNF Nat} (width : ∀ r∈f, r.length≤3) :
    toThreeSATThree f=f.toThreeOccurrence.relabel numberCopy := by
  have pass : f.all (fun r => decide (r.length≤3))=true := (widthCheck_iff _).mpr width
  simp [toThreeSATThree,pass]

theorem network_projection {I : Type} {f : CNF Nat} (width : ∀ r∈f, r.length≤3)
    (names : I → Nat) (x : I → Bool) :
    Projection (network f) (port f ∘ names) x ↔
      ∃ a, f.eval a=true ∧ ∀ i, a (names i)=x i := by
  simp only [Projection,network,port,Function.comp_apply,raw_point,← CNF.eval_relabel]
  exact (split_projection (toThreeSATThree f) (rename f ∘ names) x).trans
    (by simpa only [split_eq width,Function.comp_apply] using split_projection f names x)

theorem network_valid {f : CNF Nat} (width : ∀ r∈f, r.length≤3) :
    Valid (network f) := by
  apply raw_valid
  · rw [split_eq width]
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    simpa [Clause.relabel] using CNF.width_toThreeOccurrence (by decide : 2≤3) width s hs
  · rw [split_eq width]
    exact CNF.count_vars_relabel_le_of_injOn _ _ numberCopy_injective.injOn
      (CNF.count_vars_toThreeOccurrence_le f)

theorem network_length {f : CNF Nat} (width : ∀ r∈f, r.length≤3) :
    (network f).length=f.length+2*f.vars.length := by
  have rows := length_toThreeSATThree f width
  have names : (toThreeSATThree f).numVars=f.vars.length := by
    rw [split_eq width,CNF.numVars_relabel numberCopy_injective,CNF.numVars_toThreeOccurrence]
  have copyRows (g : CNF Nat) : (clauseCopies g).length=g.length := by
    simp [clauseCopies,CNF.relabel,CNF.occurrenceClauses]
  simp only [network,raw,List.length_append,List.length_map,copyRows,CNF.length_distinctVars,rows,names]
  omega

private theorem bundle_uses_port {r : Clause Nat} {v : Nat} (used : v∈r.map Prod.fst) :
    v∈freePorts (bundle r) := by
  obtain ⟨l,hl,same⟩ := List.mem_map.mp used
  have wordHas : v+2∈word r := by
    cases r with
    | nil => simp at hl
    | cons l₀ tail =>
      unfold word
      simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false]
      refine List.mem_flatMap.mpr ⟨l,hl,?_⟩
      cases h : l.2 <;> simp [chunk,h,same]
  obtain ⟨i,hi⟩ := List.getElem?_of_mem wordHas
  let g : NeutralCycle.Gate := (i,i+1,v+2)
  have member : g∈chainFrom 0 (word r) :=
    List.mem_map.mpr ⟨(v+2,i),List.mk_mem_zipIdx_iff_getElem?.mpr hi,rfl⟩
  have inBundle : g∈bundle r :=
    List.mem_append_left _ (List.mem_append_left _ member)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨g,
    List.mem_filter.mpr ⟨inBundle,by simp [g]⟩,by simp [g]⟩)

theorem network_port_live {f : CNF Nat} (width : ∀ r∈f, r.length≤3)
    {v : Nat} (live : v∈f.vars) : ∃ gs∈network f, port f v∈freePorts gs := by
  let g := toThreeSATThree f
  have inG : rename f v ∈ g.vars := by simpa only [g,split_eq width] using rename_live live
  have copyIn : firstCopy g (rename f v)∈g.occurrenceClauses.vars :=
    (List.mem_filter.mp (firstCopy_mem inG)).1
  have inCopies : port f v∈(clauseCopies g).vars := by
    rw [clauseCopies,CNF.vars_relabel]
    exact List.mem_map.mpr ⟨_,copyIn,rfl⟩
  simp only [CNF.vars,List.map_flatten] at inCopies
  obtain ⟨vs,listed,used⟩ := List.mem_flatten.mp inCopies
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp listed
  exact ⟨bundle r,List.mem_append_left _ (List.mem_map_of_mem hr),bundle_uses_port used⟩

end CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Pointed
