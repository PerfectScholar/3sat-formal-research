import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryGadget

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows outsideRows mem_local mem_outside outsideRows_poly)
open CanonicalResidual.NAE.LowOccurrence.NeutralWires.Quotient.Closure (Resources)

set_option maxRecDepth 18000
set_option maxHeartbeats 6200000

def RealizesEven (f : Formula) (hidden labels : Names) : Prop :=
  ∀ a : Nat → Bool, even (portValues labels a) = true ↔
    ∃ b : Nat → Bool, (∀ x ∉ hidden, b x = a x) ∧ (localRows f hidden).evalNAE b = true

structure ReplacementScope (f : Formula) (hidden labels : Names) : Prop where
  distinct : Function.Injective (fun i : Fin 6 => label labels i.val)
  terminals : ∀ i : Fin 4, label labels i.val ∉ hidden
  auxiliary : label labels 4 ∈ hidden ∧ label labels 5 ∈ hidden
  namesLive : ∀ i : Fin 6, label labels i.val ∈ f.vars

def rewrite (f : Formula) (hidden labels : Names) : Formula :=
  emitParity labels ++ outsideRows f hidden

private theorem outside_eval_agrees {f : Formula} {hidden : Names} {a b : Nat → Bool}
    (agrees : ∀ x ∉ hidden, b x = a x) :
    (outsideRows f hidden).evalNAE b = (outsideRows f hidden).evalNAE a := by
  apply CNF.evalNAE_congr
  intro x used
  obtain ⟨r,listed,s,inRow⟩ := CNF.mem_vars.mp used
  exact agrees x ((mem_outside.mp listed).2 (x,s) inRow)

private theorem eval_split {f : Formula} {hidden : Names} {a : Nat → Bool} :
    f.evalNAE a = true ↔
      (localRows f hidden).evalNAE a = true ∧ (outsideRows f hidden).evalNAE a = true := by
  simp only [models_iff]
  constructor
  · intro all
    exact ⟨fun r h => all r (mem_local.mp h).1,fun r h => all r (mem_outside.mp h).1⟩
  · rintro ⟨localGood,keptGood⟩ r listed
    by_cases removed : ∃ l ∈ r,l.1 ∈ hidden
    · exact localGood r (mem_local.mpr ⟨listed,removed⟩)
    · exact keptGood r (mem_outside.mpr ⟨listed,fun l hl hh => removed ⟨l,hl,hh⟩⟩)

private theorem eval_append (f g : Formula) (a : Nat → Bool) :
    (f ++ g).evalNAE a = (f.evalNAE a && g.evalNAE a) := by
  simp only [CNF.evalNAE,CNF.eval_append]
  ac_rfl

private theorem emit_off_exact {f : Formula} {hidden labels : Names} (scope : ReplacementScope f hidden labels)
    (a : Nat → Bool) :
    even (portValues labels a) = true ↔
      ∃ b : Nat → Bool, (∀ x ∉ hidden, b x = a x) ∧ (emitParity labels).evalNAE b = true := by
  constructor
  · intro valid
    obtain ⟨b,off,model⟩ := (emit_projects scope.distinct a).mp valid
    exact ⟨b,fun x away => off x (fun eq => away (eq.symm ▸ scope.auxiliary.1))
      (fun eq => away (eq.symm ▸ scope.auxiliary.2)),model⟩
  · rintro ⟨b,off,model⟩
    have same : portValues labels b = portValues labels a := by
      funext i
      exact off _ (scope.terminals i)
    have valid := (emit_projects scope.distinct b).mpr ⟨b,fun _ _ _ => rfl,model⟩
    simpa only [same] using valid

theorem rewrite_projects {f : Formula} {hidden labels : Names}
    (scope : ReplacementScope f hidden labels) (exactProjection : RealizesEven f hidden labels) (a : Nat → Bool) :
    (∃ b : Nat → Bool, (∀ x ∉ hidden, b x = a x) ∧ (rewrite f hidden labels).evalNAE b = true) ↔
      ∃ b : Nat → Bool, (∀ x ∉ hidden, b x = a x) ∧ f.evalNAE b = true := by
  constructor
  · rintro ⟨b,off,model⟩
    have pair : (emitParity labels).evalNAE b = true ∧ (outsideRows f hidden).evalNAE b = true := by
      simpa only [rewrite,eval_append,Bool.and_eq_true] using model
    have valid := (emit_off_exact scope a).mpr ⟨b,off,pair.1⟩
    obtain ⟨c,agrees,localGood⟩ := (exactProjection a).mp valid
    have outsideGood := (outside_eval_agrees off).symm.trans pair.2
    exact ⟨c,agrees,eval_split.mpr ⟨localGood,(outside_eval_agrees agrees).trans outsideGood⟩⟩
  · rintro ⟨b,off,model⟩
    have pair := (eval_split (hidden := hidden)).mp model
    have valid := (exactProjection a).mpr ⟨b,off,pair.1⟩
    obtain ⟨c,agrees,patchGood⟩ := (emit_off_exact scope a).mp valid
    have outsideGood := (outside_eval_agrees off).symm.trans pair.2
    exact ⟨c,agrees,by
      simp only [rewrite,eval_append,Bool.and_eq_true]
      exact ⟨patchGood,(outside_eval_agrees agrees).trans outsideGood⟩⟩

theorem rewrite_sat {f : Formula} {hidden labels : Names}
    (scope : ReplacementScope f hidden labels) (exactProjection : RealizesEven f hidden labels) :
    (rewrite f hidden labels).NAESatisfiable ↔ f.NAESatisfiable := by
  constructor
  · rintro ⟨b,model⟩
    obtain ⟨c,_,yes⟩ := (rewrite_projects scope exactProjection b).mp ⟨b,fun _ _ => rfl,model⟩
    exact ⟨c,yes⟩
  · rintro ⟨b,model⟩
    obtain ⟨c,_,yes⟩ := (rewrite_projects scope exactProjection b).mpr ⟨b,fun _ _ => rfl,model⟩
    exact ⟨c,yes⟩

theorem emit_names {labels : Names} {v : Nat} (used : v ∈ (emitParity labels).vars) :
    ∃ i : Fin 6, v = label labels i.val := by
  rw [emitParity,CNF.vars_relabel] at used
  obtain ⟨x,inside,rfl⟩ := List.mem_map.mp used
  exact ⟨⟨x,parity_gadget_scope inside⟩,rfl⟩

theorem rewrite_resources {f : Formula} {hidden labels : Names} (scope : ReplacementScope f hidden labels)
    (rows : 8 ≤ (localRows f hidden).length) (literals : 24 ≤ (localRows f hidden).vars.length) :
    Resources f (rewrite f hidden labels) := by
  have split : (localRows f hidden ++ outsideRows f hidden).Perm f :=
    List.filter_append_perm (TwoTerminal.touches hidden) f
  have rowTotal := split.length_eq
  have literalTotal : (localRows f hidden ++ outsideRows f hidden).vars.length = f.vars.length :=
    (split.flatten.map Prod.fst).length_eq
  have patch := emit_resources labels
  simp only [List.length_append,vars_append] at rowTotal literalTotal
  constructor
  · rw [rewrite,List.length_append,patch.1]
    omega
  · rw [rewrite,vars_append,List.length_append,patch.2]
    omega
  · intro x used
    rw [rewrite,vars_append] at used
    rcases List.mem_append.mp used with patchUsed | keptUsed
    · obtain ⟨i,rfl⟩ := emit_names patchUsed
      exact scope.namesLive i
    · obtain ⟨r,listed,b,hit⟩ := CNF.mem_vars.mp keptUsed
      exact CNF.mem_vars.mpr ⟨r,(mem_outside.mp listed).1,b,hit⟩

theorem rewrite_strict {f : Formula} {hidden labels : Names} (scope : ReplacementScope f hidden labels)
    (rows : 8 ≤ (localRows f hidden).length) (literals : 24 ≤ (localRows f hidden).vars.length)
    {x : Nat} (privateLive : x ∈ f.vars) (removed : x ∈ hidden)
    (away : ∀ i : Fin 6, x ≠ label labels i.val) :
    ParityClosure.measure (rewrite f hidden labels) < ParityClosure.measure f := by
  have resources := rewrite_resources scope rows literals
  have erased : x ∉ (rewrite f hidden labels).vars := by
    intro used
    rw [rewrite,vars_append] at used
    rcases List.mem_append.mp used with inside | outside
    · obtain ⟨i,eq⟩ := emit_names inside
      exact away i eq
    · obtain ⟨r,listed,s,hit⟩ := CNF.mem_vars.mp outside
      exact (mem_outside.mp listed).2 (x,s) hit removed
  have decreases : (rewrite f hidden labels).numVars < f.numVars := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun _ hit => List.mem_toFinset.mpr (resources.names
      (List.mem_toFinset.mp hit)),?_⟩
    intro same
    exact erased (List.mem_toFinset.mp (same.symm ▸ List.mem_toFinset.mpr privateLive))
  have rowSize := resources.rows
  unfold ParityClosure.measure
  omega

attribute [local irreducible] ComputableInPolyTime

theorem rewrite_poly :
    ComputableInPolyTime (fun p : Formula × Names × Names => rewrite p.1 p.2.1 p.2.2)
      (encPair encCNF (encPair (encList encNat) (encList encNat))) encCNF := by
  let K := encList encNat
  let f := fst encCNF (encPair K K)
  let names := snd encCNF (encPair K K)
  exact listAppend' (emit_poly.comp names.snd') (outsideRows_poly.comp (f.prod names.fst'))

private def demoLabels : Names := [0,1,2,3,4,5]
private def demoHidden : Names := [4,5,6]
private def demoRow : Row := [(4,true),(6,true)]
private def demoResidual : Formula := demoRow :: emitParity demoLabels

private theorem demo_scope : ReplacementScope demoResidual demoHidden demoLabels := by
  have labelAt (i : Fin 6) : label demoLabels i.val = i.val := by fin_cases i <;> rfl
  refine ⟨fun i j eq => Fin.ext (by simpa only [labelAt] using eq),?_,?_,?_⟩
  · intro i
    fin_cases i <;> decide
  · decide
  · intro i
    fin_cases i <;> decide

private theorem demo_realizes : RealizesEven demoResidual demoHidden demoLabels := by
  intro a
  change even (portValues demoLabels a) = true ↔
    ∃ b : Nat → Bool, (∀ x ∉ demoHidden, b x = a x) ∧ demoResidual.evalNAE b = true
  constructor
  · intro yes
    obtain ⟨b,off,patchGood⟩ := (emit_off_exact demo_scope a).mp yes
    let c := Function.update b 6 (!(b 4))
    have off6 (x : Nat) (away : x ∉ demoHidden) : x ≠ 6 :=
      fun eq => away (by simp [eq,demoHidden])
    have patch : (emitParity demoLabels).evalNAE c = true := by
      refine (CNF.evalNAE_congr (fun x used => ?_)).trans patchGood
      obtain ⟨i,rfl⟩ := emit_names used
      fin_cases i <;> rfl
    have wire : CNF.evalNAE c [demoRow] = true := by
      cases bit : b 4 <;>
        simp [demoRow,c,Function.update,bit,CNF.evalNAE,Literal.eval]
    exact ⟨c,fun x away => (Function.update_of_ne (off6 x away) _ _).trans (off x away),
      (eval_append [demoRow] (emitParity demoLabels) c).trans (by simp [wire,patch])⟩
  · rintro ⟨b,off,model⟩
    have patch : (emitParity demoLabels).evalNAE b = true := (models_iff ..).mpr (fun r used =>
      (models_iff ..).mp model r (List.mem_cons_of_mem demoRow used))
    exact (emit_off_exact demo_scope a).mpr ⟨b,off,patch⟩

theorem three_private_names_shrink_to_two :
    rewrite demoResidual demoHidden demoLabels = emitParity demoLabels ∧
      ParityClosure.measure (rewrite demoResidual demoHidden demoLabels) < ParityClosure.measure demoResidual ∧
      ((rewrite demoResidual demoHidden demoLabels).NAESatisfiable ↔ demoResidual.NAESatisfiable) := by
  refine ⟨rfl,?_,rewrite_sat demo_scope demo_realizes⟩
  apply rewrite_strict demo_scope (x := 6) (by decide) (by decide) (by decide) (by decide)
  intro i
  fin_cases i <;> decide

#print axioms rewrite_projects
#print axioms rewrite_sat
#print axioms rewrite_resources
#print axioms rewrite_strict
#print axioms rewrite_poly
#print axioms three_private_names_shrink_to_two

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary
