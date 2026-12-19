import ResidualProjectedPinsSharedOracleNative

namespace ProjectionEndpointSummaryPreflight

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch.ProjectedPins
open GuardImplicationTable (Oracle)
open Shared (compatible)

abbrev Lit := Literal Nat

def summarize (o : Oracle) (extra : CNF Nat) : CNF Nat :=
  let active := GuardImplicationTable.vertices extra
  active.flatMap fun x =>
    (active.filter (GuardImplicationTable.path o.2 x)).map fun y => [x.negate,y]

private theorem summarize_mem (o : Oracle) (extra : CNF Nat) (r : Clause Nat) :
    r ∈ summarize o extra ↔ ∃ x y : Lit, x.1 ∈ extra.vars ∧ y.1 ∈ extra.vars ∧
      GuardImplicationTable.path o.2 x y = true ∧ r = [x.negate,y] := by
  simp only [summarize,List.mem_flatMap,List.mem_map,List.mem_filter,GuardImplicationTable.vertices_mem]
  constructor
  · rintro ⟨x,hx,y,⟨hy,p⟩,rfl⟩
    exact ⟨x,y,hx,hy,p,rfl⟩
  · rintro ⟨x,y,hx,hy,p,rfl⟩
    exact ⟨x,hx,y,⟨hy,p⟩,rfl⟩

private theorem literal_twice (l : Lit) : l.negate.negate = l := by
  rcases l with ⟨v,b⟩
  cases b <;> rfl

theorem summarize_preserves {base extra : CNF Nat} (thin : Binary base)
    (live : base.Satisfiable) :
    (base ++ extra).Satisfiable ↔
      (extra ++ summarize (GuardImplicationTable.build base) extra).Satisfiable := by
  let o := GuardImplicationTable.build base
  constructor
  · rintro ⟨a,h⟩
    have both : base.eval a = true ∧ extra.eval a = true := by
      simpa only [CNF.eval_append,Bool.and_eq_true] using h
    obtain ⟨given,added⟩ := both
    refine ⟨a,?_⟩
    rw [CNF.eval_append,Bool.and_eq_true]
    refine ⟨added,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    obtain ⟨x,y,_,_,p,rfl⟩ := (summarize_mem o extra r).mp hr
    apply (Clause.eval_eq_true_iff ..).mpr
    by_cases yes : a x.1 = x.2
    · exact ⟨y,by simp,CNF.eval_of_reach given ((GuardImplicationTable.path_exact base x y).mp p) yes⟩
    · exact ⟨x.negate,by simp,(holds_negate a x).mpr yes⟩
  · rintro ⟨a,h⟩
    have both : extra.eval a = true ∧ (summarize o extra).eval a = true :=
      Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using h)
    let pins : Clause Nat := extra.distinctVars.map fun v => (v,a v)
    have requested {x : Lit} (h : x ∈ pins) : x.1 ∈ extra.vars ∧ a x.1 = x.2 := by
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact ⟨CNF.mem_distinctVars.mp hv,rfl⟩
    have safe {x y : Lit} (hx : x ∈ pins) (hy : y ∈ pins) :
        GuardImplicationTable.path o.2 x y.negate = false := by
      apply Bool.eq_false_iff.mpr
      intro path
      have used := (summarize_mem o extra [x.negate,y.negate]).mpr
        ⟨x,y.negate,(requested hx).1,(requested hy).1,path,rfl⟩
      obtain ⟨z,hz,on⟩ := (Clause.eval_eq_true_iff ..).mp ((CNF.eval_eq_true_iff ..).mp both.2 _ used)
      rcases List.mem_pair.mp hz with rfl | rfl
      · exact (holds_negate a x).mp on (requested hx).2
      · exact (holds_negate a y).mp on (requested hy).2
    have coherent : Shared.check o pins = true := by
      have ok : o.1 = false := Bool.eq_false_iff.mpr (fun no =>
        (GuardImplicationTable.conflict_exact thin).mp no live)
      refine Bool.and_eq_true_iff.mpr ⟨by simp [ok],List.all_eq_true.mpr ?_⟩
      intro x hx
      apply List.all_eq_true.mpr
      intro y hy
      simp only [compatible,GuardImplicationTable.precedes,literal_twice,ok,
        safe hx hx,safe hy hy,safe hx hy]
      decide
    have extendable : viable base pins = true := by
      rw [← Shared.pairwise_extend thin pins]
      exact coherent
    obtain ⟨a',prior,agrees⟩ := (viable_exact thin pins).mp extendable
    have later : extra.eval a' = extra.eval a := by
      apply CNF.eval_congr
      intro v used
      exact agrees (v,a v) (List.mem_map_of_mem (CNF.mem_distinctVars.mpr used))
    exact ⟨a',by simp [CNF.eval_append,prior,later,both.1]⟩

#print axioms summarize_preserves

def detectsConflict (o : Oracle) (extra : CNF Nat) : Bool :=
  o.1 || (GuardImplicationTable.build (extra ++ summarize o extra)).1

theorem detectsConflict_exact {base extra : CNF Nat} (thin : Binary base) (narrow : Binary extra) :
    detectsConflict (GuardImplicationTable.build base) extra = true ↔ ¬ (base ++ extra).Satisfiable := by
  let o := GuardImplicationTable.build base
  by_cases closed : o.1 = true
  · have prior : ¬ base.Satisfiable := (GuardImplicationTable.conflict_exact thin).mp closed
    have joined : ¬ (base ++ extra).Satisfiable := by
      rintro ⟨a,h⟩
      have old : base.eval a = true := (Bool.and_eq_true_iff.mp (by simpa only [CNF.eval_append] using h)).1
      exact prior ⟨a,old⟩
    change (o.1 || _) = true ↔ _
    rw [closed,Bool.true_or]
    exact iff_of_true rfl joined
  · have alive : base.Satisfiable := by
      by_contra no
      exact closed ((GuardImplicationTable.conflict_exact thin).mpr no)
    have small : Binary (extra ++ summarize o extra) := by
      intro r used
      rcases List.mem_append.mp used with prior | learned
      · exact narrow _ prior
      · obtain ⟨_,_,_,_,_,rfl⟩ := (summarize_mem ..).mp learned
        change 2 ≤ 2
        exact le_rfl
    have noConflict : o.1 = false := Bool.eq_false_iff.mpr closed
    have a := GuardImplicationTable.conflict_exact small
    change (GuardImplicationTable.build (extra ++ summarize o extra)).1 = true ↔ _ at a
    change (o.1 || (GuardImplicationTable.build (extra ++ summarize o extra)).1) = true ↔ _
    rw [noConflict,Bool.false_or,a]
    exact not_congr (summarize_preserves thin alive).symm

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

private abbrev O := GuardImplicationTable.encOracle
private abbrev C := encCNF
private abbrev L := CanonicalResidual.BatchBinary.encLit
private abbrev R := CanonicalResidual.BatchBinary.encRow
private abbrev A := encPair O R
private abbrev W := encPair A L

theorem summarize_poly :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => summarize p.1 p.2) (encPair O C) C := by
  let p := fst W L
  let y := snd W L
  let x := p.snd'
  let o := p.fst'.fst'
  let paths := GuardImplicationTable.path_poly.comp (o.snd'.prod (x.prod y))
  let keep := filterWithInput
    (test := fun (p : (Oracle × Clause Nat) × Lit) y => GuardImplicationTable.path p.1.1.2 p.2 y)
    (fst A L).snd' paths
  have neg : ComputableInPolyTime Std.Sat.Literal.negate L L :=
    (fst encNat encBool).prod (bool_not.comp (snd encNat encBool))
  let row := cons' (neg.comp x) (cons' y (const ([] : Clause Nat)))
  let outgoing := mapWithInput (f := fun (p : (Oracle × Clause Nat) × Lit) y => [p.2.negate,y]) keep row
  let all := flatMapWithInput
    (f := fun (p : Oracle × Clause Nat) (x : Lit) =>
      (p.2.filter (GuardImplicationTable.path p.1.2 x)).map fun y => [Std.Sat.Literal.negate x,y])
    (snd O R) outgoing
  exact all.comp ((fst O C).prod (GuardImplicationTable.vertices_poly.comp (snd O C)))

attribute [local irreducible] summarize GuardImplicationTable.build in
theorem detectsConflict_poly :
    ComputableInPolyTime (fun p : Oracle × CNF Nat => detectsConflict p.1 p.2) (encPair O C) encBool := by
  let newRows := listAppend' (snd O C) summarize_poly
  let check := GuardImplicationTable.build_poly.comp newRows
  exact bool_or' (fst O C).fst' check.fst'

#print axioms detectsConflict_exact
#print axioms detectsConflict_poly

end ProjectionEndpointSummaryPreflight
