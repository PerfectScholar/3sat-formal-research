import ResidualColourNeighbourhoodBoundaryNAEAffineGuideReducedComponentsReduction

namespace CanonicalResidual.PhaseJoin.AffineRows.PivotReduction

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 22500
set_option maxHeartbeats 8000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev K := encNames
private abbrev E := encEqn
private abbrev G := encSystem
private abbrev J := encPair N E
private abbrev Js := encList J
private abbrev S := encPair Js G
private abbrev Args := encPair (encPair K S) N

private theorem clear_poly :
    ComputableInPolyTime (fun x : ((List Nat × Nat) × Eqn) × Eqn =>
      clear x.1.1.1 x.1.1.2 x.1.2 x.2) (encPair (encPair (encPair K N) E) E) E := by
  let ctx := encPair (encPair K N) E
  let arg := fst ctx E
  let source := snd ctx E
  have vars : ComputableInPolyTime (fun e : Eqn => e.vars) E K := encAffineEquation_vars_polyTime N id'
  let selected := contains (vars.comp source) arg.fst'.snd'
  let add := plus_poly.comp (arg.fst'.fst'.prod (source.prod arg.snd'))
  exact selected.ite add source

theorem step_poly :
    ComputableInPolyTime (fun x : (List Nat × State) × Nat => step x.1.1 x.1.2 x.2) Args S := by
  let raw := (fst (encPair K S) N).snd'
  let v := snd (encPair K S) N
  have vars : ComputableInPolyTime (fun e : Eqn => e.vars) E K := encAffineEquation_vars_polyTime N id'
  have pivot := findWithInput
    (test := fun (x : (List Nat × State) × Nat) e => e.vars.contains x.2)
    raw.snd' (contains (vars.comp (snd Args E)) (v.comp (fst Args E)))
  let Pk := encPair Args E
  let ctx := fst Args E
  let pivotRow := snd Args E
  let header := (fst (encPair K S) N).fst'.prod v
  let qp := fst Pk J
  let orig := snd Pk J
  have clears := clear_poly.comp (((header.comp ctx).prod pivotRow).comp qp |>.prod orig.snd')
  let rewriteRows := mapWithInput
    (f := fun (x : ((List Nat × State) × Nat) × Eqn) (q : Pivot) =>
      (q.1,clear x.1.1.1 x.1.2 x.2 q.2))
    (raw.fst'.comp ctx) (orig.fst'.prod clears)
  let head := (v.comp ctx).prod pivotRow
  let pending := AffineRows.step_poly.comp (((fst (encPair K S) N).fst'.prod raw.snd').prod v)
  have machine := optionElimWithInput (body := fun x p =>
    ((x.2,p) :: x.1.2.1.map (fun q => (q.1,clear x.1.1 x.2 p q.2)),AffineRows.step x.1.1 x.2 x.1.2.2))
    pivot raw ((cons' head rewriteRows).prod (pending.comp ctx))
  exact machine.of_enc_eq (fun x => by
    cases h : x.1.2.2.find? (fun e => e.vars.contains x.2) <;> simp only [step,h,Option.elim_none,Option.elim_some])

private theorem state_size {ns : List Nat} {s : State} (ok : Valid ns s) :
    (S s).length ≤ 2 * (ns.length * (12 * (K ns).length + 13)) + 1 +
      s.2.length * (4 * (K ns).length + 5) := by
  have sizeOne (p : Pivot) (used : p ∈ s.1) : (J p).length ≤ 6 * (K ns).length + 6 := by
    have eqScope : AffineRows.Board ns [p.2] := fun e he => List.mem_singleton.mp he ▸ ok.chosen p used
    have eqBits := (length_le_encList_of_mem E (show p.2 ∈ [p.2] from List.mem_cons_self)).trans
      (board_size eqScope)
    have nameBits := length_le_encList_of_mem N ((ok.chosen p used).subset (ok.own p used))
    change (N p.1).length ≤ (K ns).length at nameBits
    change (E p.2).length ≤ 1 * (4 * (K ns).length + 5) at eqBits
    rw [length_encPair]
    omega
  have left : (Js s.1).length ≤ ns.length * (12 * (K ns).length + 13) := by
    have bound := length_encList_le J s.1 sizeOne
    rw [show 2 * (6 * (K ns).length + 6) + 1 = 12 * (K ns).length + 13 by omega] at bound
    exact bound.trans (Nat.mul_le_mul_right _ (pivot_count ok))
  have right : (G s.2).length ≤ s.2.length * (4 * (K ns).length + 5) := board_size ok.pending
  rw [length_encPair]
  omega

theorem reduce_poly : ComputableInPolyTime reduce G S := by
  let names := labels_poly
  let rows := length_list E
  let namesCount := (length_list N).comp names
  have count : PolyBounded (fun g : Equations => (G g).length) (fun g => g.length) := by
    change PolyBounded (fun g : Equations => (encList E g).length) (fun g => g.length)
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using rows.polyBounded_length
  have cols : PolyBounded (fun g : Equations => (G g).length) (fun g => (XORSAT.labels g).length) := by
    simpa only [encUnary_apply,List.length_replicate,Function.comp_apply] using namesCount.polyBounded_length
  let width := names.polyBounded_length
  have cap := (((PolyBounded.const 2).mul (cols.mul (((PolyBounded.const 12).mul width).add (.const 13)))).add (.const 1)).add
    (count.mul (((PolyBounded.const 4).mul width).add (.const 5)))
  let inv (g : Equations) (_ : List Nat) (s : State) := Valid (XORSAT.labels g) s ∧ s.2.length ≤ g.length
  exact (foldlWith_spec (step := step) names names
    ((const ([] : List Pivot)).prod (normalize_poly.comp (names.prod id'))) step_poly inv
    (fun g => ⟨valid_init ..,normalize_length ..⟩)
    (fun g _ s v _ h => ⟨step_valid (XORSAT.nodup_labels g) h.1 v,
      (pending_count _ s v).trans h.2⟩) cap
    (fun g _ s _ h => (state_size h.1).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.2) _))).1

theorem reduced_equations_poly : ComputableInPolyTime (fun g => equations (reduce g)) G G :=
  (listAppend' ((map (snd N E)).comp (fst Js G)) (snd Js G)).comp reduce_poly

#print axioms step_poly
#print axioms reduce_poly
#print axioms reduced_equations_poly

end CanonicalResidual.PhaseJoin.AffineRows.PivotReduction
