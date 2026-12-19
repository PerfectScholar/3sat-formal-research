import ResidualLowDegreeSchedule

namespace CanonicalResidual.LowDegreeProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names localRows outsideRows)
open SingletonScope (neighbors low)
open UniformAutarky (read)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev BB := encPair B B
private abbrev P := encPair C N

private theorem pins_poly :
    ComputableInPolyTime (fun p : Names × (Bool × Bool) => pins p.1 p.2) (encPair Ns BB) R := by
  let names := fst Ns BB
  let signs := snd Ns BB
  let size := (length_list N).comp names
  let first := (listGetDWithInput names (const (encOut := encUnary) 0) (0 : Nat)).prod signs.fst'
  let second := (listGetDWithInput names (const (encOut := encUnary) 1) (0 : Nat)).prod signs.snd'
  let one := cons' first (const [])
  let two := cons' first (cons' second (const []))
  refine ((unary_le' (const 2) size).ite two ((unary_le' (const 1) size).ite one (const []))).of_enc_eq ?_
  rintro ⟨xs,b,c⟩
  cases xs with
  | nil => rfl
  | cons x tail =>
    cases tail with
    | nil => rfl
    | cons y rest => simp [pins,List.getD_eq_getElem?_getD]

private theorem evalRow_poly :
    ComputableInPolyTime (fun p : Clause Nat × Clause Nat => p.2.eval (read p.1)) (encPair R R) B := by
  let P := encPair R R
  let state := fst P L
  let lit := snd P L
  have value := UniformAutarky.read_poly.comp (state.fst'.prod lit.fst')
  exact anyWithInput (test := fun (p : Clause Nat × Clause Nat) (l : Literal Nat) => l.eval (read p.1))
    (snd R R) (beq value lit.snd')

private theorem evalCNF_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => p.1.eval (read p.2)) (encPair C R) B := by
  let Q := encPair C R
  exact allWithInput (test := fun (p : CNF Nat × Clause Nat) r => r.eval (read p.2)) (fst C R)
    (evalRow_poly.comp ((fst Q R).snd'.prod (snd Q R)))

private theorem admits_poly :
    ComputableInPolyTime (fun p : Input × Clause Nat => admits p.1.1 p.1.2 p.2) (encPair P R) B := by
  let source := fst P R
  let input := snd P R
  have atBit (b : Bool) := evalCNF_poly.comp (source.fst'.prod (cons' (source.snd'.prod (const b)) input))
  exact bool_or' (atBit false) (atBit true)

private theorem localPart_poly :
    ComputableInPolyTime (fun p : Input => localRows p.1 [p.2]) P C :=
  TwoTerminal.localRows_poly.comp ((fst C N).prod (cons' (snd C N) (const [])))

theorem summary_poly : ComputableInPolyTime summary P C := by
  let S := encPair P Ns
  have split : ComputableInPolyTime (fun p : Input => ((localRows p.1 [p.2],p.2),neighbors p.1 p.2)) P S :=
    (localPart_poly.prod (snd C N)).prod SingletonScope.neighbors_poly
  have pin := pins_poly.comp ((fst S BB).snd'.prod (snd S BB))
  have phases := mapWithInput (f := fun (p : Input × Names) b => pins p.2 b)
    (const (encOut := encList BB) TwoTerminal.bits) pin
  have rejected := filterWithInput (test := fun (p : Input × Names) ps => !admits p.1.1 p.1.2 ps) phases
    (bool_not.comp (admits_poly.comp ((fst S R).fst'.prod (snd S R))))
  have reverse : ComputableInPolyTime (PropagationRepair.opposite (V := Nat)) L L :=
    (fst N B).prod (bool_not.comp (snd N B))
  exact ((map (map reverse)).comp rejected).comp split

theorem eliminate_poly : ComputableInPolyTime eliminate P C :=
  listAppend' (TwoTerminal.outsideRows_poly.comp ((fst C N).prod (cons' (snd C N) (const [])))) summary_poly

theorem pick_poly : ComputableInPolyTime pick C (encOption N) := by
  have test := unary_le' ((length_list N).comp SingletonScope.neighbors_poly) (const 2)
  exact findWithInput (test := low) (CNF.computableInPolyTime_distinctVars N) test

theorem step_poly : ComputableInPolyTime step C C :=
  optionElimWithInput (body := fun (f : CNF Nat) v => eliminate (f,v)) pick_poly id' eliminate_poly

private def growth (f : CNF Nat) : Nat := 4 * (16 * (C f).length + 21)

private theorem name_bits {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) :
    (N v).length ≤ (C f).length := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  calc
    _ ≤ (L (v,b)).length := length_le_encPair_left N B _
    _ ≤ (R r).length := SizedListEncoding.length_elem_le r _ hl
    _ ≤ (C f).length := SizedListEncoding.length_elem_le (encL := encList R) f r hr

private theorem neighbor_live {p : Input} {v : Nat} (present : v ∈ neighbors p.1 p.2) :
    v ∈ p.1.distinctVars := by
  obtain ⟨_,r,hr,_,used⟩ := SingletonScope.neighbors_mem.mp present
  obtain ⟨⟨w,b⟩,hl,eq⟩ := DistinctSupports.support_mem.mp used
  change w = v at eq
  subst w
  exact CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,hr,b,hl⟩)

private theorem summary_bits {original : CNF Nat} {p : Input} (active : p.1.distinctVars ⊆ original.distinctVars) :
    (C (summary p)).length ≤ growth original := by
  have rows (r : Clause Nat) (hr : r ∈ summary p) :
      (R r).length ≤ 2 * (4 * (C original).length + 5) := by
    have bounds := summary_row hr
    have lit (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 2 * (C original).length + 2 := by
      have names := name_bits (active (neighbor_live (bounds.2 l hl)))
      change (encPair N B l).length ≤ _
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    have cap := length_encList_le L r lit
    exact cap.trans ((Nat.mul_le_mul_right _ bounds.1).trans (by omega))
  have total := length_encList_le R (summary p) rows
  exact total.trans (by simpa only [growth,show
    2 * (2 * (4 * (C original).length + 5)) + 1 = 16 * (C original).length + 21 by omega]
    using (Nat.mul_le_mul_right (2 * (2 * (4 * (C original).length + 5)) + 1) (summary_count p)))

private theorem step_bits {original f : CNF Nat} (active : f.distinctVars ⊆ original.distinctVars) :
    (C (step f)).length ≤ (C f).length + growth original := by
  cases h : pick f with
  | none => simp [step,h]
  | some v =>
    have old : (C (outsideRows f [v])).length ≤ (C f).length :=
      length_encList_sublist R List.filter_sublist
    have new := summary_bits (p := (f,v)) active
    simp only [step,h,Option.elim_some,eliminate,encCNF,encList_append,List.length_append] at *
    exact Nat.add_le_add old new

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  let count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have grows : PolyBounded (fun f : CNF Nat => (C f).length) growth :=
    (PolyBounded.const 4).mul (((PolyBounded.const 16).mul .self).add (.const 21))
  exact (iterate_spec count id' step_poly
    (fun f i g => g.distinctVars ⊆ f.distinctVars ∧ (C g).length ≤ (C f).length + i * growth f)
    (fun f => ⟨fun _ h => h,by simp⟩)
    (fun f i g _ h => ⟨fun _ v => h.1 (step_vars g v),by
      simpa only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] using
        (step_bits h.1).trans (Nat.add_le_add_right h.2 (growth f))⟩)
    (PolyBounded.self.add (count.polyBounded.mul grows))
    (fun _ _ _ hi h => h.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _))).1

def run (f : CNF Nat) : Option Bool :=
  let residual := prepare (SingletonScope.normalize f)
  if BinaryInterface.widthCheck residual then some (TwoSAT.solve residual) else none

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) :
    b = true ↔ f.Satisfiable := by
  let r := prepare (SingletonScope.normalize f)
  cases w : BinaryInterface.widthCheck r with
  | false => simp [run,r,w] at hit
  | true =>
    have eq : TwoSAT.solve r = b := by simpa [run,r,w] using hit
    rw [← eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact (and_iff_right ((BinaryInterface.widthCheck_iff _).mp w)).trans
      ((prepare_sat _).trans (exists_congr (fun a => by rw [SingletonScope.normalize_eval])))

theorem run_preserves_singleton {f : CNF Nat} {b : Bool} (old : SingletonScope.run f = some b) :
    run f = some b := by
  have condition : SingletonScope.Criterion (SingletonScope.normalize f) :=
    (SingletonScope.clean_finishes_iff (SingletonScope.normalize_clean f)).mp (by
      change (SingletonScope.run f).isSome = true
      simp [old])
  let r := prepare (SingletonScope.normalize f)
  have binary : BinaryInterface.widthCheck r = true :=
    (BinaryInterface.widthCheck_iff _).mpr (prepares_criterion condition)
  have new : run f = some (TwoSAT.solve r) := by simp [run,r,binary]
  have same := Bool.eq_iff_iff.mpr ((run_exact new).trans (SingletonScope.run_exact old).symm)
  rw [new,same]

theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  have width : ComputableInPolyTime BinaryInterface.widthCheck C B := computableInPolyTime_all_length_le 2
  have finish := width.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)
  exact finish.comp (prepare_poly.comp SingletonScope.normalize_poly)

end CanonicalResidual.LowDegreeProjection
