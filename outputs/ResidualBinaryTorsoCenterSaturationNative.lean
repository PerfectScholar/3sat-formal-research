import ResidualBinaryTorsoCenterSaturation

namespace CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PinSummary.ExteriorScope

private abbrev N := encNat
private abbrev B := encBool
private abbrev L := encPair N B
private abbrev R := encList L
private abbrev C := encList R
private abbrev E := encPair N N
private abbrev Q := encPair C E
private abbrev T := GuardImplicationTable.encOracle
private abbrev D := encPair C T
private abbrev S := encPair B C

private theorem cons_bits {α : Type} (enc : α ↪ List Bool) (a : α) (l : List α) :
    (encList enc (a :: l)).length = (2 * (enc a).length + 1) + (encList enc l).length := by
  simp [encList_cons,length_frame]

private theorem singleton_bits {α : Type} (enc : α ↪ List Bool) (a : α) :
    (encList enc [a]).length = 2 * (enc a).length + 1 := by
  simp only [cons_bits,encList_nil,List.length_nil,Nat.add_zero]

private theorem append_bits {α : Type} (enc : α ↪ List Bool) (l r : List α) :
    (encList enc (l ++ r)).length = (encList enc l).length + (encList enc r).length := by
  rw [encList_append,List.length_append]

private theorem replacement_bits {p : Pins} (order : p.1 ≤ p.2) {r : Clause Nat}
    (on : CenterContraction.touches p r = true) (b : Bool) :
    (R ((p.1,b) :: remainder p r)).length ≤ (R r).length := by
  obtain ⟨l,hl,near⟩ := List.any_eq_true.mp on
  have pin : l.1 = p.1 ∨ l.1 = p.2 := by simpa [Bool.or_eq_true] using near
  let gone := r.filter (fun x => !outside p x)
  have saved : l ∈ gone := by
    refine List.mem_filter.mpr ⟨hl,?_⟩
    rcases pin with x | x <;> simp [outside,x]
  have pays : (R [l]).length ≤ (R gone).length := length_encList_sublist L (List.singleton_sublist.mpr saved)
  have parts : (R (remainder p r ++ gone)).length = (R r).length := by
    rw [length_encList,length_encList]
    exact ((List.filter_append_perm (outside p) r).map _).sum_eq
  have name : p.1 ≤ l.1 := pin.elim (fun eq => eq.symm.le) (fun eq => eq.symm ▸ order)
  have size := length_encNat_mono name
  have cheaper : (L (p.1,b)).length ≤ (L l).length := by
    change (encPair encNat encBool (p.1,b)).length ≤ (encPair encNat encBool l).length
    simp only [length_encPair,encBool_apply,List.length_singleton]
    omega
  have accounted : (R (remainder p r)).length + (R gone).length = (R r).length :=
    (append_bits L (remainder p r) gone).symm.trans parts
  have paid : 2 * (L l).length + 1 ≤ (R gone).length := (singleton_bits L l).symm ▸ pays
  calc
    _ = 2 * (L (p.1,b)).length + 1 + (R (remainder p r)).length := cons_bits L _ _
    _ ≤ _ := by omega

private theorem output_bits {p : Pins} (order : p.1 ≤ p.2) (r : Clause Nat) :
    (C (output p p.1 r)).length ≤ (C [r]).length := by
  by_cases on : CenterContraction.touches p r = true
  · have lowPays := replacement_bits order on false
    have highPays := replacement_bits order on true
    cases low : CenterContraction.hit p (false,true) r <;> cases high : CenterContraction.hit p (true,false) r <;>
      simp only [output,on,low,high,Bool.false_eq_true,ite_false,ite_true,singleton_bits,encList_nil,List.length_nil] <;>
      omega
  · simp [output,on]

theorem merge_bits (q : Query) (order : q.2.1 ≤ q.2.2) : (C (merge q)).length ≤ (C q.1).length := by
  have go (f : CNF Nat) : (C (f.flatMap (output q.2 q.2.1))).length ≤ (C f).length := by
    induction f with
    | nil => rfl
    | cons r rs ih =>
      have price : (C (output q.2 q.2.1 r)).length ≤ 2*(R r).length+1 :=
        (output_bits order r).trans_eq (singleton_bits R r)
      rw [List.flatMap_cons,append_bits,cons_bits]
      exact Nat.add_le_add price ih
  exact go q.1

theorem step_bits (f : CNF Nat) : (C (step f)).length ≤ (C f).length := by
  cases h : pick f with
  | none => simp [step,h]
  | some p => simpa [step,h] using merge_bits (f,p) (pick_spec h).2.1.le

theorem tick_bits (s : State) : (S (tick s)).length ≤ (S s).length := by
  rcases s with ⟨done,f⟩
  cases done with
  | true => exact le_rfl
  | false =>
    have eq := congrArg (fun g : CNF Nat => (C g).length) (tick_projection (false,f) (by simp)).1
    simpa only [S,length_encPair,encBool_apply,List.length_singleton,eq] using
      Nat.add_le_add_left (step_bits f) 3

theorem run_bits (f : CNF Nat) : (C (run f)).length ≤ (C f).length := by
  have go (k : Nat) : (C (step^[k] f)).length ≤ (C f).length := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => rw [Function.iterate_succ_apply']; exact (step_bits _).trans ih
  simpa only [run_projection] using go f.distinctVars.length

attribute [local irreducible] ComputableInPolyTime in
theorem merge_poly : ComputableInPolyTime merge Q C := by
  let A := encPair E N
  let H := encPair A C
  let p := snd C E
  have ready : ComputableInPolyTime (fun q : Query => ((q.2,q.2.1),q.1)) Q H :=
    (p.prod p.fst').prod (fst C E)
  have emit := CenterSelector.output_poly.comp ((fst H R).fst'.prod (snd H R))
  exact (flatMapWithInput (f := fun (input : (Pins × Nat) × CNF Nat) r => output input.1.1 input.1.2 r)
    (snd A C) emit).comp ready

attribute [local irreducible] ComputableInPolyTime encPair encList in
theorem certified_poly : ComputableInPolyTime (fun p : BinaryGuard.Prepared × Pins => certified p.1 p.2) (encPair D E) B := by
  let front := fst D E
  let p := snd D E
  let raw := CenterContraction.has_guard_poly.comp (front.fst'.prod p)
  let swap := CenterContraction.has_guard_poly.comp (front.fst'.prod (p.snd'.prod p.fst'))
  let binary := BinaryGuard.excludes_equal_poly.comp (front.snd'.prod p)
  exact bool_and' (binary_lt.comp p) (bool_or' (bool_or' binary raw) swap)

theorem pick_poly : ComputableInPolyTime pick C (encOption E) :=
  (findWithInput (test := certified) (TwoCut.candidates_poly.comp (fst C T)) certified_poly).comp BinaryGuard.prepare_poly

attribute [local irreducible] merge pick ComputableInPolyTime encPair encList in
theorem tick_poly : ComputableInPolyTime tick S S := by
  let f := snd B C
  let change := (const false (encOut := B)).prod (merge_poly.comp ((fst S E).snd'.prod (snd S E)))
  have work := optionElimWithInput (body := fun (s : State) p => (false,merge (s.2,p)))
    (pick_poly.comp f) ((const true (encOut := B)).prod f) change
  exact (fst B C).ite id' work

theorem run_poly : ComputableInPolyTime run C C := by
  let count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have follow := iterate_of_bounded_growth (encIn := C) (encState := S)
    count ((const false (encOut := B)).prod (id' (encIn := C)))
    tick_poly (growth := 0) (fun s => by simpa only [Nat.add_zero] using tick_bits s)
  exact follow.snd'

theorem solve_poly : ComputableInPolyTime solve C (encOption B) :=
  Mixed.orElse_poly (Articulation.Contraction.Sweep.solve_poly.comp run_poly) BinaryGuard.solve_poly

end CanonicalResidual.BinaryTorsoPath.TwoCut.CenterSelector.Saturation
