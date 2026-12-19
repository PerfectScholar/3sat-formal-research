import ResidualLowDegreePairSchedule

namespace CanonicalResidual.LowDegreePair

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names Region)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev B := encBool
private abbrev E := encPair N N
private abbrev G := encPair E Ns
private abbrev V := encPair N Ns

private theorem ports_poly : ComputableInPolyTime (fun p : Names × Nat => ports p.1 p.2) (encPair Ns N) Ns := by
  let input := encPair Ns N
  exact filterWithInput (test := fun (p : Names × Nat) x => x != p.2) (fst Ns N)
    (bool_not.comp (beq (snd input N) (fst input N).snd'))

private theorem proposal_poly :
    ComputableInPolyTime (fun p : (Nat × Names) × Nat => proposal p.1.1 p.1.2 p.2) (encPair V N) G := by
  let pivot := (fst V N).fst'
  let mate := snd V N
  let ps := ports_poly.comp ((fst V N).snd'.prod mate)
  let left := listGetDWithInput ps (const (encOut := U) 0) (0 : Nat)
  let right := listGetDWithInput ps (const (encOut := U) 1) (0 : Nat)
  exact (left.prod right).prod (cons' pivot (cons' mate (const [])))

private theorem offers_poly : ComputableInPolyTime (fun p : Nat × Names => offers p.1 p.2) V (encList G) := by
  let ns := snd N Ns
  let enough := beq ((length_list N).comp ns) (const (encOut := U) 3)
  exact enough.ite (mapWithInput (f := fun (p : Nat × Names) w => proposal p.1 p.2 w) ns proposal_poly) (const [])

theorem candidates_poly : ComputableInPolyTime candidates C (encList G) := by
  have scan := offers_poly.comp ((snd C N).prod SingletonScope.neighbors_poly)
  exact flatMapWithInput (f := fun (f : CNF Nat) v => offers v (SingletonScope.neighbors f v))
    (CNF.computableInPolyTime_distinctVars N) scan

theorem first_poly : ComputableInPolyTime first C (encOption G) :=
  findWithInput (test := TwoTerminal.valid 2) candidates_poly (TwoTerminal.valid_poly 2)

private theorem pairStep_poly : ComputableInPolyTime pairStep C C :=
  optionElimWithInput (body := fun (f : CNF Nat) (q : Region) => TwoTerminal.reduceAt 2 f q.1 q.2)
    first_poly id' (TwoTerminal.reduceAt_poly 2)

theorem step_poly : ComputableInPolyTime step C C := by
  have machine := optionElimWithInput (body := fun (f : CNF Nat) (_ : Nat) => LowDegreeProjection.step f)
    LowDegreeProjection.pick_poly pairStep_poly (LowDegreeProjection.step_poly.comp (fst C N))
  exact machine.of_enc_eq (fun f => by cases h : LowDegreeProjection.pick f <;> simp [step,h])

private def growth (f : CNF Nat) : Nat := 4 * (16 * (C f).length + 21)

private theorem name_bits {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) :
    (N v).length ≤ (C f).length := by
  obtain ⟨r,hr,b,hl⟩ := CNF.mem_vars.mp (CNF.mem_distinctVars.mp hv)
  calc
    _ ≤ (L (v,b)).length := length_le_encPair_left N B _
    _ ≤ (R r).length := SizedListEncoding.length_elem_le r _ hl
    _ ≤ (C f).length := SizedListEncoding.length_elem_le (encL := encList R) f r hr

private theorem step_bits {original f : CNF Nat} (active : f.distinctVars ⊆ original.distinctVars) :
    (C (step f)).length ≤ (C f).length + growth original := by
  obtain ⟨retained,added,eq,sub,count,small⟩ := step_shape f
  have old : (C retained).length ≤ (C f).length := length_encList_sublist R sub
  have rows (r : Clause Nat) (hr : r ∈ added) : (R r).length ≤ 2 * (4 * (C original).length + 5) := by
    have lit (l : Literal Nat) (hl : l ∈ r) : (L l).length ≤ 2 * (C original).length + 2 := by
      have reached : l.1 ∈ (step f).distinctVars :=
        CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,eq ▸ List.mem_append.mpr (.inr hr),l.2,hl⟩)
      have bits := name_bits (active (step_vars f reached))
      change (encPair N B l).length ≤ _
      rw [length_encPair]
      simp only [encBool_apply,List.length_singleton]
      omega
    exact (length_encList_le L r lit).trans ((Nat.mul_le_mul_right _ (small r hr)).trans (by omega))
  have new := (length_encList_le R added rows).trans (Nat.mul_le_mul_right _ count)
  have cap : (C added).length ≤ growth original := by
    exact new.trans (by simp only [growth]; omega)
  rw [eq]
  change (encList R (retained ++ added)).length ≤ _
  rw [encList_append,List.length_append]
  exact Nat.add_le_add old cap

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

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  let r := prepare (SingletonScope.normalize f)
  cases w : BinaryInterface.widthCheck r with
  | false => simp [run,r,w] at hit
  | true =>
    have eq : TwoSAT.solve r = b := by simpa [run,r,w] using hit
    rw [← eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact (and_iff_right ((BinaryInterface.widthCheck_iff _).mp w)).trans
      ((prepare_sat _).trans (exists_congr (fun a => by rw [SingletonScope.normalize_eval])))

theorem run_preserves_single {f : CNF Nat} {b : Bool} (old : LowDegreeProjection.run f = some b) :
    run f = some b := by
  let g := SingletonScope.normalize f
  have prev : BinaryInterface.widthCheck (LowDegreeProjection.prepare g) = true := by
    cases h : BinaryInterface.widthCheck (LowDegreeProjection.prepare g) with
    | false => simp [LowDegreeProjection.run,g,h] at old
    | true => rfl
  have binary : BinaryInterface.widthCheck (prepare g) = true :=
    (BinaryInterface.widthCheck_iff _).mpr (prepare_binary_from_single ((BinaryInterface.widthCheck_iff _).mp prev))
  have new : run f = some (TwoSAT.solve (prepare g)) := by simp [run,g,binary]
  have same := Bool.eq_iff_iff.mpr ((run_exact new).trans (LowDegreeProjection.run_exact old).symm)
  rw [new,same]

theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  have width : ComputableInPolyTime BinaryInterface.widthCheck C B := computableInPolyTime_all_length_le 2
  have finish := width.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)
  exact finish.comp (prepare_poly.comp SingletonScope.normalize_poly)

end CanonicalResidual.LowDegreePair
