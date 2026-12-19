import ResidualThreePortSchedule

namespace CanonicalResidual.ThreePortEdges

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Ns := encList N
private abbrev E := encPair N (encPair N N)
private abbrev S := encPair B (encPair B B)
private abbrev A := encOption B
private abbrev Q := encPair S A
private abbrev T := encList S
private abbrev K := encPair E T
private abbrev G := encPair C E
private abbrev P := encPair C Ns
private abbrev O := encPair Ns C

theorem flip_poly : ComputableInPolyTime (fun p : Axis × Phase => flip p.1 p.2) (encPair A S) S := by
  let inp := encPair A S
  let s := snd A S
  let flag := snd inp B
  let q := (fst inp B).snd'
  let a := q.fst'
  let b := q.snd'.fst'
  let c := q.snd'.snd'
  have zero := (bool_not.comp s.fst').prod s.snd'
  have one := a.prod ((bool_not.comp b).prod c)
  have two := a.prod (b.prod (bool_not.comp c))
  have m := optionElimWithInput (body := fun (p : Axis × Phase) d =>
    if d then flip (some true) p.2 else flip (some false) p.2) (fst A S) zero (flag.ite two one)
  exact m.of_enc_eq (fun ⟨d,p⟩ => by cases d with | none => rfl | some b => cases b <;> rfl)

private theorem covers_poly : ComputableInPolyTime covers T B := by
  let inp := encPair T S
  let membership := contains (fst T S) (snd T S)
  let origin := fst inp A
  let adjacent := flip_poly.comp ((snd inp A).prod origin.snd')
  have around := anyWithInput (test := fun (p : Table × Phase) d => p.1.contains (flip d p.2))
    (const (encOut := encList A) axes) (contains origin.fst' adjacent)
  exact allWithInput (test := fun (bad : Table) p => !(bad.contains p) || axes.any (fun d => bad.contains (flip d p)))
    (const (encOut := T) phases) (bool_or' (bool_not.comp membership) around)

theorem blocked_poly : ComputableInPolyTime (fun p : Table × Edge => blocked p.1 p.2) (encPair T Q) B := by
  let bad := fst T Q
  let edge := snd T Q
  let adjacent := flip_poly.comp (edge.snd'.prod edge.fst')
  exact bool_and' (contains bad edge.fst') (contains bad adjacent)

theorem denial_poly : ComputableInPolyTime (fun p : Ports × Edge => denial p.1 p.2) (encPair E Q) R := by
  let I := encPair E Q
  let e := fst E Q
  let p := (snd E Q).fst'
  let axis := (snd E Q).snd'
  let x := e.fst'.prod (bool_not.comp p.fst')
  let y := e.snd'.fst'.prod (bool_not.comp p.snd'.fst')
  let z := e.snd'.snd'.prod (bool_not.comp p.snd'.snd')
  let zero := cons' y (cons' z (const []))
  let one := cons' x (cons' z (const []))
  let two := cons' x (cons' y (const []))
  have m := optionElimWithInput (body := fun (p : Ports × Edge) d =>
    if d then denial p.1 (p.2.1,some true) else denial p.1 (p.2.1,some false))
    axis zero ((snd I B).ite (two.comp (fst I B)) (one.comp (fst I B)))
  exact m.of_enc_eq (fun ⟨e,p,d⟩ => by cases d with | none => rfl | some b => cases b <;> rfl)

theorem summary_poly : ComputableInPolyTime (fun p : Ports × Table => summary p.1 p.2) K C := by
  let test := blocked_poly.comp ((fst K Q).snd'.prod (snd K Q))
  have chosen := filterWithInput (test := fun (p : Ports × Table) q => blocked p.2 q)
    (const (encOut := encList Q) edges) test
  exact mapWithInput (f := fun (p : Ports × Table) q => denial p.1 q)
    chosen (denial_poly.comp ((fst K Q).fst'.prod (snd K Q)))

private theorem restrict_poly :
    ComputableInPolyTime (fun p : (CNF Nat × Ports) × Phase => p.1.1.restrictList (pins p.1.2 p.2))
      (encPair G S) C := by
  let source := fst G S
  let e := source.snd'
  let p := snd G S
  let atX := TwoTerminal.restrict_poly.comp (source.fst'.prod (e.fst'.prod p.fst'))
  let atY := TwoTerminal.restrict_poly.comp (atX.prod (e.snd'.fst'.prod p.snd'.fst'))
  exact TwoTerminal.restrict_poly.comp (atY.prod (e.snd'.snd'.prod p.snd'.snd'))

theorem rejected_poly : ComputableInPolyTime (fun p : CNF Nat × Ports => rejected p.1 p.2) G T :=
  filterWithInput (test := fun (p : CNF Nat × Ports) s => Probe.scan 3 (p.1.restrictList (pins p.2 s)))
    (const (encOut := T) phases) ((Probe.scan_poly 3).comp restrict_poly)

set_option maxHeartbeats 1200000 in
theorem check_poly : ComputableInPolyTime (fun p : CNF Nat × Ports => check p.1 p.2) G (encOption C) := by
  have ready : ComputableInPolyTime (fun p : CNF Nat × Ports => (p.2,rejected p.1 p.2)) G K :=
    (snd C E).prod rejected_poly
  have finish : ComputableInPolyTime (fun p : Ports × Table => if covers p.2 then some (summary p.1 p.2) else none)
      K (encOption C) := (covers_poly.comp (snd E T)).ite ((optionSome C).comp summary_poly) (const none)
  exact (finish.comp ready).of_enc_eq (fun _ => rfl)

theorem boundary_poly : ComputableInPolyTime (fun p : CNF Nat × Names => boundary p.1 p.2) P Ns := by
  let live := (CNF.computableInPolyTime_distinctVars N).comp (fst C Ns)
  exact filterWithInput (test := fun (p : CNF Nat × Names) v => !p.2.contains v) live
    (bool_not.comp (contains (fst P N).snd' (snd P N)))

theorem asPorts_poly : ComputableInPolyTime asPorts Ns (encOption E) := by
  have enough := beq (length_list N) (const (encOut := U) 3)
  have slot (i : Nat) := listGetDWithInput (id' (encIn := Ns)) (const (encOut := U) i) (0 : Nat)
  exact enough.ite ((optionSome E).comp ((slot 0).prod ((slot 1).prod (slot 2)))) (const none)

private theorem rowInside_poly :
    ComputableInPolyTime (fun p : CNF Nat × Clause Nat => rowInside p.1 p.2) (encPair C R) Ns := by
  let I := encPair C R
  let live := (CNF.computableInPolyTime_distinctVars N).comp (fst C R)
  let keys := (map (fst N B)).comp (fst I N).snd'
  exact filterWithInput (test := fun (p : CNF Nat × Clause Nat) v => (p.2.map Prod.fst).contains v)
    live (contains keys (snd I N))

theorem candidates_poly : ComputableInPolyTime candidates C (encList Ns) := by
  let raw := mapWithInput (f := rowInside) id' rowInside_poly
  let good := filter (beq (length_list N) (const (encOut := U) 3))
  exact (AutarkyProfile.dedup_poly Ns).comp (good.comp raw)

set_option maxHeartbeats 600000 in
theorem offer_poly : ComputableInPolyTime (fun p : CNF Nat × Names => offer p.1 p.2) P (encOption O) := by
  let border := asPorts_poly.comp boundary_poly
  have query : ComputableInPolyTime (fun p : (CNF Nat × Names) × Ports => (p.1.1,p.2)) (encPair P E) G :=
    (fst P E).fst'.prod (snd P E)
  have machine := check_poly.comp query
  have checked : ComputableInPolyTime (fun p : (CNF Nat × Names) × Ports => check p.1.1 p.2)
      (encPair P E) (encOption C) := by simpa only [Function.comp_def] using machine
  let pack := (fst (encPair P E) C).fst'.snd'.prod (snd (encPair P E) C)
  have body := optionMapWithInput (f := fun (p : (CNF Nat × Names) × Ports) s => (p.1.2,s)) checked pack
  have localOffer := optionElimWithInput (body := fun (p : CNF Nat × Names) e =>
    (check p.1 e).map fun s => (p.2,s)) border (const (encOut := encOption O) none) body
  have data := TwoTerminal.localRows_poly.prod (snd C Ns)
  refine (localOffer.comp data).of_enc_eq (fun p => ?_)
  cases h : asPorts (boundary (TwoTerminal.localRows p.1 p.2) p.2) <;> simp [offer,h]

theorem first_poly : ComputableInPolyTime first C (encOption O) := by
  let single := cons' (snd P O) (const (encOut := encList O) [])
  have list := optionElimWithInput (body := fun (_ : CNF Nat × Names) q => [q]) offer_poly (const []) single
  have toList : ComputableInPolyTime (fun p : CNF Nat × Names => (offer p.1 p.2).toList) P (encList O) :=
    list.of_enc_eq (fun p => by cases offer p.1 p.2 <;> rfl)
  have pass := flatMapWithInput (f := fun (f : CNF Nat) i => (offer f i).toList) candidates_poly toList
  exact listHead?WithInput pass

private theorem replace_poly : ComputableInPolyTime (fun p : CNF Nat × Offer => replace p.1 p.2) (encPair C O) C := by
  let info := snd C O
  let kept := TwoTerminal.outsideRows_poly.comp ((fst C O).prod info.fst')
  exact listAppend' kept info.snd'

theorem step_poly : ComputableInPolyTime step C C := by
  let stopped := bool_not.comp (optionIsSome LowDegreeProjection.pick_poly)
  let frozen := bool_not.comp (optionIsSome LowDegreePair.first_poly)
  have old : ComputableInPolyTime oldStopped C B := by
    exact (bool_and' stopped frozen).of_enc_eq (fun f => by
      cases h : LowDegreeProjection.pick f <;> cases j : LowDegreePair.first f <;> simp [oldStopped,h,j])
  have fresh := optionElimWithInput (body := replace) first_poly id' replace_poly
  exact old.ite fresh LowDegreePair.step_poly

private def growth (f : CNF Nat) : Nat := 12 * (16 * (C f).length + 21)

private theorem name_bits {f : CNF Nat} {v : Nat} (hv : v ∈ f.distinctVars) : (N v).length ≤ (C f).length := by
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
  have cap : (C added).length ≤ growth original := new.trans (by simp only [growth]; omega)
  rw [eq]
  change (encList R (retained ++ added)).length ≤ _
  rw [encList_append,List.length_append]
  exact Nat.add_le_add old cap

theorem prepare_poly : ComputableInPolyTime prepare C C := by
  let count := (length_list N).comp (CNF.computableInPolyTime_distinctVars N)
  have grows : PolyBounded (fun f : CNF Nat => (C f).length) growth :=
    (PolyBounded.const 12).mul (((PolyBounded.const 16).mul .self).add (.const 21))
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

theorem run_preserves_pair {f : CNF Nat} {b : Bool} (old : LowDegreePair.run f = some b) : run f = some b := by
  let g := SingletonScope.normalize f
  have prev : BinaryInterface.widthCheck (LowDegreePair.prepare g) = true := by
    cases h : BinaryInterface.widthCheck (LowDegreePair.prepare g) with
    | false => simp [LowDegreePair.run,g,h] at old
    | true => rfl
  have binary : BinaryInterface.widthCheck (prepare g) = true :=
    (BinaryInterface.widthCheck_iff _).mpr (prepare_binary_from_pair ((BinaryInterface.widthCheck_iff _).mp prev))
  have new : run f = some (TwoSAT.solve (prepare g)) := by simp [run,g,binary]
  have same := Bool.eq_iff_iff.mpr ((run_exact new).trans (LowDegreePair.run_exact old).symm)
  rw [new,same]

theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  have width : ComputableInPolyTime BinaryInterface.widthCheck C B := computableInPolyTime_all_length_le 2
  have finish := width.ite ((optionSome B).comp TwoSAT.computableInPolyTime_solve) (const none)
  exact finish.comp (prepare_poly.comp SingletonScope.normalize_poly)

end CanonicalResidual.ThreePortEdges
