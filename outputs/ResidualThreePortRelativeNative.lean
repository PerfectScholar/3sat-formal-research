import ResidualThreePortRelativeSchedule

namespace CanonicalResidual.ThreePortRelative

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names)
open ThreePortEdges (Ports Phase Axis Edge Table Offer)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev B := encBool
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev Ns := encList N
private abbrev E := encPair N (encPair N N)
private abbrev S := encPair B (encPair B B)
private abbrev A := encOption B
private abbrev Q := encPair S A
private abbrev T := encList S
private abbrev TT := encPair T T
private abbrev K := encPair E TT
private abbrev G := encPair C E
private abbrev H := encPair C G
private abbrev V := encPair C (encPair E T)
private abbrev P := encPair C Ns
private abbrev O := encPair Ns C
private abbrev D := encPair C P

private theorem needed_poly : ComputableInPolyTime (fun p : Table × Table => needed p.1 p.2) TT T :=
  filterWithInput (test := fun (p : Table × Table) t => !p.2.contains t) (fst T T)
    (bool_not.comp (contains (fst TT S).snd' (snd TT S)))

private theorem covered_poly : ComputableInPolyTime (fun p : Table × Table => covered p.1 p.2) TT B := by
  let I := encPair TT S
  let base := fst I A
  let neighbor := ThreePortEdges.flip_poly.comp ((snd I A).prod base.snd')
  have any := anyWithInput (test := fun (p : (Table × Table) × Phase) d => p.1.2.contains (ThreePortEdges.flip d p.2))
    (const (encOut := encList A) ThreePortEdges.axes) (contains base.fst'.snd' neighbor)
  exact allWithInput (test := fun (p : Table × Table) t =>
    ThreePortEdges.axes.any (fun d => p.2.contains (ThreePortEdges.flip d t))) (fst T T) any

private theorem useEdge_poly : ComputableInPolyTime (fun p : (Table × Table) × Edge => useEdge p.1.1 p.1.2 p.2)
    (encPair TT Q) B := by
  let set := fst TT Q
  let edge := snd TT Q
  let partner := ThreePortEdges.flip_poly.comp (edge.snd'.prod edge.fst')
  exact bool_and' (ThreePortEdges.blocked_poly.comp (set.snd'.prod edge))
    (bool_or' (contains set.fst' edge.fst') (contains set.fst' partner))

theorem summary_poly : ComputableInPolyTime (fun p : Ports × Table × Table => summary p.1 p.2.1 p.2.2) K C := by
  let key := fst K Q
  let edge := snd K Q
  have selected := filterWithInput (test := fun (p : Ports × Table × Table) q => useEdge p.2.1 p.2.2 q)
    (const (encOut := encList Q) ThreePortEdges.edges) (useEdge_poly.comp (key.snd'.prod edge))
  exact mapWithInput (f := fun (p : Ports × Table × Table) q => ThreePortEdges.denial p.1 q)
    selected (ThreePortEdges.denial_poly.comp (key.fst'.prod edge))

set_option maxHeartbeats 600000 in
theorem summarize_poly : ComputableInPolyTime (fun p : Ports × Table × Table => summarize p.1 p.2.1 p.2.2)
    K (encOption C) := by
  have data : ComputableInPolyTime (fun p : Ports × Table × Table => (p.1,needed p.2.1 p.2.2,p.2.1 ++ p.2.2)) K K :=
    (fst E TT).prod ((needed_poly.prod (listAppend' (fst T T) (snd T T))).comp (snd E TT))
  have finish := (covered_poly.comp (snd E TT)).ite ((optionSome C).comp summary_poly) (const none)
  exact (finish.comp data).of_enc_eq (fun _ => rfl)

theorem ignored_poly : ComputableInPolyTime (fun p : CNF Nat × Ports => ignored p.1 p.2) G T := by
  let g := fst G S
  let pinned := ProjectionWidth.RelativeBorder.pin_poly.comp (g.fst'.prod (g.snd'.prod (snd G S)))
  have binary : ComputableInPolyTime ProjectionWidth.HornHull.isBinary R B := unary_le' (length_list L) (const 2)
  have query : ComputableInPolyTime (fun p : (CNF Nat × Ports) × Phase => frame p.1.1 p.1.2 p.2) (encPair G S) C :=
    (filter binary).comp pinned
  exact filterWithInput (test := fun (p : CNF Nat × Ports) t => !TwoSAT.solve (frame p.1 p.2 t))
    (const (encOut := T) ThreePortEdges.phases) (bool_not.comp (TwoSAT.computableInPolyTime_solve.comp query))

theorem rejectedActive_poly : ComputableInPolyTime (fun p : CNF Nat × Ports × Table => rejectedActive p.1 p.2.1 p.2.2) V T := by
  let base := fst V S
  let phase := snd V S
  let pinned := ProjectionWidth.RelativeBorder.pin_poly.comp (base.fst'.prod (base.snd'.fst'.prod phase))
  let ignoredPhase := contains base.snd'.snd' phase
  let scan := (Probe.scan_poly 3).comp pinned
  exact filterWithInput (test := fun (p : CNF Nat × Ports × Table) t =>
    if p.2.2.contains t then false else Probe.scan 3 (BorderFrame p.1 p.2.1 t))
    (const (encOut := T) ThreePortEdges.phases) (ignoredPhase.ite (const false) scan)

set_option maxHeartbeats 600000 in
theorem check_poly : ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Ports => check p.1 p.2.1 p.2.2) H (encOption C) := by
  let rest := snd C G
  have data : ComputableInPolyTime (fun p : CNF Nat × CNF Nat × Ports => (p.1,p.2.2,ignored p.2.1 p.2.2)) H V :=
    (fst C G).prod (rest.snd'.prod (ignored_poly.comp rest))
  let context := snd C (encPair E T)
  have joined := context.fst'.prod (rejectedActive_poly.prod context.snd')
  exact ((summarize_poly.comp joined).comp data).of_enc_eq (fun _ => rfl)

set_option maxHeartbeats 700000 in
theorem offer_poly : ComputableInPolyTime (fun p : CNF Nat × Names => offer p.1 p.2) P (encOption O) := by
  have data : ComputableInPolyTime (fun p : CNF Nat × Names =>
      (TwoTerminal.localRows p.1 p.2,TwoTerminal.outsideRows p.1 p.2,p.2)) P D :=
    TwoTerminal.localRows_poly.prod (TwoTerminal.outsideRows_poly.prod (snd C Ns))
  let payload := fst D E
  let border := ThreePortEdges.asPorts_poly.comp (ThreePortEdges.boundary_poly.comp ((fst C P).prod (snd C P).snd'))
  have query : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat × Names) × Ports => (p.1.1,p.1.2.1,p.2))
      (encPair D E) H := payload.fst'.prod (payload.snd'.fst'.prod (snd D E))
  have trial := check_poly.comp query
  have checked : ComputableInPolyTime (fun p : (CNF Nat × CNF Nat × Names) × Ports => check p.1.1 p.1.2.1 p.2)
      (encPair D E) (encOption C) := by simpa only [Function.comp_def] using trial
  let pack := (fst (encPair D E) C).fst'.snd'.snd'.prod (snd (encPair D E) C)
  have body := optionMapWithInput (f := fun (p : (CNF Nat × CNF Nat × Names) × Ports) s => (p.1.2.2,s)) checked pack
  have launch := optionElimWithInput (body := fun (p : CNF Nat × CNF Nat × Names) e =>
    (check p.1 p.2.1 e).map fun s => (p.2.2,s)) border (const (encOut := encOption O) none) body
  refine (launch.comp data).of_enc_eq (fun p => ?_)
  cases h : ThreePortEdges.asPorts (ThreePortEdges.boundary (TwoTerminal.localRows p.1 p.2) p.2) <;>
    simp [offer,h]

theorem first_poly : ComputableInPolyTime first C (encOption O) := by
  let single := cons' (snd P O) (const (encOut := encList O) [])
  have list := optionElimWithInput (body := fun (_ : CNF Nat × Names) q => [q]) offer_poly (const []) single
  have toList : ComputableInPolyTime (fun p : CNF Nat × Names => (offer p.1 p.2).toList) P (encList O) :=
    list.of_enc_eq (fun p => by cases offer p.1 p.2 <;> rfl)
  have pass := flatMapWithInput (f := fun (f : CNF Nat) i => (offer f i).toList) ThreePortEdges.candidates_poly toList
  exact listHead?WithInput pass

private theorem replace_poly : ComputableInPolyTime (fun p : CNF Nat × Offer => replace p.1 p.2) (encPair C O) C := by
  let info := snd C O
  let kept := TwoTerminal.outsideRows_poly.comp ((fst C O).prod info.fst')
  exact listAppend' kept info.snd'

theorem step_poly : ComputableInPolyTime step C C := by
  let stopped := bool_not.comp (optionIsSome LowDegreeProjection.pick_poly)
  let frozen := bool_not.comp (optionIsSome LowDegreePair.first_poly)
  have old : ComputableInPolyTime ThreePortEdges.oldStopped C B := by
    exact (bool_and' stopped frozen).of_enc_eq (fun f => by
      cases h : LowDegreeProjection.pick f <;> cases j : LowDegreePair.first f <;> simp [ThreePortEdges.oldStopped,h,j])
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
  if BinaryInterface.widthCheck residual then some (TwoSAT.solve residual) else ThreePortEdges.run f

private theorem narrow_exact {f : CNF Nat} (w : BinaryInterface.widthCheck (prepare (SingletonScope.normalize f)) = true) :
    TwoSAT.solve (prepare (SingletonScope.normalize f)) = true ↔ f.Satisfiable := by
  rw [TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
  exact (and_iff_right ((BinaryInterface.widthCheck_iff _).mp w)).trans
    ((prepare_sat _).trans (exists_congr (fun a => by rw [SingletonScope.normalize_eval])))

theorem run_exact {f : CNF Nat} {b : Bool} (hit : run f = some b) : b = true ↔ f.Satisfiable := by
  let residual := prepare (SingletonScope.normalize f)
  cases width : BinaryInterface.widthCheck residual with
  | false => exact ThreePortEdges.run_exact (by simpa [run,residual,width] using hit)
  | true =>
    have eq : TwoSAT.solve residual = b := by simpa [run,residual,width] using hit
    rw [← eq]
    exact narrow_exact width

theorem run_preserves_absolute {f : CNF Nat} {b : Bool} (prior : ThreePortEdges.run f = some b) : run f = some b := by
  let residual := prepare (SingletonScope.normalize f)
  cases width : BinaryInterface.widthCheck residual with
  | false => simpa [run,residual,width] using prior
  | true =>
    have same := Bool.eq_iff_iff.mpr ((narrow_exact width).trans (ThreePortEdges.run_exact prior).symm)
    simp [run,residual,width,same]

theorem run_poly : ComputableInPolyTime run C (encOption B) := by
  let prep := prepare_poly.comp SingletonScope.normalize_poly
  let data := (id' (encIn := C)).prod prep
  have width : ComputableInPolyTime BinaryInterface.widthCheck C B := computableInPolyTime_all_length_le 2
  have decideCore := ((optionSome B).comp TwoSAT.computableInPolyTime_solve).comp (snd C C)
  have fallback := ThreePortEdges.run_poly.comp (fst C C)
  exact ((width.comp (snd C C)).ite decideCore fallback).comp data

end CanonicalResidual.ThreePortRelative
