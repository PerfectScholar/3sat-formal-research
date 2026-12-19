import ResidualScopedComponentProjection

namespace CanonicalResidual.ScopedComponentProjection

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TwoTerminal (Names Ends Region)
open ScopedParallelProjection (Problem)

private abbrev C := encCNF
private abbrev N := encNat
private abbrev U := encUnary
private abbrev Ns := encList N
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev E := encPair N N
private abbrev G := encPair E Ns
private abbrev P := encPair C Ns
private abbrev Q := encPair P Ns

private theorem strip_poly :
    ComputableInPolyTime (fun p : Names × Clause Nat => strip p.1 p.2) (encPair Ns R) R := by
  have found := contains (fst (encPair Ns R) L).fst' (snd (encPair Ns R) L).fst'
  exact filterWithInput (snd Ns R) (bool_not.comp found)

theorem stripped_poly : ComputableInPolyTime stripped P C := by
  have code := strip_poly.comp ((fst P R).snd'.prod (snd P R))
  exact mapWithInput (f := fun (p : Problem) r => strip p.2 r) (fst C Ns) code

theorem components_poly : ComputableInPolyTime components P (encList Ns) :=
  ProjectionWidth.Component.zones_poly.comp stripped_poly

private theorem scoped_names_poly :
    ComputableInPolyTime (fun p : CNF Nat × Names => p.1.distinctVars.filter p.2.contains) P Ns := by
  let read := (CNF.computableInPolyTime_distinctVars N).comp (fst C Ns)
  exact filterWithInput read (contains (fst P N).snd' (snd P N))

theorem boundary_poly :
    ComputableInPolyTime (fun p : Problem × Names => boundary p.1 p.2) Q Ns := by
  let p := fst P Ns
  let seen := snd P Ns
  let rows := TwoTerminal.localRows_poly.comp (p.fst'.prod seen)
  exact scoped_names_poly.comp (rows.prod p.snd')

private theorem fill_poly : ComputableInPolyTime (fun p : Names × Names => fill p.1 p.2) (encPair Ns Ns) Ns := by
  let I := encPair Ns Ns
  have extra := filterWithInput (test := fun (p : Names × Names) v => !p.1.contains v)
    (snd Ns Ns) (bool_not.comp (contains (fst I N).fst' (snd I N)))
  exact listAppend' (fst Ns Ns) extra

private theorem firstTwo_poly : ComputableInPolyTime firstTwo Ns (encOption E) := by
  have enough := unary_le' (const 2) (length_list N)
  have first := listGetDWithInput (id' (encIn := Ns)) (const (encOut := U) 0) (0 : Nat)
  have second := listGetDWithInput (id' (encIn := Ns)) (const (encOut := U) 1) (0 : Nat)
  have machine := enough.ite ((optionSome E).comp (first.prod second)) (const none)
  apply machine.of_enc_eq
  intro xs
  cases xs with
  | nil => rfl
  | cons x tail =>
    cases tail with
    | nil => rfl
    | cons y tail => simp [firstTwo,List.getD_eq_getElem?_getD]

private theorem choose_poly :
    ComputableInPolyTime (fun p : Names × Names => choose p.1 p.2) (encPair Ns Ns) (encOption E) := by
  have cap := unary_le' ((length_list N).comp (fst Ns Ns)) (const 2)
  refine (cap.ite (firstTwo_poly.comp fill_poly) (const none)).of_enc_eq fun x => ?_
  by_cases h : x.1.length ≤ 2 <;> simp [choose,h]

theorem offer_poly (k : Nat) :
    ComputableInPolyTime (fun p : Problem × Names => offer k p.1 p.2) Q (encOption G) := by
  let p := fst P Ns
  let vars := snd P Ns
  have cap := unary_le' ((length_list N).comp vars) (const k)
  have ends := choose_poly.comp (boundary_poly.prod (scoped_names_poly.comp p))
  have someRegion := (optionSome G).comp ((snd Q E).prod (fst Q E).snd')
  have ready := optionElimWithInput (body := fun (x : Problem × Names) e => some (e,x.2))
    ends (const none) someRegion
  refine (cap.ite ready (const none)).of_enc_eq fun x => ?_
  by_cases h : x.2.length ≤ k
  · cases hc : choose (boundary x.1 x.2) (livePorts x.1) <;>
      unfold livePorts at hc <;> simp [offer,livePorts,h,hc]
  · simp [offer,h]

theorem discover_poly (k : Nat) : ComputableInPolyTime (discover k) P (encList G) := by
  have one := cons' (snd Q G) (const (encOut := encList G) [])
  have list := optionElimWithInput (body := fun (_ : Problem × Names) q => [q])
    (offer_poly k) (const []) one
  have toList : ComputableInPolyTime (fun x : Problem × Names => (offer k x.1 x.2).toList) Q (encList G) :=
    list.of_enc_eq (fun x => by cases offer k x.1 x.2 <;> rfl)
  have run := flatMapWithInput (f := fun (p : Problem) (s : Names) => (offer k p s).toList) components_poly toList
  exact run.of_enc_eq (fun _ => by rw [discover,List.filterMap_eq_flatMap_toList])

theorem prepare_poly (k : Nat) : ComputableInPolyTime (prepare k) P C :=
  (ParallelProjection.project_poly k).comp ((fst C Ns).prod (discover_poly k))

theorem summary_count (k : Nat) (p : Problem) : (discover k p).length ≤ p.1.numVars := by
  have components : (components p).length ≤ (stripped p).distinctVars.length := by
    exact (List.dedup_sublist _).length_le.trans_eq (List.length_map _)
  have sub : (stripped p).distinctVars ⊆ p.1.distinctVars := fun _ h => (mem_stripped.mp h).1
  rw [← CNF.length_distinctVars]
  exact (List.length_filterMap_le ..).trans
    (components.trans ((CNF.nodup_distinctVars _).length_le_of_subset sub))

theorem output_length (k : Nat) (p : Problem) :
    (prepare k p).length ≤ p.1.length + 4 * p.1.numVars := by
  have bound := ParallelProjection.project_length k (assemble k p)
  have outside : (TwoTerminal.outsideRows p.1 (ParallelProjection.interiors (discover k p))).length ≤
      p.1.length := List.length_filter_le ..
  exact bound.trans (Nat.add_le_add outside (Nat.mul_le_mul_left 4 (summary_count k p)))

def run (k : Nat) (p : Problem) : Option Bool :=
  let projected := prepare k p
  if BinaryInterface.widthCheck projected then some (TwoSAT.solve projected) else none

theorem prepare_sat (k : Nat) (p : Problem) : (prepare k p).Satisfiable ↔ p.1.Satisfiable := by
  constructor
  · rintro ⟨a,m⟩
    obtain ⟨w,_,hw⟩ := (prepare_exact k p a).mp m
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,(prepare_exact k p w).mpr ⟨w,fun _ _ => rfl,hw⟩⟩

theorem run_exact {k : Nat} {p : Problem} {b : Bool} (reply : run k p = some b) :
    b = true ↔ p.1.Satisfiable := by
  cases w : BinaryInterface.widthCheck (prepare k p) with
  | false => simp [run,w] at reply
  | true =>
    have eq : TwoSAT.solve (prepare k p) = b := by simpa [run,w] using reply
    rw [← eq,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT]
    exact (and_iff_right ((BinaryInterface.widthCheck_iff _).mp w)).trans (prepare_sat k p)

theorem run_finishes (k : Nat) (p : Problem) : (run k p).isSome = true ↔ ScopedParallelProjection.Covered k p := by
  rw [← width_iff,← BinaryInterface.widthCheck_iff]
  cases w : BinaryInterface.widthCheck (prepare k p) <;> simp [run,w]

theorem run_agrees (k : Nat) (p : Problem) : run k p = ScopedParallelProjection.run k p := by
  cases fresh : run k p with
  | none =>
    cases old : ScopedParallelProjection.run k p with
    | none => rfl
    | some b =>
      have cov := (ScopedParallelProjection.finishes_iff_covered k p).mp (by simp [old])
      have impossible := (run_finishes k p).mpr cov
      simp [fresh] at impossible
  | some b =>
    have cov := (run_finishes k p).mp (by simp [fresh])
    have old := ScopedParallelProjection.run_of_covered cov
    have same := Bool.eq_iff_iff.mpr ((run_exact fresh).trans (ScopedParallelProjection.run_exact old).symm)
    rw [old,same]

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) P (encOption encBool) := by
  have bw : ComputableInPolyTime BinaryInterface.widthCheck C encBool := computableInPolyTime_all_length_le 2
  have finish := bw.ite ((optionSome encBool).comp TwoSAT.computableInPolyTime_solve) (const none)
  exact finish.comp (prepare_poly k)

def runAutomatic (k : Nat) (f : CNF Nat) : Option Bool := run k (f,ScopedParallelProjection.binaryScope f)

theorem automatic_agrees (k : Nat) (f : CNF Nat) :
    runAutomatic k f = ScopedParallelProjection.runAutomatic k f := run_agrees k _

theorem automatic_poly (k : Nat) : ComputableInPolyTime (runAutomatic k) C (encOption encBool) :=
  (run_poly k).comp (id'.prod ScopedParallelProjection.binaryScope_poly)

end CanonicalResidual.ScopedComponentProjection
