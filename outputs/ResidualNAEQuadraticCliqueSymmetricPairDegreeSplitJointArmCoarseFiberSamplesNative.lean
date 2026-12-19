import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSecant
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberRangeNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

def SampleBound (cap lim : Nat) : FiberSamples → Prop
  | none => True
  | some xs => xs.length≤cap ∧ ∀ x∈xs,x.natAbs≤lim

theorem sample_bound_mono {cap a b : Nat} {xs : FiberSamples} (h : SampleBound cap a xs) (le : a≤b) :
    SampleBound cap b xs := by
  cases xs with
  | none => trivial
  | some xs => exact ⟨h.1,fun x hx => (h.2 x hx).trans le⟩

theorem sample_merge_bound {cap lim : Nat} {a b : FiberSamples}
    (ha : SampleBound cap lim a) (hb : SampleBound cap lim b) :
    SampleBound cap lim (mergeFiberSamples cap a b) := by
  cases a with
  | none => trivial
  | some a =>
    cases b with
    | none => trivial
    | some b =>
      change SampleBound cap lim (if (a++b).dedup.length≤cap then some (a++b).dedup else none)
      split
      next h =>
        refine ⟨h,?_⟩
        intro x hx
        rw [List.mem_dedup,List.mem_append] at hx
        rcases hx with left | right
        · exact ha.2 x left
        · exact hb.2 x right
      next => trivial

theorem sample_shift_bound {cap lim : Nat} {a : FiberSamples} (w : Int) (h : SampleBound cap lim a) :
    SampleBound cap (lim+w.natAbs) (shiftFiberSamples w a) := by
  cases a with
  | none => trivial
  | some xs =>
    refine ⟨by simpa using h.1,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact (Int.natAbs_add_le y w).trans (Nat.add_le_add_right (h.2 y hy) _)

theorem fiber_sample_run_bound (cap : Nat) (keys : List Int) (vs : List JointPoint) (q : Int) :
    SampleBound cap (jointRadius vs) (fiberSampleLookup (fiberSampleRun cap keys vs) q) := by
  induction vs generalizing q with
  | nil =>
    rw [fiberSampleRun,fiberSampleStart,fiber_sample_lookup_table]
    by_cases key : q∈keys
    · rw [ite_eq_left key]
      by_cases zero : q=0
      · rw [ite_eq_left zero]
        by_cases h : 1≤cap <;> simp [h,SampleBound,jointRadius]
      · simp [zero,SampleBound]
    · simp [key,SampleBound]
  | cons v vs ih =>
    rw [fiberSampleRun,fiberSampleUpdate,fiber_sample_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem]
      have rad : jointRadius (v::vs)=max v.1.natAbs v.2.natAbs+jointRadius vs := rfl
      have b : jointRadius vs+v.2.natAbs≤jointRadius (v::vs) := by rw [rad]; omega
      exact sample_merge_bound (sample_bound_mono (ih q) (by omega))
        (sample_merge_bound (sample_bound_mono (sample_shift_bound v.2 (ih (q-v.1))) b)
          (sample_bound_mono (sample_shift_bound (-v.2) (ih (q+v.1))) (by simpa using b)))
    · simp [mem,SampleBound]

theorem sample_table_row_lookup (keys : List Int) (f : Int→FiberSamples) {row : Int×FiberSamples}
    (mem : row∈fiberSampleTable keys f) : fiberSampleLookup (fiberSampleTable keys f) row.1=row.2 := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
  rw [fiber_sample_lookup_table,ite_eq_left hq]

theorem sample_run_row_lookup (cap : Nat) (keys : List Int) (vs : List JointPoint) {row : Int×FiberSamples}
    (mem : row∈fiberSampleRun cap keys vs) : fiberSampleLookup (fiberSampleRun cap keys vs) row.1=row.2 := by
  cases vs <;> exact sample_table_row_lookup _ _ mem

def sampleRowGuard (cap lim : Nat) (row : Int×FiberSamples) : Bool :=
  match row.2 with
  | none => true
  | some xs => decide (xs.length≤cap) && xs.all (fun x => decide (x.natAbs≤lim))

theorem sample_row_guard_iff (cap lim : Nat) (row : Int×FiberSamples) :
    sampleRowGuard cap lim row=true ↔ SampleBound cap lim row.2 := by
  rcases row with ⟨q, _ | xs⟩
  · simp [sampleRowGuard,SampleBound]
  · simp [sampleRowGuard,SampleBound,Bool.and_eq_true,List.all_eq_true]

abbrev SampleBudget := (Nat×List Int)×Nat
abbrev SampleRunState := Option FiberSampleTable

def boundedSampleStep (ctx : SampleBudget) (st : SampleRunState) (v : JointPoint) : SampleRunState :=
  st.bind fun table =>
    let out := fiberSampleUpdate ctx.1.1 ctx.1.2 v table
    if out.all (sampleRowGuard ctx.1.1 ctx.2) then some out else none

def boundedSampleRun (p : SampleBudget×List JointPoint) : SampleRunState :=
  p.2.foldr (fun v st => boundedSampleStep p.1 st v) (some (fiberSampleStart p.1.1.1 p.1.1.2))

theorem bounded_sample_run_exact (cap lim : Nat) (keys : List Int) (vs : List JointPoint)
    (bound : jointRadius vs≤lim) :
    boundedSampleRun (((cap,keys),lim),vs)=some (fiberSampleRun cap keys vs) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have rad : jointRadius (v::vs)=max v.1.natAbs v.2.natAbs+jointRadius vs := rfl
    have tail := ih (by omega)
    unfold boundedSampleRun at tail ⊢
    rw [List.foldr_cons,tail]
    have all : (fiberSampleUpdate cap keys v (fiberSampleRun cap keys vs)).all (sampleRowGuard cap lim)=true := by
      apply List.all_eq_true.mpr
      intro row mem
      have fact := fiber_sample_run_bound cap keys (v::vs) row.1
      rw [sample_run_row_lookup cap keys (v::vs) mem] at fact
      exact (sample_row_guard_iff _ _ _).mpr (sample_bound_mono fact bound)
    simp [boundedSampleStep,all,fiberSampleRun]

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev O := encOption Is
private abbrev Row := encPair I O
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev X := encPair U (encPair O O)
private abbrev C := encPair (encPair U Is) V
private abbrev Up := encPair C Tab
private abbrev M := encPair (encPair U Is) N
private abbrev S := encPair (encPair M OT) V
private abbrev K := encPair M Vs

theorem merge_fiber_samples_poly :
    ComputableInPolyTime (fun p : Nat×(FiberSamples×FiberSamples) => mergeFiberSamples p.1 p.2.1 p.2.2) X O := by
  let ctx := fst X Is
  let xs := snd X Is
  let frame := fst (encPair X Is) Is
  let ys := snd (encPair X Is) Is
  let combined := (CanonicalResidual.AutarkyProfile.dedup_poly I).comp
    (listAppend' frame.snd' ys)
  let size := (length_list I).comp combined
  let cap := frame.fst'.fst'
  let test := unary_le' size cap
  let both := test.ite ((optionSome Is).comp combined) (const none)
  have innerBody : ComputableInPolyTime (fun p : ((Nat×(FiberSamples×FiberSamples))×List Int)×List Int =>
      let zs := (p.1.2++p.2).dedup
      if zs.length≤p.1.1.1 then some zs else none) (encPair (encPair X Is) Is) O :=
    (both.of_enc_eq (fun p => by simp))
  have next := optionElimWithInput (body := fun p ys =>
      let zs := (p.2++ys).dedup
      if zs.length≤p.1.1 then some zs else none)
    ctx.snd'.snd' (const none) innerBody
  have inner : ComputableInPolyTime (fun p : (Nat×(FiberSamples×FiberSamples))×List Int =>
      mergeFiberSamples p.1.1 (some p.2) p.1.2.2) (encPair X Is) O :=
    next.of_enc_eq (fun p => by cases p.1.2.2 <;> simp [mergeFiberSamples])
  have result := optionElimWithInput (body := fun p xs => mergeFiberSamples p.1 (some xs) p.2.2)
    (snd U (encPair O O)).fst' (const (encOut := O) none) inner
  exact result.of_enc_eq (fun p => by cases p.2.1 <;> simp [mergeFiberSamples])

theorem shift_fiber_samples_poly :
    ComputableInPolyTime (fun p : Int×FiberSamples => shiftFiberSamples p.1 p.2) (encPair I O) O := by
  let Q := encPair I O
  let ctx := fst (encPair Q Is) I
  let row := snd (encPair Q Is) I
  let w := ctx.fst'.fst'
  have body : ComputableInPolyTime (fun p : (Int×FiberSamples)×List Int => p.2.map fun x => x+p.1.1)
      (encPair Q Is) Is :=
    mapWithInput (f := fun (p : (Int×FiberSamples)×List Int) x => x+p.1.1)
    (snd Q Is) (intBin_add' row w)
  have mapped : ComputableInPolyTime (fun p : (Int×FiberSamples)×List Int => some (p.2.map fun x => x+p.1.1))
      (encPair Q Is) O := (optionSome Is).comp body
  exact (optionElimWithInput (body := fun (p : Int×FiberSamples) xs => some (xs.map fun x=>x+p.1))
    (snd I O) (const (encOut := O) none) mapped).of_enc_eq
    (fun p => by cases p.2 <;> simp [shiftFiberSamples])

theorem fiber_sample_lookup_poly :
    ComputableInPolyTime (fun p : FiberSampleTable×Int => fiberSampleLookup p.1 p.2) (encPair Tab I) O := by
  let Q := encPair Tab I
  let found := findWithInput (test := fun (p : FiberSampleTable×Int) r => r.1==p.2)
    (fst Tab I) (beq (snd Q Row).fst' (fst Q Row).snd')
  exact (optionElimWithInput (body := fun (_ : FiberSampleTable×Int) row => row.2)
    found (const (encOut := O) (some [])) (snd Q Row).snd').of_enc_eq
      (fun p => by unfold fiberSampleLookup; cases p.1.find? (fun e => e.1==p.2) <;> rfl)

theorem fiber_sample_start_poly :
    ComputableInPolyTime (fun p : Nat×List Int => fiberSampleStart p.1 p.2) (encPair U Is) Tab := by
  let Q := encPair U Is
  let cap := (fst Q I).fst'
  let q := snd Q I
  let z := (unary_le' (const 1) cap).ite (const (encOut := O) (some [0])) (const none)
  let entry := q.prod ((beq q (const 0)).ite z (const (encOut := O) (some [])))
  exact (mapWithInput (f := fun (p : Nat×List Int) q =>
    (q,if q=0 then if 1≤p.1 then some [0] else none else some [])) (snd U Is)
      (entry.of_enc_eq (fun p => by simp))).of_enc_eq (fun p => rfl)

theorem fiber_sample_update_poly :
    ComputableInPolyTime (fun p : ((Nat×List Int)×JointPoint)×FiberSampleTable =>
      fiberSampleUpdate p.1.1.1 p.1.1.2 p.1.2 p.2) Up Tab := by
  let env := fst Up I
  let key := snd Up I
  let old := env.snd'
  let v := env.fst'.snd'
  let cap := env.fst'.fst'.fst'
  let same := fiber_sample_lookup_poly.comp (old.prod key)
  let left := fiber_sample_lookup_poly.comp (old.prod (intBin_sub' key v.fst'))
  let right := fiber_sample_lookup_poly.comp (old.prod (intBin_add' key v.fst'))
  let low := shift_fiber_samples_poly.comp (v.snd'.prod left)
  let high := shift_fiber_samples_poly.comp ((intBin_neg.comp v.snd').prod right)
  let merged := merge_fiber_samples_poly.comp (cap.prod (low.prod high))
  let combine := merge_fiber_samples_poly.comp (cap.prod (same.prod merged))
  exact mapWithInput (f := fun (p : ((Nat×List Int)×JointPoint)×FiberSampleTable) q =>
    (q,mergeFiberSamples p.1.1.1 (fiberSampleLookup p.2 q)
      (mergeFiberSamples p.1.1.1 (shiftFiberSamples p.1.2.2 (fiberSampleLookup p.2 (q-p.1.2.1)))
        (shiftFiberSamples (-p.1.2.2) (fiberSampleLookup p.2 (q+p.1.2.1))))))
    (fst C Tab).fst'.snd' (key.prod combine)

theorem sample_row_guard_poly :
    ComputableInPolyTime (fun p : (Nat×Nat)×(Int×FiberSamples) => sampleRowGuard p.1.1 p.1.2 p.2)
      (encPair (encPair U N) Row) B := by
  let Q := encPair (encPair U N) Row
  let env := fst Q Is
  let xs := snd Q Is
  let cap := env.fst'.fst'
  let count := unary_le' ((length_list I).comp xs) cap
  have all := allWithInput (test := fun (p : ((Nat×Nat)×(Int×FiberSamples))×List Int) x =>
      decide (x.natAbs≤p.1.1.2)) xs
    (binary_le' (intBin_natAbs.comp (snd (encPair Q Is) I)) (env.fst'.snd'.comp (fst (encPair Q Is) I)))
  exact (optionElimWithInput (body := fun (p : (Nat×Nat)×(Int×FiberSamples)) xs =>
    decide (xs.length≤p.1.1) && xs.all (fun x=>decide (x.natAbs≤p.1.2)))
    (snd (encPair U N) Row).snd' (const true) (bool_and' count all)).of_enc_eq
      (fun p => by cases h : p.2.2 <;> simp [sampleRowGuard,h])

theorem bounded_sample_step_poly :
    ComputableInPolyTime (fun p : (SampleBudget×SampleRunState)×JointPoint => boundedSampleStep p.1.1 p.1.2 p.2) S OT := by
  let frame := fst S Tab
  let ctx := frame.fst'.fst'
  let out := fiber_sample_update_poly.comp ((ctx.fst'.prod frame.snd').prod (snd S Tab))
  have guard := allWithInput (test := fun (p : ((SampleBudget×SampleRunState)×JointPoint)×FiberSampleTable) row =>
    sampleRowGuard p.1.1.1.1.1 p.1.1.1.2 row) out
    (sample_row_guard_poly.comp (((ctx.fst'.fst'.prod ctx.snd').comp (fst (encPair S Tab) Row)).prod (snd (encPair S Tab) Row)))
  have body : ComputableInPolyTime (fun p : ((SampleBudget×SampleRunState)×JointPoint)×FiberSampleTable =>
      let out := fiberSampleUpdate p.1.1.1.1.1 p.1.1.1.1.2 p.1.2 p.2
      if out.all (sampleRowGuard p.1.1.1.1.1 p.1.1.1.2) then some out else none)
      (encPair S Tab) OT := guard.ite ((optionSome Tab).comp out) (const none)
  exact (optionElimWithInput (body := fun p tab =>
      let out := fiberSampleUpdate p.1.1.1.1 p.1.1.1.2 p.2 tab
      if out.all (sampleRowGuard p.1.1.1.1 p.1.1.2) then some out else none)
    (fst (encPair M OT) V).snd' (const none) body).of_enc_eq
    (fun p => by cases p.1.2 <;> simp [boundedSampleStep])

private def sampleStateBound (n : Nat) : Nat := n*(2*(2*n+2+n*(2*(n+1)+1))+1)+1

private theorem sample_state_bound_poly : PolyBounded (fun p : SampleBudget×List JointPoint => (K p).length)
    (fun p => sampleStateBound (K p).length) := by
  unfold sampleStateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul
    ((((PolyBounded.const 2).mul .self).add (.const 2)).add
      (PolyBounded.self.mul (((PolyBounded.const 2).mul (PolyBounded.self.add (.const 1))).add (.const 1))))).add (.const 1))).add (.const 1)

private theorem fiber_sample_update_keys (cap : Nat) (keys : List Int) (v : JointPoint) (table : FiberSampleTable) :
    (fiberSampleUpdate cap keys v table).map Prod.fst=keys := by
  simp [fiberSampleUpdate,fiberSampleTable,List.map_map,Function.comp_def]

private theorem fiber_sample_update_length (cap : Nat) (keys : List Int) (v : JointPoint) (table : FiberSampleTable) :
    (fiberSampleUpdate cap keys v table).length=keys.length := by simp [fiberSampleUpdate,fiberSampleTable]

private theorem bounded_sample_step_growth (p : SampleBudget×List JointPoint) (st : SampleRunState) (v : JointPoint)
    (_ : v∈p.2.reverse) :
    (OT (boundedSampleStep p.1 st v)).length≤(OT st).length+sampleStateBound (K p).length := by
  let n := (K p).length
  have b1 := (length_le_encPair_left (encPair U Is) N p.1).trans (length_le_encPair_left M Vs p)
  have cap : p.1.1.1≤n := by
    have h := (length_le_encPair_left U Is p.1.1).trans b1
    simpa only [encUnary_apply,List.length_replicate] using h
  have keyBits : (Is p.1.1.2).length≤n := (length_le_encPair_right U Is p.1.1).trans b1
  have count : p.1.1.2.length≤n := (length_le_length_encList I _).trans keyBits
  have lim : (N p.1.2).length≤n := (length_le_encPair_right (encPair U Is) N p.1).trans (length_le_encPair_left M Vs p)
  cases st with
  | none => simp [boundedSampleStep,encOption_none]
  | some tab =>
    change (OT (if (fiberSampleUpdate p.1.1.1 p.1.1.2 v tab).all (sampleRowGuard p.1.1.1 p.1.2) then
      some (fiberSampleUpdate p.1.1.1 p.1.1.2 v tab) else none)).length≤_
    split
    next pass =>
      let out := fiberSampleUpdate p.1.1.1 p.1.1.2 v tab
      have h : ∀ row∈out,SampleBound p.1.1.1 p.1.2 row.2 := by
        intro row mem
        exact (sample_row_guard_iff _ _ _).mp (List.all_eq_true.mp pass row mem)
      have key (q : Int) (hq : q∈p.1.1.2) : (I q).length≤n := by
        have hit : (I q).length∈p.1.1.2.map (fun x => (I x).length) := List.mem_map_of_mem hq
        exact ((List.single_le_sum (fun _ _ => Nat.zero_le _) _ hit).trans (sum_length_le_length_encList I _)).trans keyBits
      have endpoint (z : Int) (hz : z.natAbs≤p.1.2) : (I z).length≤n+1 := by
        have le := (length_encNat_mono hz).trans lim
        rw [length_encNat_eq_size] at le
        rw [length_encIntBin]
        omega
      have rowSize (row : Int×FiberSamples) (mem : row∈out) :
          (Row row).length≤2*n+2+n*(2*(n+1)+1) := by
        have hkey : row.1∈p.1.1.2 := by
          have q := List.mem_map_of_mem mem (f:=Prod.fst)
          rwa [fiber_sample_update_keys] at q
        have qSize := key row.1 hkey
        rcases row with ⟨q, _ | xs⟩
        · change (I q).length≤n at qSize
          rw [length_encPair,encOption_none]
          change 2*(I q).length+1+0≤_
          omega
        · change (I q).length≤n at qSize
          have guard := h (q,some xs) mem
          have width : ∀ z∈xs,(I z).length≤n+1 := fun z hz => endpoint z (guard.2 z hz)
          have len : (Is xs).length≤n*(2*(n+1)+1) :=
            (length_encList_le I xs width).trans (Nat.mul_le_mul_right _ (guard.1.trans cap))
          rw [length_encPair,encOption_some,List.length_cons]
          change 2*(I q).length+1+((Is xs).length+1)≤_
          omega
      have len : out.length≤n := by rw [fiber_sample_update_length]; exact count
      have size : (Tab out).length≤n*(2*(2*n+2+n*(2*(n+1)+1))+1) :=
        (length_encList_le Row out rowSize).trans (Nat.mul_le_mul_right _ len)
      rw [encOption_some,List.length_cons]
      change (Tab out).length+1≤(OT (some tab)).length+sampleStateBound n
      unfold sampleStateBound
      omega
    next => simp only [encOption_none,List.length_nil]; omega

theorem bounded_sample_run_poly : ComputableInPolyTime boundedSampleRun K OT := by
  let ctx := fst M Vs
  let start := (optionSome Tab).comp (fiber_sample_start_poly.comp ctx.fst')
  have run := foldlWith_of_bounded_growth (step := boundedSampleStep) ctx
    ((listReverse V).comp (snd M Vs)) start bounded_sample_step_poly sample_state_bound_poly bounded_sample_step_growth
  exact run.of_enc_eq (fun p => by simp only [boundedSampleRun,List.foldr_eq_foldl_reverse,Function.comp_def])

theorem fiber_sample_run_poly :
    ComputableInPolyTime (fun p : (Nat×List Int)×List JointPoint => fiberSampleRun p.1.1 p.1.2 p.2)
      (encPair (encPair U Is) Vs) Tab := by
  let Q := encPair (encPair U Is) Vs
  let ctx := fst (encPair U Is) Vs
  let vs := snd (encPair U Is) Vs
  let lim := joint_radius_poly.comp vs
  let run := bounded_sample_run_poly.comp ((ctx.prod lim).prod vs)
  exact (optionElimWithInput (body := fun (_ : (Nat×List Int)×List JointPoint) tab => tab)
    run (const []) (snd Q Tab)).of_enc_eq (fun p => by
      change Tab (fiberSampleRun p.1.1 p.1.2 p.2)=
        Tab ((boundedSampleRun ((p.1,jointRadius p.2),p.2)).elim [] id)
      rw [bounded_sample_run_exact p.1.1 (jointRadius p.2) p.1.2 p.2 (by rfl)]
      rfl)

#print axioms fiber_sample_run_bound
#print axioms bounded_sample_run_exact
#print axioms fiber_sample_run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

