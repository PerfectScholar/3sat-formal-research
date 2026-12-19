import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseHeadCheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

abbrev FiberSamples := Option (List Int)
abbrev FiberSampleTable := List (Int×FiberSamples)

def SamplesExact (cap : Nat) (P : Int→Prop) : FiberSamples → Prop
  | none => ∃ xs : List Int, xs.Nodup ∧ cap<xs.length ∧ ∀ x∈xs,P x
  | some xs => xs.Nodup ∧ xs.length≤cap ∧ ∀ x,x∈xs↔P x

def mergeFiberSamples (cap : Nat) (a b : FiberSamples) : FiberSamples :=
  a.bind fun xs => b.bind fun ys =>
    let zs := (xs++ys).dedup
    if zs.length≤cap then some zs else none

def shiftFiberSamples (w : Int) (a : FiberSamples) : FiberSamples :=
  a.map fun xs => xs.map fun x => x+w

theorem samples_exact_congr {cap : Nat} {P Q : Int→Prop} {a : FiberSamples}
    (equiv : ∀ x,P x↔Q x) (h : SamplesExact cap P a) : SamplesExact cap Q a := by
  cases a with
  | none =>
    obtain ⟨xs,nd,count,mem⟩ := h
    exact ⟨xs,nd,count,fun x hx => (equiv x).mp (mem x hx)⟩
  | some xs => exact ⟨h.1,h.2.1,fun x => (h.2.2 x).trans (equiv x)⟩

theorem merge_fiber_samples_exact {cap : Nat} {P Q : Int→Prop} {a b : FiberSamples}
    (ha : SamplesExact cap P a) (hb : SamplesExact cap Q b) :
    SamplesExact cap (fun x => P x ∨ Q x) (mergeFiberSamples cap a b) := by
  cases a with
  | none =>
    obtain ⟨xs,nd,count,mem⟩ := ha
    exact ⟨xs,nd,count,fun x hx => Or.inl (mem x hx)⟩
  | some a =>
    cases b with
    | none =>
      obtain ⟨xs,nd,count,mem⟩ := hb
      exact ⟨xs,nd,count,fun x hx => Or.inr (mem x hx)⟩
    | some b =>
      let zs := (a++b).dedup
      have equiv (x : Int) : x∈zs ↔ P x ∨ Q x := by
        simp only [zs,List.mem_dedup,List.mem_append,ha.2.2,hb.2.2]
      change SamplesExact cap (fun x => P x ∨ Q x) (if zs.length≤cap then some zs else none)
      by_cases count : zs.length≤cap
      · rw [ite_eq_left count]
        exact ⟨List.nodup_dedup _,count,equiv⟩
      · rw [ite_eq_right count]
        exact ⟨zs,List.nodup_dedup _,by omega,fun x hx => (equiv x).mp hx⟩

theorem shift_fiber_samples_exact {cap : Nat} {P : Int→Prop} {a : FiberSamples}
    (ha : SamplesExact cap P a) (w : Int) : SamplesExact cap (fun x=>P (x-w)) (shiftFiberSamples w a) := by
  have inj : Function.Injective (fun x : Int => x+w) := by
    intro x y h
    change x+w=y+w at h
    omega
  cases a with
  | none =>
    obtain ⟨xs,nd,count,mem⟩ := ha
    refine ⟨xs.map (fun x => x+w),nd.map inj,by simpa,?_⟩
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    simpa using mem y hy
  | some xs =>
    refine ⟨ha.1.map inj,by simpa using ha.2.1,?_⟩
    intro x
    change x∈xs.map (fun y => y+w) ↔ P (x-w)
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      simpa using (ha.2.2 y).mp hy
    · intro h
      exact List.mem_map.mpr ⟨x-w,(ha.2.2 _).mpr h,by omega⟩

def fiberSampleTable (keys : List Int) (f : Int→FiberSamples) : FiberSampleTable :=
  keys.map fun q => (q,f q)

def fiberSampleLookup (table : FiberSampleTable) (q : Int) : FiberSamples :=
  match table.find? fun row => row.1==q with
  | none => some []
  | some row => row.2

theorem fiber_sample_lookup_table (keys : List Int) (f : Int→FiberSamples) (q : Int) :
    fiberSampleLookup (fiberSampleTable keys f) q=if q∈keys then f q else some [] := by
  induction keys with
  | nil => simp [fiberSampleLookup,fiberSampleTable]
  | cons k keys ih =>
    by_cases eq : k=q
    · subst k
      simp [fiberSampleLookup,fiberSampleTable]
    · have neq : (k==q)=false := by simp [eq]
      simp only [fiberSampleTable,List.map_cons,fiberSampleLookup,List.find?_cons,neq,
        List.mem_cons,Ne.symm eq,false_or] at ih ⊢
      exact ih

def fiberSampleStart (cap : Nat) (keys : List Int) : FiberSampleTable :=
  fiberSampleTable keys fun q => if q=0 then (if 1≤cap then some [0] else none) else some []

def fiberSampleUpdate (cap : Nat) (keys : List Int) (v : JointPoint) (table : FiberSampleTable) : FiberSampleTable :=
  fiberSampleTable keys fun q => mergeFiberSamples cap (fiberSampleLookup table q)
    (mergeFiberSamples cap (shiftFiberSamples v.2 (fiberSampleLookup table (q-v.1)))
      (shiftFiberSamples (-v.2) (fiberSampleLookup table (q+v.1))))

def fiberSampleRun (cap : Nat) (keys : List Int) : List JointPoint → FiberSampleTable
  | [] => fiberSampleStart cap keys
  | v::vs => fiberSampleUpdate cap keys v (fiberSampleRun cap keys vs)

theorem fiber_sample_run_exact (cap : Nat) (keys : List Int) (vs : List JointPoint)
    (cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys) (q : Int) :
    SamplesExact cap (pointScore vs q) (fiberSampleLookup (fiberSampleRun cap keys vs) q) := by
  induction vs generalizing q with
  | nil =>
    rw [fiberSampleRun,fiberSampleStart,fiber_sample_lookup_table]
    by_cases zero : q=0
    · subst q
      have mem := cover 0 (by simp [fieldValues])
      rw [ite_eq_left mem,ite_eq_left rfl]
      by_cases size : 1≤cap
      · simp [size,SamplesExact,pointScore,jointPoints]
      · rw [ite_eq_right size]
        exact ⟨[0],by simp,by simp; omega,by simp [pointScore,jointPoints]⟩
    · by_cases mem : q∈keys <;> simp [zero,mem,SamplesExact,pointScore,jointPoints]
  | cons v vs ih =>
    have sub : ∀ q∈fieldValues (vs.map Prod.fst),q∈keys := by
      intro q h
      exact cover q ((extend_values_mem v.1 _ q).mpr ⟨q,h,Or.inl rfl⟩)
    rw [fiberSampleRun,fiberSampleUpdate,fiber_sample_lookup_table]
    by_cases mem : q∈keys
    · rw [ite_eq_left mem]
      have a := ih sub q
      have b := shift_fiber_samples_exact (ih sub (q-v.1)) v.2
      have c := shift_fiber_samples_exact (ih sub (q+v.1)) (-v.2)
      apply samples_exact_congr _ (merge_fiber_samples_exact a (merge_fiber_samples_exact b c))
      intro x
      rw [point_score_cons]
      simp [sub_neg_eq_add]
    · rw [ite_eq_right mem]
      refine ⟨by simp,by simp,?_⟩
      intro x
      exact ⟨fun h=>False.elim (by simp at h),fun h=>False.elim (mem (cover q (point_score_key _ h)))⟩

theorem two_samples_endpoints {P : Int→Prop} {lo hi : Int} {xs : List Int}
    (samples : SamplesExact 2 P (some xs)) (range : RangeExact P (some (lo,hi))) :
    ∀ h,P h → h=lo ∨ h=hi := by
  intro h hh
  have blo := range.2.2 h hh
  by_cases eq : lo=hi
  · exact Or.inl (by omega)
  · by_contra bad
    push Not at bad
    have all : ({h,lo,hi}:Finset Int) ⊆ xs.toFinset := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      apply List.mem_toFinset.mpr
      rcases hx with rfl | rfl | rfl
      · exact (samples.2.2 _).mpr hh
      · exact (samples.2.2 _).mpr range.1
      · exact (samples.2.2 _).mpr range.2.1
    have size := Finset.card_le_card all
    rw [List.toFinset_card_of_nodup samples.1] at size
    have three : ({h,lo,hi}:Finset Int).card=3 := by simp [bad.1,bad.2,eq]
    have cap := samples.2.1
    omega

def endpointSecant (rs : Ramps) (w lo hi : Int) : Int×(Int×Int) :=
  if lo=hi then (1,0,patchPairValue rs w lo)
  else let den := hi-lo
       let num := patchPairValue rs w hi-patchPairValue rs w lo
       (den,num,den*patchPairValue rs w lo-num*lo)

theorem endpoint_secant_positive (rs : Ramps) (w lo hi : Int) (ordered : lo≤hi) :
    0<(endpointSecant rs w lo hi).1 := by
  unfold endpointSecant
  split
  · change (0:Int)<1
    omega
  · change 0<hi-lo
    omega

theorem endpoint_secant_exact (rs : Ramps) (w lo hi h : Int) (mem : h=lo ∨ h=hi) :
    let line := endpointSecant rs w lo hi
    line.1*patchPairValue rs w h=line.2.1*h+line.2.2 := by
  unfold endpointSecant
  by_cases eq : lo=hi
  · rw [ite_eq_left eq]
    have hEq : h=lo := by omega
    rw [hEq]
    ring
  · rw [ite_eq_right eq]
    rcases mem with rfl | rfl <;> ring

#print axioms fiber_sample_run_exact
#print axioms two_samples_endpoints
#print axioms endpoint_secant_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

