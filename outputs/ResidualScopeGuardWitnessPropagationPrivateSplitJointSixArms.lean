import ResidualScopeGuardWitnessPropagationPrivateSplitJointSixNative

/-! Cache the unit-producing rows before any boundary values are supplied. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Six

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open TernaryTable (Sample assignment)

set_option maxHeartbeats 1250000

abbrev Arm := Literal Nat × Clause Nat
abbrev Arms := List Arm

def pinnedPart (p : List Nat × Clause Nat) : Clause Nat := p.2.filter fun l => p.1.contains l.1
def freePart (p : List Nat × Clause Nat) : Clause Nat := p.2.filter fun l => !p.1.contains l.1

def offer (p : List Nat × Clause Nat) : Arms :=
  if (freePart p).length = 1 then (freePart p).map fun l => (l,pinnedPart p) else []

def armCatalog (p : CNF Nat × List Nat) : Arms := p.1.flatMap fun r => offer (p.2,r)

def firing (p : Arms × Sample) : Clause Nat :=
  (p.1.filter fun arm => !arm.2.eval (assignment p.2)).map Prod.fst

theorem armCatalog_exact {f : CNF Nat} {s : List Nat} {l : Literal Nat} {d : Clause Nat} :
    (l,d) ∈ armCatalog (f,s) ↔ ∃ r ∈ f, freePart (s,r) = [l] ∧ pinnedPart (s,r) = d := by
  constructor
  · intro used
    obtain ⟨r,hr,placed⟩ := List.mem_flatMap.mp used
    unfold offer at placed
    split at placed
    · rename_i one
      obtain ⟨m,hm,equal⟩ := List.mem_map.mp placed
      obtain ⟨x,single⟩ := List.length_eq_one_iff.mp one
      have h : m = x := List.mem_singleton.mp (single ▸ hm)
      exact ⟨r,hr,single.trans (congrArg (fun q : Literal Nat => [q]) (h.symm.trans (congrArg Prod.fst equal))),congrArg Prod.snd equal⟩
    · simp at placed
  · rintro ⟨r,hr,free,rfl⟩
    exact List.mem_flatMap.mpr ⟨r,hr,by simp [offer,free]⟩

private theorem arm_falsified {f : CNF Nat} (shape : DistinctThree f) (s : List Nat) (a : Nat → Bool) (l : Literal Nat) :
    Trigger f s.toFinset a l ↔ ∃ d, (l,d) ∈ armCatalog (f,s) ∧ d.eval a = false := by
  constructor
  · rintro ⟨r,hr,hl,unset,rest⟩
    let p := (s,r)
    have used : l ∈ freePart p := List.mem_filter.mpr ⟨hl,by simpa [p] using unset⟩
    have distinct : (freePart p).Nodup := (List.filter_sublist ..).nodup (List.Nodup.of_map Prod.fst (shape r hr).2)
    have one : freePart p = [l] := only_literal distinct used (by
      intro q hq
      by_contra other
      exact (by simpa [freePart,p] using (List.mem_filter.mp hq).2 : q.1 ∉ s)
        (List.mem_toFinset.mp (rest q (List.mem_filter.mp hq).1 other).1))
    refine ⟨pinnedPart p,armCatalog_exact.mpr ⟨r,hr,one,rfl⟩,Bool.eq_false_iff.mpr ?_⟩
    intro model
    obtain ⟨q,hq,ok⟩ := (Clause.eval_eq_true_iff ..).mp model
    obtain ⟨source,on⟩ := List.mem_filter.mp hq
    have apart : q ≠ l := fun eq => unset (List.mem_toFinset.mpr (by simpa [p,eq] using on))
    exact (rest q source apart).2 ok
  · rintro ⟨d,arm,off⟩
    obtain ⟨r,hr,one,rfl⟩ := armCatalog_exact.mp arm
    have lFree : l ∈ freePart (s,r) := one.symm ▸ List.mem_singleton_self _
    obtain ⟨hl,unset⟩ := List.mem_filter.mp lFree
    refine ⟨r,hr,hl,by simpa using unset,?_⟩
    intro q hq apart
    have on : q.1 ∈ s := by
      by_contra no
      have free : q ∈ freePart (s,r) := List.mem_filter.mpr ⟨hq,by simp [no]⟩
      exact apart (List.mem_singleton.mp (one ▸ free))
    refine ⟨List.mem_toFinset.mpr on,fun yes => ?_⟩
    have used : q ∈ pinnedPart (s,r) := List.mem_filter.mpr ⟨hq,List.contains_iff_mem.mpr on⟩
    have model : (pinnedPart (s,r)).eval a = true := (Clause.eval_eq_true_iff ..).mpr ⟨q,used,yes⟩
    rw [off] at model
    contradiction

theorem firing_exact {f : CNF Nat} (shape : DistinctThree f) (s : List Nat) (bits : Sample) (l : Literal Nat) :
    l ∈ firing (armCatalog (f,s),bits) ↔ Trigger f s.toFinset (assignment bits) l := by
  rw [arm_falsified shape s (assignment bits) l]
  simp only [firing,List.mem_map,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨k,d⟩,⟨used,bad⟩,rfl⟩
    exact ⟨d,used,bad⟩
  · rintro ⟨d,used,bad⟩
    exact ⟨(l,d),⟨used,bad⟩,rfl⟩

def noStarFromCatalog (p : CNF Nat × (Arms × Sample)) : Bool :=
  !(blocked (p.1,firing p.2))

theorem noStarFromCatalog_exact {f : CNF Nat} (shape : DistinctThree f) (s : List Nat) (bits : Sample) :
    noStarFromCatalog (f,armCatalog (f,s),bits) = true ↔ NoStar f s.toFinset (assignment bits) := by
  classical
  simp only [noStarFromCatalog,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,blocked_exact,firing_exact shape s bits,NoStar]
  push Not
  rfl

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev P := encPair Ns R
private abbrev A := encPair L R
private abbrev As := encList A

private theorem pinnedPart_poly : ComputableInPolyTime pinnedPart P R :=
  filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => p.1.contains l.1)
    (snd Ns R) (contains (fst P L).fst' (snd P L).fst')

private theorem freePart_poly : ComputableInPolyTime freePart P R :=
  filterWithInput (test := fun (p : List Nat × Clause Nat) (l : Literal Nat) => !p.1.contains l.1)
    (snd Ns R) (bool_not.comp (contains (fst P L).fst' (snd P L).fst'))

private theorem offer_poly : ComputableInPolyTime offer P As := by
  have mapped := mapWithInput (encA := L) (encB := A)
    (f := fun (p : List Nat × Clause Nat) (l : Literal Nat) => (l,pinnedPart p)) freePart_poly
    ((snd P L).prod (pinnedPart_poly.comp (fst P L)))
  have check := decide_eq' ((length_list L).comp freePart_poly) (const 1)
  exact (check.ite mapped (const [])).of_enc_eq fun p => by by_cases h : (freePart p).length = 1 <;> simp [offer,h]

theorem armCatalog_poly : ComputableInPolyTime armCatalog (encPair C Ns) As := by
  let Q := encPair C Ns
  exact flatMapWithInput (f := fun (p : CNF Nat × List Nat) (r : Clause Nat) => offer (p.2,r)) (fst C Ns)
    (offer_poly.comp ((fst Q R).snd'.prod (snd Q R)))

theorem firing_poly : ComputableInPolyTime firing (encPair As Ns) R := by
  let Q := encPair As Ns
  let cell := snd Q A
  have query := Clause.computableInPolyTime_eval (σ := fun (p : (Arms × Sample) × Arm) v => assignment p.1.2 v) cell.snd'
    (contains (fst (encPair Q A) N).fst'.snd' (snd (encPair Q A) N))
  have kept := filterWithInput (test := fun (p : Arms × Sample) (arm : Arm) => !arm.2.eval (assignment p.2))
     (fst As Ns) (bool_not.comp query)
  exact (map (fst L R)).comp kept

theorem noStarFromCatalog_poly : ComputableInPolyTime noStarFromCatalog (encPair C (encPair As Ns)) encBool :=
  bool_not.comp (blocked_poly.comp ((fst C (encPair As Ns)).prod (firing_poly.comp (snd C (encPair As Ns)))))

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.Six
