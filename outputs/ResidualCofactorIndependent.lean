import ResidualCofactorSchedule

/-! Local projection when components can share surviving variables but not private reads. -/
namespace CanonicalResidual.PhaseJoin.Cofactor

def Insensitive (f : Predicate) (vs : List Nat) : Prop :=
  ∀ a b, AgreesOutside vs a b → f a = f b

theorem project_conj {f g : Predicate} {left right : List Nat}
    (fIndependent : Insensitive f right) (gIndependent : Insensitive g left) (a : Assignment) :
    project (fun a => f a && g a) (left ++ right) a = (project f left a && project g right a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [project_exact,Bool.and_eq_true]
  constructor
  · rintro ⟨w,agrees,modelF,modelG⟩
    let l (v : Nat) := if v ∈ left then w v else a v
    let r (v : Nat) := if v ∈ right then w v else a v
    have sameL : AgreesOutside right l w := by
      intro v off
      by_cases seen : v ∈ left
      · simp [l,seen]
      · simpa [l,seen] using (agrees v (fun h => (List.mem_append.mp h).elim seen off)).symm
    have sameR : AgreesOutside left r w := by
      intro v off
      by_cases seen : v ∈ right
      · simp [r,seen]
      · simpa [r,seen] using (agrees v (fun h => (List.mem_append.mp h).elim off seen)).symm
    exact ⟨⟨l,fun v off => by simp [l,off],(fIndependent l w sameL).trans modelF⟩,
      ⟨r,fun v off => by simp [r,off],(gIndependent r w sameR).trans modelG⟩⟩
  · rintro ⟨⟨l,leftSame,modelF⟩,⟨r,rightSame,modelG⟩⟩
    let w (v : Nat) := if v ∈ left then l v else r v
    have sameF : AgreesOutside right w l := by
      intro v off
      by_cases seen : v ∈ left
      · simp [w,seen]
      · simpa [w,seen] using (rightSame v off).trans (leftSame v seen).symm
    have sameG : AgreesOutside left w r := fun v off => by simp [w,off]
    exact ⟨w,fun v off => by
      have notLeft : v ∉ left := fun h => off (List.mem_append_left _ h)
      have notRight : v ∉ right := fun h => off (List.mem_append_right _ h)
      exact (sameG v notLeft).trans (rightSame v notRight),
      (fIndependent w l sameF).trans modelF,(gIndependent w r sameG).trans modelG⟩

abbrev FactorOrder := Predicate × List Nat

def combines (fs : List FactorOrder) (a : Assignment) : Bool := fs.all fun p => p.1 a

def privateOrder (fs : List FactorOrder) : List Nat := fs.flatMap Prod.snd

def PrivateReads (fs : List FactorOrder) : Prop :=
  fs.Pairwise fun p q => Insensitive p.1 q.2 ∧ Insensitive q.1 p.2

private theorem insensitive_order (f : Predicate) (fs : List FactorOrder)
    (all : ∀ p ∈ fs, Insensitive f p.2) : Insensitive f (privateOrder fs) := by
  induction fs with
  | nil =>
    intro x y same
    exact congrArg f (funext fun v => same v List.not_mem_nil)
  | cons p rest ih =>
    intro x y same
    let mid (v : Nat) := if v ∈ p.2 then x v else y v
    have first : AgreesOutside (privateOrder rest) x mid := by
      intro v notTail
      by_cases inHead : v ∈ p.2
      · simp [mid,inHead]
      · have off : v ∉ privateOrder (p::rest) := fun h => (List.mem_append.mp h).elim inHead notTail
        simpa [mid,inHead] using same v off
    have last : AgreesOutside p.2 mid y := fun v off => by simp [mid,off]
    exact (ih (fun p hp => all p (List.mem_cons_of_mem _ hp)) x mid first).trans
      (all p List.mem_cons_self mid y last)

theorem project_components {fs : List FactorOrder} (h : PrivateReads fs) (a : Assignment) :
    project (combines fs) (privateOrder fs) a = fs.all (fun p => project p.1 p.2 a) := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨outside,tail⟩ := List.pairwise_cons.mp h
    have front := insensitive_order f.1 rest (fun p seen => (outside p seen).1)
    have back : Insensitive (combines rest) f.2 := by
      intro x y same
      apply Bool.eq_iff_iff.mpr
      simp only [combines,List.all_eq_true]
      exact forall_congr' fun p => forall_congr' fun seen => by rw [(outside p seen).2 x y same]
    change project (fun x => f.1 x && combines rest x) (f.2 ++ privateOrder rest) a = _
    rw [project_conj front back,ih tail]
    rfl

def runComponents (fs : List FactorOrder) (a : Assignment) : Bool :=
  fs.all fun p => (run p.1 p.2 a).1.isSome

theorem components_exact {fs : List FactorOrder} (h : PrivateReads fs) (a : Assignment) :
    runComponents fs a = project (combines fs) (privateOrder fs) a := by
  rw [project_components h]
  unfold runComponents
  simp_rw [run_decides]

def componentCalls (fs : List FactorOrder) (a : Assignment) : Nat :=
  (fs.map fun p => (run p.1 p.2 a).2).sum

theorem component_calls {fs : List FactorOrder} {k : Nat} (cap : ∀ p ∈ fs, p.2.length ≤ k) (a : Assignment) :
    componentCalls fs a ≤ fs.length*2^k := by
  induction fs with
  | nil => simp [componentCalls]
  | cons p rest ih =>
    have one := (run_calls_le p.1 p.2 a).trans (Nat.pow_le_pow_right (by decide) (cap p List.mem_cons_self))
    have tail := ih (fun q seen => cap q (List.mem_cons_of_mem _ seen))
    simp only [componentCalls,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at tail ⊢
    omega

end CanonicalResidual.PhaseJoin.Cofactor

#print axioms CanonicalResidual.PhaseJoin.Cofactor.project_conj
#print axioms CanonicalResidual.PhaseJoin.Cofactor.project_components
#print axioms CanonicalResidual.PhaseJoin.Cofactor.components_exact
#print axioms CanonicalResidual.PhaseJoin.Cofactor.component_calls
