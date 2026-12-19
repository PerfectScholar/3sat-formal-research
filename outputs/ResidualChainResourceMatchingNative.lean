import ResidualChainResourceMatching

namespace CanonicalResidual.ChainMatching.Resources

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxHeartbeats 510000

private abbrev C := encCNF
private abbrev R := BatchBinary.encRow
private abbrev L := BatchBinary.encLit
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Ds := encList Ns
private abbrev B := encBool
private abbrev O := encOption B

theorem negativePair_poly : ComputableInPolyTime negativePair R B := by
  let u := listGetDWithInput (id' (encIn := R)) (const (encOut := encUnary) 0) (0,false)
  let v := listGetDWithInput (id' (encIn := R)) (const (encOut := encUnary) 1) (0,false)
  let size := decide_eq' (length_list L) (const (encOut := encUnary) 2)
  let signs := bool_and' (bool_not.comp u.snd') (bool_not.comp v.snd')
  let distinct := bool_not.comp (beq u.fst' v.fst')
  apply (bool_and' size (bool_and' signs distinct)).of_enc_eq
  intro r
  rcases r with _ | ⟨⟨x,b⟩,_ | ⟨⟨y,c⟩,_ | ⟨t,ts⟩⟩⟩
  · rfl
  · cases b <;> rfl
  · cases b <;> cases c <;> rfl
  · cases b <;> cases c <;> rfl

theorem collisionTable_poly : ComputableInPolyTime collisionTable C C := filter negativePair_poly

theorem positiveRows_poly : ComputableInPolyTime positiveRows Ds C := by
  have sign : ComputableInPolyTime (fun x : Nat => (x,true)) N L := id'.prod (const (encOut := B) true)
  exact ComputableInPolyTime.map (ComputableInPolyTime.map sign)

attribute [local irreducible] collisionTable positiveRows SemanticSupport.ChoiceMatching.attempt in
theorem attempt_poly : ComputableInPolyTime (fun p : CNF Nat × Demands => attempt p.1 p.2) (encPair C Ds) O :=
  (SemanticSupport.ChoiceMatching.attempt_poly.comp
    ((collisionTable_poly.comp (fst C Ds)).prod (positiveRows_poly.comp (snd C Ds)))).of_enc_eq (fun _ => rfl)

attribute [local irreducible] attempt demands in
theorem reject_poly : ComputableInPolyTime reject C B :=
  (beq (attempt_poly.comp (id'.prod demands_poly)) (const (encOut := O) (some false))).of_enc_eq (fun _ => rfl)

def solve (f : CNF Nat) : Option Bool := if reject f then some false else ChainMatching.solve f

attribute [local irreducible] reject ChainMatching.solve in
theorem solve_exact {f : CNF Nat} {b : Bool} (answer : solve f = some b) :
    b = true ↔ f.Satisfiable := by
  cases h : reject f
  · exact ChainMatching.solve_exact (by simpa [solve,h] using answer)
  · have no : b = false := by simpa [solve,h] using answer.symm
    simp [no,reject_sound h]

attribute [local irreducible] reject ChainMatching.solve in
theorem solve_extends {f : CNF Nat} {b : Bool} (old : ChainMatching.solve f = some b) :
    solve f = some b := by
  cases h : reject f
  · simpa [solve,h] using old
  · have no : b ≠ true := fun value => reject_sound h ((ChainMatching.solve_exact old).mp value)
    simp [solve,h,Bool.eq_false_of_not_eq_true no]

attribute [local irreducible] reject ChainMatching.solve in
theorem solve_poly : ComputableInPolyTime solve C O := by
  unfold solve
  exact reject_poly.ite (const (some false)) ChainMatching.solve_poly

end CanonicalResidual.ChainMatching.Resources
