import ResidualScopeGuardWitnessPropagationPrivateSplitJoint

/-! Recognize support equality and test the selected projection without enumerating phases. -/
namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE (Hypergraph ThreeUniform LargeUnions Agrees)
open DistinctSupports (support support_mem)
open TernaryTable (Sample assignment)

set_option maxHeartbeats 1050000

def containsName (p : Clause Nat × Nat) : Bool := p.1.any fun l => l.1 == p.2
def subNames (p : Clause Nat × Clause Nat) : Bool := p.1.all fun l => containsName (p.2,l.1)
def equalNames (p : Clause Nat × Clause Nat) : Bool := subNames p && subNames (p.2,p.1)

theorem containsName_exact (r : Clause Nat) (v : Nat) : containsName (r,v) = true ↔ v ∈ support r := by
  simp [containsName,support_mem]

private theorem subNames_exact (r q : Clause Nat) : subNames (r,q) = true ↔ support r ⊆ support q := by
  simp only [subNames,List.all_eq_true,containsName_exact]
  constructor
  · intro h v used
    obtain ⟨l,hl,rfl⟩ := support_mem.mp used
    exact h l hl
  · exact fun h l hl => h (support_mem.mpr ⟨l,hl,rfl⟩)

theorem equalNames_exact (r q : Clause Nat) : equalNames (r,q) = true ↔ support r = support q := by
  simp only [equalNames,Bool.and_eq_true,subNames_exact]
  exact ⟨fun both => Finset.Subset.antisymm both.1 both.2,fun same => ⟨same ▸ Finset.Subset.refl _,same ▸ Finset.Subset.refl _⟩⟩

def gather (p : CNF Nat × CNF Nat) : CNF Nat := p.1.filter fun r => p.2.any fun q => equalNames (r,q)

theorem gather_exact (f g : CNF Nat) : gather (f,g) = rowsOn f (patch g) := by
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,equalNames_exact,decide_eq_true_eq,mem_patch]
  exact exists_congr fun q => and_congr_right fun _ => eq_comm

def fixedRows (p : CNF Nat × List Nat) : CNF Nat := p.1.filter fun r => r.all fun l => p.2.contains l.1

private theorem fixedRows_exact (g : CNF Nat) (scope : List Nat) : fixedRows (g,scope) = inside g scope.toFinset := by
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,List.contains_iff_mem,decide_eq_true_eq]
  constructor
  · intro h v seen
    obtain ⟨l,used,rfl⟩ := support_mem.mp seen
    exact List.mem_toFinset.mpr (h l used)
  · exact fun h l used => List.mem_toFinset.mp (h (support_mem.mpr ⟨l,used,rfl⟩))

abbrev Query := (CNF Nat × CNF Nat) × (List Nat × Sample)

def check (p : Query) : Bool :=
  (fixedRows (gather p.1,p.2.1)).eval (assignment p.2.2)

theorem check_exact {f g : CNF Nat} (selected : g ⊆ f) {es : Hypergraph} {cap : Nat}
    (cover : Covers f es) (uniform : ThreeUniform es) (expands : LargeUnions es cap) (budget : (patch g).card ≤ cap)
    (scope : List Nat) (sample : Sample)
    (sparse : scope.toFinset.card ≤ 3 ∨ ∀ e ∈ patch g, e ⊆ scope.toFinset ∨ (e ∩ scope.toFinset).card ≤ 1) :
    check ((f,g),scope,sample) = true ↔
      ∃ b, Agrees scope.toFinset (assignment sample) b ∧ (rowsOn f (patch g)).eval b = true := by
  have chosen : Covers (rowsOn f (patch g)) es := fun r used => cover r (rowsOn_mem.mp used).1
  have count : (patch (rowsOn f (patch g))).card ≤ cap := by rwa [patch_complete selected]
  have valid : scope.toFinset.card ≤ 3 ∨
      ∀ e ∈ patch (rowsOn f (patch g)), e ⊆ scope.toFinset ∨ (e ∩ scope.toFinset).card ≤ 1 := by
    rwa [patch_complete selected]
  simp only [check,gather_exact,fixedRows_exact]
  exact (projection_exact chosen uniform expands count scope.toFinset (assignment sample) valid).symm

private abbrev C := encCNF
private abbrev L := BatchBinary.encLit
private abbrev R := BatchBinary.encRow
private abbrev N := encNat
private abbrev D := encList N
private abbrev P := encPair C C
private abbrev Q := encPair P (encPair D D)

theorem containsName_poly : ComputableInPolyTime containsName (encPair R N) encBool := by
  let A := encPair R N
  exact anyWithInput (test := fun (p : Clause Nat × Nat) l => l.1 == p.2) (fst R N)
    (beq (snd A L).fst' (fst A L).snd')

private theorem subNames_poly : ComputableInPolyTime subNames (encPair R R) encBool := by
  let A := encPair R R
  exact allWithInput (test := fun (p : Clause Nat × Clause Nat) l => containsName (p.2,l.1)) (fst R R)
    (containsName_poly.comp ((fst A L).snd'.prod (snd A L).fst'))

theorem equalNames_poly : ComputableInPolyTime equalNames (encPair R R) encBool :=
  bool_and' subNames_poly (subNames_poly.comp ((snd R R).prod (fst R R)))

theorem gather_poly : ComputableInPolyTime gather P C := by
  let A := encPair P R
  have search := anyWithInput (test := fun (p : (CNF Nat × CNF Nat) × Clause Nat) q => equalNames (p.2,q))
    (fst P R).snd' (equalNames_poly.comp ((fst A R).snd'.prod (snd A R)))
  exact filterWithInput (test := fun (p : CNF Nat × CNF Nat) r => p.2.any fun q => equalNames (r,q))
    (fst C C) search

theorem fixedRows_poly : ComputableInPolyTime fixedRows (encPair C D) C := by
  let A := encPair C D
  let B := encPair A R
  let hit := contains (fst B L).fst'.snd' (snd B L).fst'
  have row := allWithInput (test := fun (p : (CNF Nat × List Nat) × Clause Nat) l => p.1.2.contains l.1)
    (snd A R) hit
  exact filterWithInput (test := fun (p : CNF Nat × List Nat) r => r.all fun l => p.2.contains l.1) (fst C D) row

theorem check_poly : ComputableInPolyTime check Q encBool := by
  let group := gather_poly.comp (fst P (encPair D D))
  let scope := (snd P (encPair D D)).fst'
  let plan := fixedRows_poly.comp (group.prod scope)
  let lookup := contains (fst Q N).snd'.snd' (snd Q N)
  exact CNF.computableInPolyTime_eval plan lookup

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint
