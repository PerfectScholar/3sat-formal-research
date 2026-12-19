import ResidualNAEQuadraticCliqueSymmetricPairSupportExact

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile

set_option maxHeartbeats 1900000

abbrev Spin := Fin 3
abbrev Table := Int × Int × Int × Int × Int
abbrev Factor := Key × Table
abbrev Assignment := Nat → Spin

def signed (s : Spin) : Int := if s = 0 then 0 else if s = 1 then 1 else -1

def flip (s : Spin) : Spin := if s = 0 then 0 else if s = 1 then 2 else 1

def value (t : Table) (x y : Spin) : Int :=
  if x = 0 then
    if y = 0 then t.1 else t.2.1
  else
    if y = 0 then t.2.2.1
    else if x = y then t.2.2.2.1 else t.2.2.2.2

def sample (f : Spin → Spin → Int) : Table := (f 0 0,f 0 1,f 1 0,f 1 1,f 1 2)

theorem signed_flip (s : Spin) : signed (flip s) = -signed s := by
  fin_cases s <;> decide

theorem value_flip (t : Table) (x y : Spin) : value t (flip x) (flip y) = value t x y := by
  fin_cases x <;> fin_cases y <;> rfl

theorem sample_exact {f : Spin → Spin → Int}
    (invariant : ∀ x y, f (flip x) (flip y) = f x y) (x y : Spin) :
    value (sample f) x y = f x y := by
  have a := invariant 0 1
  have b := invariant 1 0
  have c := invariant 1 1
  have d := invariant 1 2
  change f 0 2 = f 0 1 at a
  change f 2 0 = f 1 0 at b
  change f 2 2 = f 1 1 at c
  change f 2 1 = f 1 2 at d
  fin_cases x <;> fin_cases y <;> first | rfl | exact a.symm | exact b.symm | exact c.symm | exact d.symm

def cost (a : Assignment) (r : Factor) : Int := value r.2 (a r.1.1) (a r.1.2)

def total (rs : List Factor) (a : Assignment) : Int := (rs.map (cost a)).sum

theorem total_flip (rs : List Factor) (a : Assignment) :
    total rs (fun v => flip (a v)) = total rs a := by
  unfold total
  apply congrArg List.sum
  apply List.map_congr_left
  intro r _
  exact value_flip r.2 _ _

def minimum (f : Spin → Int) : Int := min (f 0) (min (f 1) (f 2))

theorem minimum_le (f : Spin → Int) (s : Spin) : minimum f ≤ f s := by
  fin_cases s
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem minimum_attained (f : Spin → Int) : ∃ s, f s = minimum f := by
  unfold minimum
  by_cases h : f 0 ≤ min (f 1) (f 2)
  · exact ⟨0,(min_eq_left h).symm⟩
  · rw [min_eq_right (le_of_not_ge h)]
    by_cases q : f 1 ≤ f 2
    · exact ⟨1,(min_eq_left q).symm⟩
    · exact ⟨2,(min_eq_right (le_of_not_ge q)).symm⟩

def pinned (pivot x y : Nat) (z u v : Spin) (i : Nat) : Spin :=
  if i = pivot then z else if i = x then u else if i = y then v else 0

def localMinimum (rs : List Factor) (pivot x y : Nat) (u v : Spin) : Int :=
  minimum (fun z => total rs (pinned pivot x y z u v))

private theorem local_flip (pivot x y : Nat) (z u v : Spin) :
    pinned pivot x y (flip z) (flip u) (flip v) =
      fun i => flip (pinned pivot x y z u v i) := by
  funext i
  simp only [pinned]
  split_ifs <;> rfl

theorem local_minimum_flip (rs : List Factor) (p x y : Nat) (u v : Spin) :
    localMinimum rs p x y (flip u) (flip v) = localMinimum rs p x y u v := by
  unfold localMinimum
  obtain ⟨z,h⟩ := minimum_attained (fun z => total rs (pinned p x y z u v))
  obtain ⟨w,j⟩ := minimum_attained (fun z => total rs (pinned p x y z (flip u) (flip v)))
  have k : flip (flip u) = u ∧ flip (flip v) = v := by
    constructor <;> first | fin_cases u <;> decide | fin_cases v <;> decide
  apply le_antisymm
  · calc
      _ ≤ total rs (pinned p x y (flip z) (flip u) (flip v)) := minimum_le _ _
      _ = _ := by rw [local_flip,total_flip,h]
  · calc
      _ ≤ total rs (pinned p x y (flip w) u v) := minimum_le _ _
      _ = _ := by
        conv_lhs => rw [← k.1,← k.2]
        rw [local_flip,total_flip,j]

def profile (rs : List Factor) (p x y : Nat) : Table :=
  sample (localMinimum rs p x y)

theorem profile_exact (rs : List Factor) (p x y : Nat) (u v : Spin) :
    value (profile rs p x y) u v = localMinimum rs p x y u v :=
  sample_exact (local_minimum_flip rs p x y) u v

private def hinge (x y : Spin) : Int :=
  minimum (fun z => 2*(signed z)^2 + 2*signed z*signed x + 2*signed z*signed y)

theorem hinge_requires_nonquadratic_table :
    ¬ ∃ c a b d : Int, ∀ x y, hinge x y =
      c+a*(signed x)^2+b*(signed y)^2+2*d*signed x*signed y := by
  rintro ⟨c,a,b,d,e⟩
  have zero := e 0 0
  have onlyX := e 1 0
  have onlyY := e 0 1
  have both := e 1 1
  have opposite := e 1 2
  norm_num [hinge,minimum,signed,min_def] at zero onlyX onlyY both opposite
  omega

#print axioms sample_exact
#print axioms profile_exact
#print axioms hinge_requires_nonquadratic_table

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile
