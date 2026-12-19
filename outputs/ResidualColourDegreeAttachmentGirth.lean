import ResidualColourDegreeAttachment

namespace CanonicalResidual.ColourApexFold.DegreeAttachment

open TwoPortProjection.Discovery (neighbours degree_forces_fixed)

private theorem adjacency_ends {g : Graph} {a b : Nat} (scope : SquareParityPadding.Scoped g)
    (edge : adjacent g a b = true) : a ∈ g.1 ∧ b ∈ g.1 :=
  (adjacent_iff.mp edge).elim (scope _) (fun h => (scope _ h).symm)

private theorem adjacency_ne {g : Graph} {a b : Nat} (loopless : SquareParityPadding.Loopless g)
    (edge : adjacent g a b = true) : a ≠ b := by
  rintro rfl
  exact loopless _ ((adjacent_iff.mp edge).elim id id) rfl

theorem attach_loopless {g : Graph} {d : Nat} (loopless : SquareParityPadding.Loopless g) :
    SquareParityPadding.Loopless (attach d g) := by
  intro e used
  rcases edge_cases used with source | ⟨v,hv,p,hp,rfl⟩
  · exact loopless e source
  · obtain ⟨a,b⟩ := DegreePaddingTemplate.graph_scope d p hp
    exact fun same => DegreePaddingTemplate.graph_loopless d p hp
      (image_injective hv (List.mem_range.mp a) (List.mem_range.mp b) same)

theorem old_adjacent_exact {g : Graph} {d a b : Nat}
    (oldA : a < ApexLift.bound g) (oldB : b < ApexLift.bound g) :
    adjacent (attach d g) a b = true ↔ adjacent g a b = true := by
  refine ⟨fun h => ?_,source_adjacent⟩
  rcases adjacency_cases h with original | ⟨v,hv,i,j,_,_,edge,rfl,rfl⟩
  · exact original
  · have i := (image_below_iff hv).mp oldA
    have j := (image_below_iff hv).mp oldB
    exact (adjacency_ne (DegreePaddingTemplate.graph_loopless d) edge (i.trans j.symm)).elim

theorem private_adjacent {g : Graph} {d v i x : Nat} (scope : SquareParityPadding.Scoped g)
    (small : i < width d) (offRoot : i ≠ 0)
    (edge : adjacent (attach d g) (image g d v i) x = true) :
    ∃ j < width d,adjacent (DegreePaddingTemplate.graph d) i j = true ∧ x = image g d v j := by
  rcases adjacency_cases edge with original | ⟨root,hr,a,b,ha,hb,link,eq,out⟩
  · exact (Nat.not_le_of_gt (ApexLift.below_bound (adjacency_ends scope original).1) (image_high offRoot)).elim
  · obtain ⟨rfl,rfl⟩ := image_private_unique hr small ha offRoot eq
    exact ⟨b,hb,link,out⟩

private theorem local_adjacent {g : Graph} {d v i j : Nat} (scope : SquareParityPadding.Scoped g)
    (loopless : SquareParityPadding.Loopless g) (root : v ∈ g.1) (hi : i < width d) (hj : j < width d)
    (edge : adjacent (attach d g) (image g d v i) (image g d v j) = true) :
    adjacent (DegreePaddingTemplate.graph d) i j = true := by
  by_cases offI : i ≠ 0
  · obtain ⟨q,hq,link,same⟩ := private_adjacent scope hi offI edge
    obtain rfl := image_injective root hj hq same
    exact link
  by_cases offJ : j ≠ 0
  · obtain ⟨q,hq,link,same⟩ := private_adjacent scope hj offJ ((adjacent_symm _ _ _).trans edge)
    obtain rfl := image_injective root hi hq same
    exact (adjacent_symm _ _ _).trans link
  · have eq : i = j := by omega
    exact (adjacency_ne (attach_loopless loopless) edge (congrArg (image g d v) eq)).elim

private theorem private_vertex {g : Graph} {d a : Nat} (listed : a ∈ (attach d g).1)
    (high : ApexLift.bound g ≤ a) : ∃ v ∈ g.1,∃ i < width d,i ≠ 0 ∧ a = image g d v i := by
  obtain ⟨v,hv,i,hi,rfl⟩ := listed_image listed
  exact ⟨v,hv,i,hi,fun eq => (Nat.not_le_of_gt ((image_below_iff hv).mpr eq)) high,rfl⟩

private theorem triangle_at_private {g : Graph} {d a b c : Nat} (scope : SquareParityPadding.Scoped g)
    (loopless : SquareParityPadding.Loopless g) (high : ApexLift.bound g ≤ a)
    (ab : adjacent (attach d g) a b = true) (bc : adjacent (attach d g) b c = true)
    (ca : adjacent (attach d g) c a = true) : False := by
  obtain ⟨v,hv,i,hi,off,rfl⟩ := private_vertex (adjacency_ends (attach_scope scope) ab).1 high
  obtain ⟨j,hj,ij,rfl⟩ := private_adjacent scope hi off ab
  obtain ⟨k,hk,ik,rfl⟩ := private_adjacent scope hi off ((adjacent_symm _ _ _).trans ca)
  exact DegreePaddingTemplate.no_triangle ij (local_adjacent scope loopless hv hj hk bc)
    ((adjacent_symm _ _ _).trans ik)

theorem attach_no_triangle {g : Graph} {d : Nat} (scope : SquareParityPadding.Scoped g)
    (free : ShortCycleFree g) {a b c : Nat} (ab : adjacent (attach d g) a b = true)
    (bc : adjacent (attach d g) b c = true) (ca : adjacent (attach d g) c a = true) : False := by
  by_cases aHigh : ApexLift.bound g ≤ a
  · exact triangle_at_private scope free.noLoop aHigh ab bc ca
  by_cases bHigh : ApexLift.bound g ≤ b
  · exact triangle_at_private scope free.noLoop bHigh bc ca ab
  by_cases cHigh : ApexLift.bound g ≤ c
  · exact triangle_at_private scope free.noLoop cHigh ca ab bc
  exact free.noTriangle ((old_adjacent_exact (Nat.lt_of_not_ge aHigh) (Nat.lt_of_not_ge bHigh)).mp ab)
    ((old_adjacent_exact (Nat.lt_of_not_ge bHigh) (Nat.lt_of_not_ge cHigh)).mp bc)
    ((old_adjacent_exact (Nat.lt_of_not_ge cHigh) (Nat.lt_of_not_ge aHigh)).mp ca)

private theorem square_at_private {g : Graph} {d a b c e : Nat} (scope : SquareParityPadding.Scoped g)
    (loopless : SquareParityPadding.Loopless g) (high : ApexLift.bound g ≤ a) (ac : a ≠ c) (be : b ≠ e)
    (ab : adjacent (attach d g) a b = true) (bc : adjacent (attach d g) b c = true)
    (ce : adjacent (attach d g) c e = true) (ea : adjacent (attach d g) e a = true) : False := by
  obtain ⟨v,hv,i,hi,off,rfl⟩ := private_vertex (adjacency_ends (attach_scope scope) ab).1 high
  obtain ⟨j,hj,ij,rfl⟩ := private_adjacent scope hi off ab
  obtain ⟨l,hl,il,rfl⟩ := private_adjacent scope hi off ((adjacent_symm _ _ _).trans ea)
  have jl : j ≠ l := fun eq => be (congrArg (image g d v) eq)
  have vertexC : ∃ k < width d,c = image g d v k := by
    by_cases offJ : j ≠ 0
    · obtain ⟨k,hk,_,one⟩ := private_adjacent scope hj offJ bc
      exact ⟨k,hk,one⟩
    · have offL : l ≠ 0 := by omega
      obtain ⟨k,hk,_,one⟩ := private_adjacent scope hl offL ((adjacent_symm _ _ _).trans ce)
      exact ⟨k,hk,one⟩
  obtain ⟨k,hk,rfl⟩ := vertexC
  have ik : i ≠ k := fun eq => ac (congrArg (image g d v) eq)
  exact DegreePaddingTemplate.no_square ik jl ij (local_adjacent scope loopless hv hj hk bc)
    (local_adjacent scope loopless hv hk hl ce) ((adjacent_symm _ _ _).trans il)

theorem attach_no_square {g : Graph} {d : Nat} (scope : SquareParityPadding.Scoped g)
    (free : ShortCycleFree g) {a b c e : Nat} (ac : a ≠ c) (be : b ≠ e)
    (ab : adjacent (attach d g) a b = true) (bc : adjacent (attach d g) b c = true)
    (ce : adjacent (attach d g) c e = true) (ea : adjacent (attach d g) e a = true) : False := by
  by_cases aHigh : ApexLift.bound g ≤ a
  · exact square_at_private scope free.noLoop aHigh ac be ab bc ce ea
  by_cases bHigh : ApexLift.bound g ≤ b
  · exact square_at_private scope free.noLoop bHigh be ac.symm bc ce ea ab
  by_cases cHigh : ApexLift.bound g ≤ c
  · exact square_at_private scope free.noLoop cHigh ac.symm be.symm ce ea ab bc
  by_cases eHigh : ApexLift.bound g ≤ e
  · exact square_at_private scope free.noLoop eHigh be.symm ac ea ab bc ce
  exact free.noSquare ac be ((old_adjacent_exact (Nat.lt_of_not_ge aHigh) (Nat.lt_of_not_ge bHigh)).mp ab)
    ((old_adjacent_exact (Nat.lt_of_not_ge bHigh) (Nat.lt_of_not_ge cHigh)).mp bc)
    ((old_adjacent_exact (Nat.lt_of_not_ge cHigh) (Nat.lt_of_not_ge eHigh)).mp ce)
    ((old_adjacent_exact (Nat.lt_of_not_ge eHigh) (Nat.lt_of_not_ge aHigh)).mp ea)

theorem attach_short_cycle_free {g : Graph} {d : Nat} (scope : SquareParityPadding.Scoped g)
    (free : ShortCycleFree g) : ShortCycleFree (attach d g) :=
  ⟨attach_loopless free.noLoop,attach_no_triangle scope free,attach_no_square scope free⟩

theorem normalized_joint_fixed (cap : Nat) {g : Graph} (scope : SquareParityPadding.Scoped g)
    (free : ShortCycleFree g) :
    let out := PairQuotient.normalize (attach (cap+2) g)
    OrientationFeedback.run out = some out ∧ TwoPortProjection.Discovery.step cap out = some out := by
  refine ⟨(attach_short_cycle_free scope free).normalized_fixed,?_⟩
  apply degree_forces_fixed
  intro x used
  have h : x ∈ (attach (cap+2) g).1 := used
  rw [neighbours_normalized h]
  exact attach_min_degree (cap+2) g x h

end CanonicalResidual.ColourApexFold.DegreeAttachment
