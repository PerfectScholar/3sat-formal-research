import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsWideInterface

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide.FourParity

open SignedSharing (Form Triple Source)

def even (a : Phase 4) : Bool := (a 0 ^^ a 1) == (a 2 ^^ a 3)

def rows : Form := [(2,3,5),(5,0,1),(3,2,4),(4,0,1),(1,2,4),(4,0,3),(4,1,3),(0,2,4)]

def read (p : Phase 4) (first second : Bool) (n : Nat) : Bool :=
  if h : n < 4 then p ⟨n,h⟩ else if n = 4 then first else second

theorem rows_small {r : Triple} (used : r ∈ rows) : ∀ x ∈ Pivot.rowNames r, x < 6 := by
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    intro x hx <;> simp [Pivot.rowNames] at hx <;> omega

private theorem reference_table :
    ∀ p : Phase 4, (∃ a b : Bool, rows.all (fun t => Ports.rowEval t (read p a b)) = true) ↔ even p = true := by
  decide +kernel

theorem parity_exact (p : Phase 4) : Interface rows p ↔ even p = true := by
  rw [← reference_table]
  constructor
  · rintro ⟨a,model,outer⟩
    have reads (x : Nat) (hx : x < 6) : read p (a 4) (a 5) x = a x := by
      by_cases h : x < 4
      · simpa [read,lift,h] using (outer x h).symm
      by_cases xFour : x = 4
      · subst x
        rfl
      · have xFive : x = 5 := by omega
        subst x
        rfl
    exact ⟨a 4,a 5,List.all_eq_true.mpr (fun t ht => (Ports.rowEval_exact ..).mpr
      ((Ports.row_congr (fun n hn => reads n (rows_small ht n hn))).mpr (model t ht)))⟩
  · rintro ⟨a,b,holds⟩
    exact ⟨read p a b,fun r hr => (Ports.rowEval_exact ..).mp (List.all_eq_true.mp holds r hr),
      fun n hn => by simp [read,lift,hn]⟩

private def a₁ : Phase 4 := fun i => i.val == 2 || i.val == 3
private def a₂ : Phase 4 := fun i => i.val == 1 || i.val == 3
private def a₃ : Phase 4 := fun i => i.val == 1 || i.val == 2

private abbrev SmallRow := Fin 5 × Fin 5 × Fin 5

private def toRow (r : SmallRow) : Triple := (r.1.val,r.2.1.val,r.2.2.val)

private def test (p : Phase 4) (b : Bool) (r : SmallRow) : Bool :=
  Ports.rowEval (toRow r) (read p b false)

/-- Each choice of auxiliary bits for the three nonconstant even phases
allows a common odd assignment in every compatible row. -/
private theorem common_odd :
    ∀ x y z : Bool, ∃ p : Phase 4, ∃ d : Bool, even p = false ∧
      ∀ r : SmallRow, test a₁ x r = true → test a₂ y r = true → test a₃ z r = true → test p d r = true := by
  decide +kernel

private def capName (x : Nat) : Fin 5 := if e : x < 4 then ⟨x,Nat.lt_succ_of_lt e⟩ else 4

private def queryRow (r : Triple) : SmallRow := (capName r.1,capName r.2.1,capName r.2.2)

private def fitted (p : Phase 4) (b : Bool) (x : Nat) : Bool := read p b false (capName x).val

private theorem fitted_on_boundary (p : Phase 4) (b : Bool) {x : Nat} (hx : x < 4) :
    fitted p b x = lift p x := by simp [fitted,capName,read,lift,hx]

private theorem fitted_before {p : Phase 4} {a : Nat → Bool} (keep : ∀ x < 4, a x = lift p x)
    (aux : Nat) {x : Nat} (localName : x < 4 ∨ x = aux) :
    fitted p (a aux) x = a x := by
  by_cases h : x < 4
  · exact (fitted_on_boundary p (a aux) h).trans (keep x h).symm
  · have eq := localName.resolve_left h
    have capped : capName x = 4 := by simp [capName,h]
    rw [fitted,capped,eq]
    rfl

private theorem fitted_rows {f : Form} {p : Phase 4} {aux : Nat}
    (supported : ∀ r ∈ f, ∀ x ∈ Pivot.rowNames r, x < 4 ∨ x = aux)
    {a : Nat → Bool} (model : Source f a) (keep : ∀ x < 4, a x = lift p x) {r : Triple} (used : r ∈ f) :
    test p (a aux) (queryRow r) = true := by
  apply (Ports.rowEval_exact ..).mpr
  change SignedSharing.rowHolds r (fitted p (a aux))
  exact (Ports.row_congr (fun n hn => fitted_before keep aux (supported r used n hn))).mpr (model r used)

/-- Four-port even parity requires at least two auxiliary names in this row language. -/
theorem parity_needs_two {f : Form} (aux : Nat)
    (supported : ∀ r ∈ f, ∀ x ∈ Pivot.rowNames r, x < 4 ∨ x = aux) :
    ¬ ∀ p : Phase 4, Interface f p ↔ even p = true := by
  intro respect
  obtain ⟨a,ma,ha⟩ := (respect a₁).mpr (by decide)
  obtain ⟨b,mb,hb⟩ := (respect a₂).mpr (by decide)
  obtain ⟨c,mc,hc⟩ := (respect a₃).mpr (by decide)
  obtain ⟨odd,d,bad,covers⟩ := common_odd (a aux) (b aux) (c aux)
  have solution : Interface f odd := by
    refine ⟨fitted odd d,fun r used => ?_,fun _ hn => fitted_on_boundary _ _ hn⟩
    have replay := covers (queryRow r) (fitted_rows supported ma ha used) (fitted_rows supported mb hb used)
      (fitted_rows supported mc hc used)
    exact (Ports.rowEval_exact ..).mp replay
  exact Bool.noConfusion (bad.symm.trans ((respect odd).mp solution))

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide.FourParity
