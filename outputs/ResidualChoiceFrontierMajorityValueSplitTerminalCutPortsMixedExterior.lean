import ResidualChoiceFrontierMajorityValueSplitTerminalCutPortsCutBlocker

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide

open SignedSharing (Form Source)

def Both (ns : Names) (a : Nat → Bool) : Prop :=
  (∃ x ∈ ns, a x = true) ∧ (∃ y ∈ ns, a y = false)

def Mixed (f : Form) (ns : Names) : Prop := ∃ a, Source f a ∧ Both ns a

/-- A common exterior requiring one port of each value. -/
def mixedExterior (ports : Names) (base : Nat) : Form :=
  choices base (base+2) ports ++ choices (base+1) (base+2+ports.length) ports

def withMixed (f : Form) (ports : Names) (base : Nat) : Query :=
  (f ++ mixedExterior ports base,base,base+1)

theorem mixedExterior_count (ports : Names) (base : Nat) :
    (mixedExterior ports base).length = 2*(if ports.isEmpty then 0 else max 1 (ports.length-1)) := by
  simp only [mixedExterior,List.length_append,choices_count]
  omega

theorem withMixed_exact {f : Form} {ports : Names} {base : Nat}
    (available : ports ≠ []) (portNames : ∀ x ∈ ports, x < base)
    (bodyNames : ∀ r ∈ f, ∀ x ∈ Pivot.rowNames r, x < base) :
    Pinned (withMixed f ports base) ↔ Mixed f ports := by
  let split := base+2+ports.length
  have earlier (x : Nat) (hx : x ∈ ports) : x < base+2 := by have old := portNames x hx; omega
  have earlierRight (x : Nat) (hx : x ∈ ports) : x < split := by
    have old := portNames x hx
    dsimp [split]
    omega
  have baseRight : base+1 < split := by dsimp [split]; omega
  constructor
  · rintro ⟨a,allRows,hi,lo⟩
    obtain ⟨main,outer⟩ := source_cat.mp allRows
    obtain ⟨left,right⟩ := source_cat.mp outer
    obtain ⟨x,hx,eqHi⟩ := (choices_exact ports base (base+2) a available (by omega) earlier).mp
      ⟨a,left,fun _ _ => rfl⟩
    obtain ⟨y,hy,eqLo⟩ := (choices_exact ports (base+1) split a available baseRight earlierRight).mp
      ⟨a,right,fun _ _ => rfl⟩
    exact ⟨a,main,⟨x,hx,eqHi.symm.trans hi⟩,⟨y,hy,eqLo.symm.trans lo⟩⟩
  · rintro ⟨a,main,⟨x,hx,yes⟩,⟨y,hy,no⟩⟩
    let env (v : Nat) := if v = base then true else if v = base+1 then false else a v
    have kept (v : Nat) (old : v < base) : env v = a v := by
      have aFirst : v ≠ base := by omega
      have aSecond : v ≠ base+1 := by omega
      simp [env,aFirst,aSecond]
    have high : env base = true := by simp [env]
    have low : env (base+1) = false := by simp [env]
    obtain ⟨b,left,before⟩ := (choices_exact ports base (base+2) env available (by omega) earlier).mpr
      ⟨x,hx,high.trans (yes.symm.trans (kept x (portNames x hx)).symm)⟩
    have bY : b y = false := ((before y (earlier y hy)).trans (kept y (portNames y hy))).trans no
    have bLow : b (base+1) = false := (before _ (by omega)).trans low
    obtain ⟨d,right,after⟩ := (choices_exact ports (base+1) split b available baseRight earlierRight).mpr
      ⟨y,hy,bLow.trans bY.symm⟩
    have preserved (v : Nat) (old : v < base) : d v = a v := by
      have early : v < split := by dsimp [split]; omega
      exact (after v early).trans ((before v (by omega)).trans (kept v old))
    have dMain : Source f d := fun r hr =>
      (Ports.row_congr (fun v hv => preserved v (bodyNames r hr v hv))).mpr (main r hr)
    have dLeft : Source (choices base (base+2) ports) d := fun r hr =>
      (Ports.row_congr (fun v hv => after v (choices_names ports base (base+2) (by omega) earlier r hr v hv))).mpr
        (left r hr)
    have dHi : d base = true := (after _ (by omega)).trans ((before _ (by omega)).trans high)
    have dLo : d (base+1) = false := (after _ baseRight).trans bLow
    exact ⟨d,source_cat.mpr ⟨dMain,source_cat.mpr ⟨dLeft,right⟩⟩,dHi,dLo⟩

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Ports.Wide
