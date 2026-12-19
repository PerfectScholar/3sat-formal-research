import ResidualColourSignedPairProjectionNative
import ResidualColourTwoPortProjection

namespace CanonicalResidual.ColourApexFold.SignedPairs

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

abbrev Port := Nat × Bool
abbrev Terminals := Port × Port
abbrev Ask := PaletteTable × Terminals × Bool

def asksNames (ports : Terminals) : List Nat := [ports.1.1,ports.2.1]

def desired (same : Bool) : Nat := if same then 0 else 1

def pinMode (missing requested : Nat) (side : Bool) : Bool :=
  side ^^ (requested == (missing+2)%3)

theorem pinMode_exact (m c : Fin 3) (orientation side : Bool) :
    tone m orientation side = c ↔ m ≠ c ∧ orientation = pinMode m.val c.val side := by
  fin_cases m <;> fin_cases c <;> cases orientation <;> cases side <;> decide

def phaseAsk (q : Ask) : Bool × OrientTable :=
  let ports := q.2.1
  let a := (tableColour q.1 ports.1.1).val
  let b := (tableColour q.1 ports.2.1).val
  let c := desired q.2.2
  let first := pinMode a 0 ports.1.2
  let last := pinMode b c ports.2.2
  ((a != 0 && b != c) && (ports.1.1 != ports.2.1 || first == last),
    [(ports.1.1,first),(ports.2.1,last)])

def tryPhase (q : Summary × Ask) : Bool :=
  let request := phaseAsk q.2
  request.1 && respond (q.1,q.2.1,request.2)

private theorem read_first (u v : Nat) (a b : Bool) : tableSide [(u,a),(v,b)] u = a := by
  simp [tableSide,TileKeys.lookup]

private theorem read_last (u v : Nat) (a b : Bool) (compatible : u ≠ v ∨ a = b) :
    tableSide [(u,a),(v,b)] v = b := by
  rcases compatible with apart | equal
  · simp [tableSide,TileKeys.lookup,apart]
  · rw [equal]
    by_cases same : u = v <;> simp [tableSide,TileKeys.lookup,same]

theorem try_phase_exact (p : Cover) (ports : Terminals) (colors : PaletteTable) (same : Bool) :
    tryPhase (preparation (p,asksNames ports),colors,ports,same) = true ↔
      ∃ o,Fits p (tableColour colors) o ∧
        tone (tableColour colors ports.1.1) (o ports.1.1) ports.1.2 = 0 ∧
        tone (tableColour colors ports.2.1) (o ports.2.1) ports.2.2 = TwoPortProjection.phaseColour same := by
  let u := ports.1.1
  let v := ports.2.1
  let a := tableColour colors u
  let b := tableColour colors v
  let c := TwoPortProjection.phaseColour same
  have cv : c.val = desired same := by cases same <;> rfl
  let x := pinMode a.val 0 ports.1.2
  let y := pinMode b.val c.val ports.2.2
  let t : OrientTable := [(u,x),(v,y)]
  have shape : phaseAsk (colors,ports,same) =
      (((a.val != 0 && b.val != c.val) && (u != v || x == y)),t) := by
    simp only [phaseAsk,cv,a,b,c,u,v,x,y,t]
  have model : respond (preparation (p,asksNames ports),colors,t) = true ↔
      ∃ o,Fits p (tableColour colors) o ∧ ∀ i ∈ asksNames ports,o i = tableSide t i :=
    responds_exact ..
  unfold tryPhase
  rw [shape,Bool.and_eq_true_iff,model]
  simp only [Bool.and_eq_true_iff,Bool.or_eq_true_iff,bne_iff_ne,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨aAvailable,bAvailable⟩,compatible⟩,o,valid,agrees⟩
    have first := (agrees u List.mem_cons_self).trans (read_first u v x y)
    have last := (agrees v (List.mem_cons_of_mem _ List.mem_cons_self)).trans (read_last u v x y compatible)
    exact ⟨o,valid,(pinMode_exact ..).mpr ⟨fun h => aAvailable (congrArg Fin.val h),first⟩,
      (pinMode_exact ..).mpr ⟨fun h => bAvailable (congrArg Fin.val h),last⟩⟩
  · rintro ⟨o,valid,first,last⟩
    have h := (pinMode_exact ..).mp first
    have k := (pinMode_exact ..).mp last
    have compatible : u ≠ v ∨ x = y := by
      by_cases eq : u = v
      · exact .inr (h.2.symm.trans ((congrArg o eq).trans k.2))
      · exact .inl eq
    refine ⟨⟨⟨fun eq => h.1 (Fin.ext eq),fun eq => k.1 (Fin.ext eq)⟩,compatible⟩,o,valid,?_⟩
    intro i listed
    rcases (show i = u ∨ i = v from by simpa [asksNames,u,v] using listed) with rfl | rfl
    · exact h.2.trans (read_first u v x y).symm
    · exact k.2.trans (read_last u v x y compatible).symm

def twoPhases (p : Cover × Terminals × PaletteTable) : Bool × Bool :=
  let info := preparation (p.1,asksNames p.2.1)
  (tryPhase (info,p.2.2,p.2.1,true),tryPhase (info,p.2.2,p.2.1,false))

theorem covers_phase_exact {p : Cover} {ports : Terminals} (a : ports.1.1 ∈ p.1) (b : ports.2.1 ∈ p.1)
    (same : Bool) :
    (∃ c : Nat → Fin 3,Proper (build p) c ∧
      c (vertex ports.1.1 ports.1.2) = 0 ∧
      c (vertex ports.2.1 ports.2.2) = TwoPortProjection.phaseColour same) ↔
    ∃ m o,Fits p m o ∧ tone (m ports.1.1) (o ports.1.1) ports.1.2 = 0 ∧
      tone (m ports.2.1) (o ports.2.1) ports.2.2 = TwoPortProjection.phaseColour same := by
  constructor
  · rintro ⟨c,valid,first,last⟩
    obtain ⟨m,o,fits,agrees⟩ := extract valid
    have left := (paint_vertex m o ports.1.1 ports.1.2).symm.trans (agrees _ a _)
    have right := (paint_vertex m o ports.2.1 ports.2.2).symm.trans (agrees _ b _)
    exact ⟨m,o,fits,left.trans first,right.trans last⟩
  · rintro ⟨m,o,fit,first,last⟩
    exact ⟨paint m o,(paint_exact ..).mpr fit,(paint_vertex ..).trans first,(paint_vertex ..).trans last⟩

theorem projected_phase_exact {p : Cover} {ports : Terminals} (a : ports.1.1 ∈ p.1) (b : ports.2.1 ∈ p.1)
    (same : Bool) :
    (∃ c : Nat → Fin 3,Proper (build p) c ∧ c (vertex ports.1.1 ports.1.2) = 0 ∧
      c (vertex ports.2.1 ports.2.2) = TwoPortProjection.phaseColour same) ↔
    ∃ m : Palette,∃ o : Orient,(projection p (asksNames ports)).Holds (valuation (stride p) m o) ∧
      tone (m ports.1.1) (o ports.1.1) ports.1.2 = 0 ∧
      tone (m ports.2.1) (o ports.2.1) ports.2.2 = TwoPortProjection.phaseColour same := by
  rw [covers_phase_exact a b same]
  constructor
  · rintro ⟨m,o,fit,first,last⟩
    exact ⟨m,o,(projection_exact ..).mpr ⟨o,fit,fun _ _ => rfl⟩,first,last⟩
  · rintro ⟨m,bits,ok,first,last⟩
    obtain ⟨o,fit,pins⟩ := (projection_exact ..).mp ok
    refine ⟨m,o,fit,?_,?_⟩
    · rw [pins _ (List.mem_cons_self : ports.1.1 ∈ asksNames ports)]
      exact first
    · rw [pins _ (List.mem_cons_of_mem _ List.mem_cons_self : ports.2.1 ∈ asksNames ports)]
      exact last

private abbrev N := encNat
private abbrev B := encBool
private abbrev P := encPair N B
private abbrev T := encPair P P
private abbrev A := encPair encPalettes (encPair T B)
private abbrev C := encPair B encOrientations
private abbrev S := encSummary
private abbrev W := encPair S A

set_option maxHeartbeats 950000

private theorem phaseAsk_poly : ComputableInPolyTime phaseAsk A C := by
  let palette := fst encPalettes (encPair T B)
  let q := snd encPalettes (encPair T B)
  let first := q.fst'.fst'
  let last := q.fst'.snd'
  let two := const (encIn := A) (encOut := N) 2
  let three := const (encIn := A) (encOut := N) 3
  let zero := const (encIn := A) (encOut := N) 0
  let wanted := q.snd'.ite zero (const (encOut := N) 1)
  let lookup := TileKeys.lookup_poly N 0
  let a := binary_mod' (lookup.comp (palette.prod first.fst')) three
  let b := binary_mod' (lookup.comp (palette.prod last.fst')) three
  let x := bool_xor.comp (first.snd'.prod (beq zero (binary_mod' (binary_add' a two) three)))
  let y := bool_xor.comp (last.snd'.prod (beq wanted (binary_mod' (binary_add' b two) three)))
  let fresh := bool_not.comp (beq first.fst' last.fst')
  let agrees := bool_or' fresh (beq x y)
  let valid := bool_and' (bool_and' (bool_not.comp (beq a zero)) (bool_not.comp (beq b wanted))) agrees
  let rows := cons' (first.fst'.prod x) (cons' (last.fst'.prod y) (const (encOut := encOrientations) []))
  exact (valid.prod rows).of_enc_eq (fun p => by cases p.2.2 <;> rfl)

attribute [local irreducible] phaseAsk respond in
theorem try_phase_poly : ComputableInPolyTime tryPhase W B := by
  let q := fst W C
  let how := snd W C
  let value := respond_poly.comp (q.fst'.prod (q.snd'.fst'.prod how.snd'))
  exact (bool_and' how.fst' value).comp ((id' (encIn := W)).prod (phaseAsk_poly.comp (snd S A)))

attribute [local irreducible] preparation tryPhase in
theorem two_phases_poly : ComputableInPolyTime twoPhases
    (encPair encCover (encPair T encPalettes)) (encPair B B) := by
  let p := fst encCover (encPair T encPalettes)
  let q := snd encCover (encPair T encPalettes)
  let names := cons' q.fst'.fst'.fst' (cons' q.fst'.snd'.fst' (const (encOut := encList N) []))
  let pre := preparation_poly.comp (p.prod names)
  let summary := fst S (encPair T encPalettes)
  let rest := snd S (encPair T encPalettes)
  let run (b : Bool) := try_phase_poly.comp (summary.prod (rest.snd'.prod (rest.fst'.prod (const (encOut := B) b))))
  exact ((run true).prod (run false)).comp (pre.prod q)

theorem one_pair_distinct_sites :
    twoPhases (([0],[]),((0,false),(0,true)),[(0,2)]) = (false,true) := by decide +kernel

theorem one_pair_repeated_site :
    twoPhases (([0],[]),((0,false),(0,false)),[(0,2)]) = (true,false) := by decide +kernel

theorem one_preparation_distinguishes_palettes :
    let p : Cover := ([0,1,2],[(0,1,false),(1,2,false),(0,2,false)])
    let reused := preparation (p,[])
    respond (reused,[(0,2),(1,2),(2,2)],[]) = false ∧
      respond (reused,[(0,0),(1,1),(2,2)],[]) = true := by decide +kernel

end CanonicalResidual.ColourApexFold.SignedPairs
