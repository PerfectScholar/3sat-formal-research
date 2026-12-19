import ResidualCyclicWindowAffinePartialJoin

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open TwoTerminal (Names mem_outside)
open ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge (bitWords mem_bitWords)

set_option maxHeartbeats 3200000
set_option maxRecDepth 17000

abbrev Frame := ((State × State) × Names) × Rows

def prepare (s : State) (g : Names) : Frame :=
  (((TwoBitContraction.localBase s g,rightBase s g),g),CutStream.cutRows s.1 g)

def leftReply (cap : Nat) (p : Frame) (w : Word) : Option Bool :=
  Component.solvePieces cap (query false p.1.1.1 p.1.2 p.2 w)

def rightReply (cap : Nat) (p : Frame) (w : Word) : Option Bool :=
  Component.solvePieces cap (query true p.1.1.2 p.1.2 p.2 w)

def meet : Option Bool × Option Bool → Option Bool
  | (some false,_) | (_,some false) => some false
  | (some true,some true) => some true
  | _ => none

def atWord (cap : Nat) (p : Frame) (w : Word) : Option Bool :=
  let l := leftReply cap p w
  if l == some false then some false else meet (l,rightReply cap p w)

theorem atWord_meet (cap : Nat) (p : Frame) (w : Word) :
    atWord cap p w = meet (leftReply cap p w,rightReply cap p w) := by
  cases h : leftReply cap p w with
  | none => simp [atWord,h]
  | some b =>
    cases b
    · simp [atWord,h,meet]
    · simp [atWord,h]

theorem atWord_false (cap : Nat) (p : Frame) (w : Word) :
    atWord cap p w = some false ↔ leftReply cap p w = some false ∨ rightReply cap p w = some false := by
  rw [atWord_meet]
  rcases leftReply cap p w with _ | (_|_) <;> rcases rightReply cap p w with _ | (_|_) <;> decide

theorem reply_exact {cap : Nat} {s : State} {g : Names} {w : Word} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2)
    (locality : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (fits : w.length = (CutStream.cutRows s.1 g).length)
    (got : atWord cap (prepare s g) w = some b) :
    b = true ↔ Left s g w ∧ Right s g w := by
  have hl (x : Bool) (h : leftReply cap (prepare s g) w = some x) :
      x = true ↔ Left s g w :=
    (Component.solvePieces_exact (fun r hr => width r (List.mem_filter.mp hr).1) h).trans
      (left_exact s locality fits)
  have hr (x : Bool) (h : rightReply cap (prepare s g) w = some x) :
      x = true ↔ Right s g w :=
    (Component.solvePieces_exact (fun r hr => width r (mem_outside.mp hr).1) h).trans
      (right_exact s g fits)
  rw [atWord_meet] at got
  rcases hL : leftReply cap (prepare s g) w with _ | (_|_) <;>
    rcases hR : rightReply cap (prepare s g) w with _ | (_|_) <;> simp_all [meet]

def wordTable (rankCap : Nat) : List (List Word) :=
  (List.range (rankCap+1)).map bitWords

def agenda (rankCap : Nat) (es : Rows) : List Word :=
  (wordTable rankCap)[es.length]?.getD []

theorem agenda_exact {rankCap : Nat} {es : Rows} (fits : es.length ≤ rankCap) :
    agenda rankCap es = bitWords es.length := by
  have h : es.length < (wordTable rankCap).length := by simpa [wordTable] using Nat.lt_succ_of_le fits
  rw [agenda,← List.getD_eq_getElem?_getD,List.getD_eq_getElem _ _ h]
  simp [wordTable]

def verdict (rs : List (Option Bool)) : Option Bool :=
  if rs.any (· == some true) then some true else
    if rs.all (· == some false) then some false else none

def scan (rankCap localCap : Nat) (p : Frame) : Option Bool :=
  if p.2.length ≤ rankCap then verdict ((agenda rankCap p.2).map (atWord localCap p)) else none

def offer (rankCap localCap : Nat) (s : State) (g : Names) : Option Bool :=
  scan rankCap localCap (prepare s g)

theorem offer_exact {rankCap localCap : Nat} {s : State} {g : Names} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2)
    (locality : CutStream.LocalOn (TwoTerminal.localRows s.2 g) g)
    (got : offer rankCap localCap s g = some b) : b = true ↔ Satisfiable s := by
  let p := prepare s g
  let ws := bitWords p.2.length
  let rs := ws.map (atWord localCap p)
  by_cases fits : p.2.length ≤ rankCap
  · have out : verdict rs = some b := by
      change scan rankCap localCap p = some b at got
      simpa only [scan,fits,ite_true,agenda_exact fits,rs,ws] using got
    have each (w : Word) (hw : w ∈ ws) (x : Bool) (known : atWord localCap p w = some x) :
        x = true ↔ Left s g w ∧ Right s g w := reply_exact width locality ((mem_bitWords p.2.length w).mp hw) known
    by_cases yes : rs.any (· == some true) = true
    · have bit : true = b := by simpa [verdict,yes] using out
      obtain ⟨r,listed,sat⟩ := List.any_eq_true.mp yes
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp listed
      have model := (cut_exact s locality).mpr ⟨w,hw,(each w hw true (beq_iff_eq.mp sat)).mp rfl⟩
      simp [← bit,model]
    · by_cases no : rs.all (· == some false) = true
      · have bit : false = b := by simpa [verdict,yes,no] using out
        have impossible (model : Satisfiable s) : False := by
          obtain ⟨w,hw,f⟩ := (cut_exact s locality).mp model
          have bad := List.all_eq_true.mp no _ (List.mem_map_of_mem hw)
          exact Bool.false_ne_true ((each w hw false (beq_iff_eq.mp bad)).mpr f)
        exact iff_of_false (bit ▸ Bool.false_ne_true) impossible
      · simp [verdict,yes,no] at out
  · change scan rankCap localCap p = some b at got
    simp [scan,fits] at got

def pick (rankCap localCap : Nat) (s : State) : Option Bool :=
  (Marginal.layout s).findSome? (offer rankCap localCap s)

theorem pick_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (got : pick rankCap localCap s = some b) :
    b = true ↔ Satisfiable s := by
  obtain ⟨g,used,hit⟩ := List.exists_of_findSome?_eq_some got
  exact offer_exact width (CutStream.layout_local used) hit

def solveResidual (rankCap localCap : Nat) (s : State) : Option Bool :=
  (pick rankCap localCap s).orElse fun _ => ExteriorGate.solveResidual localCap s

theorem solveResidual_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (width : ∀ r ∈ s.2,r.length ≤ 2) (got : solveResidual rankCap localCap s = some b) :
    b = true ↔ Satisfiable s :=
  BinaryTorsoPath.Mixed.orElse_sound (fun _ => pick_exact width) (fun _ => ExteriorGate.solveResidual_exact width) got


theorem agenda_count {rankCap : Nat} {es : Rows} (fits : es.length ≤ rankCap) :
    (agenda rankCap es).length = 2^es.length := by
  rw [agenda_exact fits]
  generalize es.length = n
  induction n with
  | zero => rfl
  | succ n ih => simp only [bitWords,List.length_append,List.length_map,ih,pow_succ]; omega

def branch (rankCap localCap n : Nat) (phase : Bool) (es : Rows) : Option Bool :=
  pick rankCap localCap (Orientation.reduced n phase es)

def attempt (rankCap localCap : Nat) (s : State) : Option Bool :=
  if Orientation.recognized s then
    Orientation.merge (branch rankCap localCap (Boundary.header s) false s.1,
      branch rankCap localCap (Boundary.header s) true s.1)
  else none

private theorem attempt_exact {rankCap localCap : Nat} {s : State} {b : Bool}
    (hit : attempt rankCap localCap s = some b) : b = true ↔ Satisfiable s := by
  by_cases supported : Orientation.recognized s = true
  · have out : Orientation.merge (branch rankCap localCap (Boundary.header s) false s.1,
        branch rankCap localCap (Boundary.header s) true s.1) = some b := by
      simpa only [attempt,supported,ite_true] using hit
    have each (t x : Bool) (got : branch rankCap localCap (Boundary.header s) t s.1 = some x) :
        x = true ↔ Satisfiable (Orientation.reduced (Boundary.header s) t s.1) :=
      pick_exact (Orientation.formula_width _ _) got
    have joined {l r : Option Bool} {P Q : Prop}
        (hl : ∀ x, l = some x → (x = true ↔ P)) (hr : ∀ x, r = some x → (x = true ↔ Q))
        (known : Orientation.merge (l,r) = some b) : b = true ↔ P ∨ Q := by
      rcases l with _ | (_|_) <;> rcases r with _ | (_|_) <;> simp_all [Orientation.merge]
    exact (joined (each false) (each true) out).trans
      (Orientation.orientations_exact ((Orientation.recognized_exact s).mp supported)).symm
  · simp [attempt,supported] at hit

def tryCNF (rankCap localCap : Nat) (f : CNF Nat) : Option Bool :=
  (attempt rankCap localCap (TwoEdgePaths.image f)).orElse fun _ => ExteriorGate.tryCNF localCap f

theorem tryCNF_exact {rankCap localCap : Nat} {f : CNF Nat} {b : Bool}
    (hit : tryCNF rankCap localCap f = some b) : b = true ↔ f ∈ ThreeSAT :=
  BinaryTorsoPath.Mixed.orElse_sound
    (fun _ got => (attempt_exact got).trans (TwoEdgePaths.image_exact f)) (fun _ => ExteriorGate.tryCNF_exact) hit

#print axioms agenda_count
#print axioms tryCNF_exact

#print axioms atWord_meet
#print axioms atWord_false
#print axioms reply_exact
#print axioms offer_exact
#print axioms pick_exact
#print axioms solveResidual_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PartialJoin
