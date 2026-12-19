
import ResidualCyclicWindowRelativeBinaryArmUniformPathNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath.PathCut

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open AffineRelativeBasis (holds_append)

set_option maxHeartbeats 3500000
set_option maxRecDepth 15000

def linkGuards (m i : Nat) : List Nat :=
  if i < m then [slot m i 0, slot m i 1, slot m i 2] else [pad m]

def wires (m : Nat) : Rows :=
  differ (size m) m :: (List.range (m+1)).flatMap fun i =>
    (linkGuards m i).map (wire (size m) i)

def outsideRow (m : Nat) (e : AffineEquation Nat) : Bool :=
  e.vars.all fun v => !(targetNames (size m)).contains v

def exterior (m : Nat) (g : Rows) : Rows := g.filter (outsideRow m)

def hasRow (g : Rows) (e : AffineEquation Nat) : Bool :=
  g.any fun r => decide (e = r)

def recognized (m : Nat) (g : Rows) : Bool :=
  let known := wires m
  known.all (hasRow g) && g.all fun r => outsideRow m r || hasRow known r

theorem outsideRow_exact (m : Nat) (e : AffineEquation Nat) :
    outsideRow m e = true ↔ ∀ v ∈ e.vars, v ∉ targetNames (size m) := by
  simp [outsideRow, List.all_eq_true]

theorem hasRow_exact (g : Rows) (e : AffineEquation Nat) :
    hasRow g e = true ↔ e ∈ g := by
  simp [hasRow, List.any_eq_true]

theorem recognized_exact (m : Nat) (g : Rows) :
    recognized m g = true ↔
      (∀ e ∈ wires m, e ∈ g) ∧ (∀ e ∈ g, outsideRow m e = true ∨ e ∈ wires m) := by
  simp only [recognized, Bool.and_eq_true, List.all_eq_true, hasRow_exact, Bool.or_eq_true]

theorem recognized_split {m : Nat} {g : Rows} (ok : recognized m g = true) (a : Nat → Bool) :
    g.Holds a ↔ (exterior m g).Holds a ∧ (wires m).Holds a := by
  obtain ⟨forward, back⟩ := (recognized_exact m g).mp ok
  constructor
  · intro h
    exact ⟨fun e he => h e (List.mem_filter.mp he).1, fun e he => h e (forward e he)⟩
  · rintro ⟨outer, inner⟩ e he
    rcases back e he with h | h
    · exact outer e (List.mem_filter.mpr ⟨he, h⟩)
    · exact inner e h

def side (m i : Nat) (right : Bool) : List Nat :=
  (List.range (start m)).filter fun v => if right then decide (i < v) else decide (v ≤ i)

def cutPins (m i : Nat) (right : Bool) : Rows :=
  (linkGuards m i ++ side m i right).map fun v => pin v false

theorem cutPins_exact (m i : Nat) (right : Bool) (a : Nat → Bool) :
    (cutPins m i right).Holds a ↔
      (∀ v ∈ linkGuards m i, a v = false) ∧ (∀ v ∈ side m i right, a v = false) := by
  simp only [cutPins, AffineSystem.Holds, List.forall_mem_map, List.forall_mem_append, pin_exact]

private theorem vertex_lt {m v : Nat} (hv : v < start m) : v < size m := by
  unfold size pad slot
  omega

private theorem link_member {m i v : Nat} (hi : i ≤ m) (hv : v ∈ linkGuards m i) :
    v < size m ∧ ∃ j < 3, v = slot m i j := by
  by_cases h : i < m
  · simp only [linkGuards, h, ite_true, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact ⟨by unfold size pad slot; omega, 0, by decide, rfl⟩
    · exact ⟨by unfold size pad slot; omega, 1, by decide, rfl⟩
    · exact ⟨by unfold size pad slot; omega, 2, by decide, rfl⟩
  · have eq : i = m := by omega
    subst i
    simp [linkGuards] at hv
    subst v
    exact ⟨by unfold size; omega, 0, by decide, rfl⟩

private theorem vertex_or_link {m v : Nat} (hv : v < size m) :
    v < start m ∨ ∃ i ≤ m, v ∈ linkGuards m i := by
  by_cases h : v < start m
  · exact Or.inl h
  · apply Or.inr
    by_cases hp : v = pad m
    · exact ⟨m, le_rfl, by simp [linkGuards, hp]⟩
    · let i := (v - start m) / 3
      let j := (v - start m) % 3
      have hlo : start m ≤ v := by omega
      have hhi : v < pad m := by unfold size at hv; omega
      have hi : i < m := by dsimp [i]; unfold pad slot at hhi; omega
      have hj : j < 3 := Nat.mod_lt _ (by decide)
      have eq : v = slot m i j := by unfold slot; dsimp [i,j]; omega
      refine ⟨i, Nat.le_of_lt hi, ?_⟩
      have js : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases js with hz | hz | hz <;> simp [linkGuards, hi, eq, hz]

def read (m : Nat) (a : Nat → Bool) (i : Nat) : Bool := a (size m + i)

def WireOK (m : Nat) (a : Nat → Bool) : Prop :=
  read m a 0 ≠ read m a (m+1) ∧
    ∀ i ≤ m, ∀ v ∈ linkGuards m i, read m a v = edgeValue (read m a) i

private theorem wire_read (m i v : Nat) (a : Nat → Bool) :
    (wire (size m) i v).Holds a ↔ read m a v = edgeValue (read m a) i := by
  unfold read edgeValue
  cases hi : a (size m+i) <;> cases hj : a (size m+(i+1)) <;>
    cases hv : a (size m+v) <;> simp [wire, AffineEquation.Holds, hi, hj, hv] <;> decide

private theorem differ_read (m : Nat) (a : Nat → Bool) :
    (differ (size m) m).Holds a ↔ read m a 0 ≠ read m a (m+1) := by
  unfold read
  rw [Nat.add_zero]
  cases h : a (size m) <;> cases t : a (size m+(m+1)) <;>
    simp [differ, AffineEquation.Holds, h, t] <;> decide

theorem wires_exact (m : Nat) (a : Nat → Bool) : (wires m).Holds a ↔ WireOK m a := by
  simp only [wires, WireOK, AffineSystem.Holds, List.forall_mem_cons, List.forall_mem_flatMap,
    List.forall_mem_map, List.mem_range, Nat.lt_succ_iff, differ_read, wire_read]

def draw (m : Nat) (z a : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ targetNames (size m) then targetValue m z (v-size m) else a v

private theorem draw_off (m : Nat) (z a : Nat → Bool) :
    Cofactor.AgreesOutside (targetNames (size m)) (draw m z a) a :=
  fun _ off => ite_eq_right off

private theorem target_off {m v : Nat} (hv : v < size m) : v ∉ targetNames (size m) :=
  fun h => Nat.not_le_of_gt hv ((targetNames_exact ..).mp h).1

private theorem draw_read (m : Nat) (z a : Nat → Bool) {v : Nat} (hv : v < size m) :
    read m (draw m z a) v = targetValue m z v := by
  have inside := (targetNames_exact (size m) (size m+v)).mpr (by omega)
  simp [read, draw, inside]

private theorem draw_vertex (m : Nat) (z a : Nat → Bool) {v : Nat} (hv : v < start m) :
    read m (draw m z a) v = z v := by
  rw [draw_read m z a (vertex_lt hv)]
  simp [targetValue, hv]

private theorem draw_link (m : Nat) (z a : Nat → Bool) {i v : Nat}
    (hi : i ≤ m) (hv : v ∈ linkGuards m i) :
    read m (draw m z a) v = edgeValue z i := by
  obtain ⟨hv', j, hj, rfl⟩ := link_member hi hv
  rw [draw_read m z a hv']
  have low : ¬ slot m i j < start m := by
    unfold slot
    omega
  have index : (slot m i j - start m)/3 = i := by
    unfold slot
    omega
  simp [targetValue, low, index]

private theorem first_cut (m : Nat) (z : Nat → Bool) (h₀ : z 0 = false)
    (hend : z (m+1) = true) : ∃ i ≤ m, (∀ v ≤ i, z v = false) ∧ z (i+1) = true := by
  have someTrue : ∃ i, i ≤ m ∧ z (i+1) = true := ⟨m, le_rfl, hend⟩
  have found := Nat.find_spec someTrue
  refine ⟨Nat.find someTrue, found.1, ?_, found.2⟩
  intro v hv
  cases v with
  | zero => exact h₀
  | succ v =>
    apply Bool.eq_false_iff.mpr
    intro on
    have earlier := Nat.find_min' someTrue (show v ≤ m ∧ z (v+1) = true from ⟨by omega, on⟩)
    omega

private theorem pins_of_cut {m i : Nat} {right : Bool} {a : Nat → Bool} (hi : i ≤ m)
    (w : WireOK m a) (b : (board (size m)).eval a = true)
    (crosses : edgeValue (read m a) i = false) (noSide : ∀ v ∈ side m i right, read m a v = false) :
    (cutPins m i right).Holds a := by
  have force := (board_exact (size m) a).mp b
  have off (v : Nat) (hv : v < size m) (zero : read m a v = false) : a v = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    have yes : read m a v = true := force v hv on
    simp [zero] at yes
  apply (cutPins_exact m i right a).mpr
  exact ⟨fun v hv => off v (link_member hi hv).1 ((w.2 i hi v hv).trans crosses),
    fun v hv => off v (vertex_lt (List.mem_range.mp (List.mem_filter.mp hv).1)) (noSide v hv)⟩

theorem cut_from_model {m : Nat} {a : Nat → Bool} (w : WireOK m a)
    (b : (board (size m)).eval a = true) :
    ∃ i ≤ m, ∃ right, (cutPins m i right).Holds a := by
  let z := read m a
  cases h₀ : z 0 with
  | false =>
    have hend : z (m+1) = true := by
      have h : z 0 ≠ z (m+1) := w.1
      simpa [h₀] using h
    obtain ⟨i, hi, zero, on⟩ := first_cut m z h₀ hend
    refine ⟨i, hi, false, pins_of_cut hi w b ?_ ?_⟩
    · simp [edgeValue, zero i le_rfl, on, z]
    · intro v hv
      have le : v ≤ i := by simpa [side] using (List.mem_filter.mp hv).2
      exact zero v le
  | true =>
    have hend : z (m+1) = false := by
      have h : z 0 ≠ z (m+1) := w.1
      simpa [h₀] using h
    let rev (v : Nat) : Bool := z (m+1-v)
    obtain ⟨j, hj, zero, on⟩ := first_cut m rev (by simpa [rev] using hend) (by simpa [rev] using h₀)
    let i := m-j
    have hi : i ≤ m := Nat.sub_le ..
    have left : z i = true := by
      have eq : m+1-(j+1)=i := by dsimp [i]; omega
      simpa [rev, eq] using on
    have right : z (i+1) = false := by
      have eq : m+1-j=i+1 := by dsimp [i]; omega
      simpa [rev, eq] using zero j le_rfl
    refine ⟨i, hi, true, pins_of_cut hi w b ?_ ?_⟩
    · simp [edgeValue, left, right, z]
    · intro v hv
      have bound := List.mem_range.mp (List.mem_filter.mp hv).1
      have gt : i < v := by simpa [side] using (List.mem_filter.mp hv).2
      have le : m+1-v ≤ j := by dsimp [i] at gt; omega
      have eq : m+1-(m+1-v)=v := by unfold start at bound; omega
      simpa [rev, eq] using zero (m+1-v) le

private def cutValue (i : Nat) (right : Bool) (v : Nat) : Bool :=
  if right then decide (v ≤ i) else decide (i < v)

private theorem cut_ends {m i : Nat} (hi : i ≤ m) (right : Bool) :
    cutValue i right 0 ≠ cutValue i right (m+1) := by
  have upper : i < m+1 := by omega
  cases right <;> simp [cutValue, upper, Nat.not_le_of_gt upper]

private theorem cut_edge {i j : Nat} (right : Bool) (ne : j ≠ i) :
    edgeValue (cutValue i right) j = true := by
  by_cases h : j < i
  · have h' : j+1 ≤ i := by omega
    cases right <;> simp [edgeValue, cutValue, Nat.le_of_lt h, h', Nat.not_lt_of_ge h',
      Nat.not_lt_of_ge (Nat.le_of_lt h)]
  · have h' : i < j := by omega
    have h'' : i < j+1 := by omega
    cases right <;> simp [edgeValue, cutValue, h', h'', Nat.not_le_of_gt h', Nat.not_le_of_gt h'']

private theorem cut_false {m i v : Nat} {right : Bool} (hv : v < start m)
    (zero : cutValue i right v = false) : v ∈ side m i right := by
  cases right <;> simp_all [side, cutValue]

theorem model_from_cut {m i : Nat} {right : Bool} {a : Nat → Bool} (hi : i ≤ m)
    (pins : (cutPins m i right).Holds a) :
    ∃ b, Cofactor.AgreesOutside (targetNames (size m)) b a ∧
      (wires m).Holds b ∧ (board (size m)).eval b = true := by
  let z := cutValue i right
  let b := draw m z a
  have vr (v : Nat) (hv : v < start m) : read m b v = z v := draw_vertex m z a hv
  have off := draw_off m z a
  have wireLaw : WireOK m b := by
    refine ⟨?_, ?_⟩
    · rw [vr 0 (by unfold start; omega), vr (m+1) (by unfold start; omega)]
      exact cut_ends hi right
    · intro j hj v hv
      rw [draw_link m z a hj hv]
      unfold edgeValue
      rw [vr j (by unfold start; omega), vr (j+1) (by unfold start; omega)]
  refine ⟨b, off, (wires_exact m b).mpr wireLaw, (board_exact (size m) b).mpr ?_⟩
  intro v hv active
  have on : a v = true := (off v (target_off hv)).symm.trans active
  obtain ⟨edgePins, vertexPins⟩ := (cutPins_exact m i right a).mp pins
  rcases vertex_or_link hv with vertex | ⟨j, hj, link⟩
  · change read m b v = true
    rw [vr v vertex]
    cases zero : z v with
    | true => rfl
    | false => simp [vertexPins v (cut_false vertex zero)] at on
  · change read m b v = true
    rw [draw_link m z a hj link]
    by_cases eq : j = i
    · subst j
      simp [edgePins v link] at on
    · exact cut_edge right eq

private theorem exterior_transport {m : Nat} {g : Rows} {a b : Nat → Bool}
    (off : Cofactor.AgreesOutside (targetNames (size m)) b a) :
    (exterior m g).Holds b ↔ (exterior m g).Holds a := by
  have same (e : AffineEquation Nat) (he : e ∈ exterior m g) : e.Holds b ↔ e.Holds a := by
    have outside := (outsideRow_exact m e).mp (List.mem_filter.mp he).2
    have maps : e.vars.map b = e.vars.map a :=
      List.map_congr_left fun v hv => off v (outside v hv)
    unfold AffineEquation.Holds
    rw [maps]
  exact ⟨fun h e he => (same e he).mp (h e he), fun h e he => (same e he).mpr (h e he)⟩

private theorem cut_transport {m i : Nat} {right : Bool} {a b : Nat → Bool} (hi : i ≤ m)
    (off : Cofactor.AgreesOutside (targetNames (size m)) b a) (pins : (cutPins m i right).Holds b) :
    (cutPins m i right).Holds a := by
  obtain ⟨edgePins, vertexPins⟩ := (cutPins_exact m i right b).mp pins
  apply (cutPins_exact m i right a).mpr
  exact ⟨fun v hv => (off v (target_off (link_member hi hv).1)).symm.trans (edgePins v hv),
    fun v hv => (off v (target_off (vertex_lt (List.mem_range.mp (List.mem_filter.mp hv).1)))).symm.trans
      (vertexPins v hv)⟩

theorem projection {m : Nat} {g : Rows} (ok : recognized m g = true) (a : Nat → Bool) :
    ((exterior m g).Holds a ∧ ∃ i ≤ m, ∃ right, (cutPins m i right).Holds a) ↔
      ∃ b, Cofactor.AgreesOutside (targetNames (size m)) b a ∧
        g.Holds b ∧ (board (size m)).eval b = true := by
  constructor
  · rintro ⟨ext, i, hi, right, pins⟩
    obtain ⟨b, off, wiresHold, yes⟩ := model_from_cut hi pins
    exact ⟨b, off, (recognized_split ok b).mpr ⟨exterior_transport off |>.mpr ext, wiresHold⟩, yes⟩
  · rintro ⟨b, off, h, yes⟩
    obtain ⟨ext, inner⟩ := (recognized_split ok b).mp h
    obtain ⟨i, hi, right, pins⟩ := cut_from_model ((wires_exact _ _).mp inner) yes
    exact ⟨(exterior_transport off).mp ext, i, hi, right, cut_transport hi off pins⟩

def candidates (m : Nat) : List (Nat × Bool) :=
  (List.range (m+1)).flatMap fun i => [(i, false), (i, true)]

theorem candidates_count (m : Nat) : (candidates m).length = 2*(m+1) := by
  unfold candidates
  have law (xs : List Nat) : (xs.flatMap fun i => [(i, false), (i, true)]).length = 2*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  rw [law, List.length_range]

theorem candidates_exact (m i : Nat) (right : Bool) :
    (i,right) ∈ candidates m ↔ i ≤ m := by
  cases right <;> simp [candidates]

def tryCuts (m : Nat) (g : Rows) : Bool :=
  let outer := exterior m g
  (candidates m).any fun (i,right) => XORSAT.solve (outer ++ cutPins m i right)

theorem tryCuts_exact {m : Nat} {g : Rows} (ok : recognized m g = true) :
    tryCuts m g = true ↔ Satisfiable (g, board (size m)) := by
  simp only [tryCuts, List.any_eq_true, Prod.exists, candidates_exact,
    XORSAT.solve_eq_true_iff]
  constructor
  · rintro ⟨i, right, hi, a, joined⟩
    have ext : (exterior m g).Holds a := fun e he => joined e (List.mem_append_left _ he)
    have pins : (cutPins m i right).Holds a := fun e he => joined e (List.mem_append_right _ he)
    obtain ⟨b, _, aff, sat⟩ := (projection ok a).mp ⟨ext, i, hi, right, pins⟩
    exact ⟨b, aff, sat⟩
  · rintro ⟨b, hb, sat⟩
    have off : Cofactor.AgreesOutside (targetNames (size m)) b b := fun _ _ => rfl
    obtain ⟨ext, i, hi, right, pins⟩ := (projection ok b).mpr ⟨b, off, hb, sat⟩
    refine ⟨i, right, hi, b, fun e he => ?_⟩
    rcases List.mem_append.mp he with h | h
    · exact ext e h
    · exact pins e h

def header (s : State) : Nat := (s.2.length-3)/4

def attempt (s : State) : Option Bool :=
  let m := header s
  if s.2 = board (size m) && recognized m s.1 then some (tryCuts m s.1) else none

theorem attempt_on_header {s : State} {m : Nat} (cnf : s.2 = board (size m)) :
    header s = m := by
  unfold header
  rw [cnf]
  simp [board, size, pad, slot, start]
  omega

theorem attempt_exact {s : State} {b : Bool} (h : attempt s = some b) :
    b = true ↔ Satisfiable s := by
  dsimp only [attempt] at h
  split at h
  · rename_i check
    have cs : s.2 = board (size (header s)) ∧ recognized (header s) s.1 = true := by
      simpa using check
    have eq : s.2 = board (size (header s)) := cs.1
    have st : s = (s.1, board (size (header s))) := Prod.ext rfl eq
    injection h with hb
    rw [← hb]
    exact (tryCuts_exact cs.2).trans (by rw [← st])
  · simp at h

def solveMixed (cap : Nat) (s : State) : Option Bool :=
  (attempt s).orElse fun _ => ParityPair.solveMixed cap s

theorem solveMixed_exact {cap : Nat} {s : State} {b : Bool} (h : solveMixed cap s = some b) :
    b = true ↔ Satisfiable s := by
  cases hat : attempt s with
  | none => exact ParityPair.solveMixed_exact (by simpa [solveMixed, hat] using h)
  | some x =>
    have hx : x = b := by simpa [solveMixed, hat] using h
    exact attempt_exact (hat.trans (congrArg some hx))

#print axioms projection
#print axioms candidates_count
#print axioms tryCuts_exact
#print axioms attempt_exact
#print axioms solveMixed_exact

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.UniformPath.PathCut
