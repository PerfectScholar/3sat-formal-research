import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorLocalScope
import CslibFrontier.Computability.Complexity.Problems.TwoSAT

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Binary

open SignedSharing (Form)
open LocalScope (pieces)
open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1700000

def ban (ns : List Nat) (word : List Bool) : Cslib.Logic.PL.Clause Nat :=
  (ns.zip word).map fun entry => (entry.1,!entry.2)

theorem ban_false (a : Nat → Bool) {ns : List Nat} {word : List Bool}
    (full : word.length = ns.length) : (ban ns word).eval a = false ↔ word = ns.map a := by
  induction ns generalizing word with
  | nil =>
    have empty : word = [] := List.length_eq_zero_iff.mp full
    subst word
    simp [ban,Cslib.Logic.PL.Clause.eval_nil]
  | cons x tail ih =>
    cases word with
    | nil => simp at full
    | cons bit rest =>
      have lengthTail : rest.length = tail.length := Nat.succ.inj full
      change Cslib.Logic.PL.Clause.eval a ((x,!bit) :: ban tail rest) = false ↔
        bit :: rest = a x :: tail.map a
      rw [Cslib.Logic.PL.Clause.eval_cons,Bool.or_eq_false_iff,ih lengthTail,List.cons.injEq]
      cases bit <;> cases hx : a x <;> simp [Cslib.Logic.PL.Literal.eval,hx]

theorem ban_width (ns : List Nat) (word : List Bool) : (ban ns word).length ≤ ns.length := by
  rw [ban,List.length_map,List.length_zip]
  exact Nat.min_le_left ..

abbrev Reading := List Bool × Option Bool

def readingsAt (width cap : Nat) (pins : Ports.Ends) (f : Form) (ns : List Nat) : List Reading :=
  (casesAt width ns).map fun word => (word,Dominance.solve cap (conditioned (f,pins) ns word))

def readings (cap : Nat) (pins : Ports.Ends) (f : Form) (ns : List Nat) : List Reading :=
  readingsAt 2 cap pins f ns

def summarize (ns : List Nat) (tab : List Reading) : Option (CNF Nat) :=
  if tab.all (fun r => r.2.isSome) then
    some ((tab.filter fun r => r.2 == some false).map fun r => ban ns r.1)
  else none

def compilePieceAt (width cap : Nat) (pins : Ports.Ends) (ks : List Nat) (f : Form) : Option (CNF Nat) :=
  let ns := LocalScope.scope ks f
  if ns.length ≤ width then summarize ns (readingsAt width cap pins f ns) else none

def compilePiece (cap : Nat) (pins : Ports.Ends) (ks : List Nat) (f : Form) : Option (CNF Nat) :=
  compilePieceAt 2 cap pins ks f

section
attribute [local irreducible] conditioned Dominance.solve casesAt LocalScope.scope

theorem readingsAt_count {width cap : Nat} {pins : Ports.Ends} {f : Form} {ns : List Nat}
    (small : ns.length ≤ width) : (readingsAt width cap pins f ns).length = 2^ns.length := by
  rw [readingsAt,List.length_map,assignments_count small]

theorem readings_count {cap : Nat} {pins : Ports.Ends} {f : Form} {ns : List Nat}
    (small : ns.length ≤ 2) : (readings cap pins f ns).length ≤ 4 := by
  rw [readings,readingsAt_count small]
  exact Nat.pow_le_pow_right (by decide) small

theorem summarize_spec {width : Nat} {ns : List Nat} {ask : List Bool → Option Bool}
    {wanted : (Nat → Bool) → Prop} {g : CNF Nat} (small : ns.length ≤ width)
    (hit : summarize ns ((casesAt width ns).map fun w => (w,ask w)) = some g)
    (sound : ∀ a b, ask (ns.map a) = some b → (b = true ↔ wanted a)) :
    (∀ r ∈ g, r.length ≤ ns.length) ∧ ∀ a : Nat → Bool, g.eval a = true ↔ wanted a := by
  let tab := (casesAt width ns).map fun w => (w,ask w)
  change summarize ns tab = some g at hit
  unfold summarize at hit
  split at hit
  · rename_i ready
    obtain rfl := (Option.some.inj hit).symm
    refine ⟨?_,?_⟩
    · intro r used
      obtain ⟨entry,_,rfl⟩ := List.mem_map.mp used
      exact ban_width ns entry.1
    · intro a
      have full : (ns.map a).length = ns.length := List.length_map _
      have own : ns.map a ∈ casesAt width ns := by
        rw [casesAt_exact small,words_exact]
        exact full
      have member : (ns.map a,ask (ns.map a)) ∈ tab := List.mem_map_of_mem own
      have done := List.all_eq_true.mp ready _ member
      cases report : ask (ns.map a) with
      | none => simp [report] at done
      | some answer =>
        have correct := sound a answer report
        have same (r : Reading) (seen : r ∈ tab) :
            r.1 ∈ casesAt width ns ∧ r.2 = ask r.1 := by
          obtain ⟨word,inWords,rfl⟩ := List.mem_map.mp seen
          exact ⟨inWords,rfl⟩
        constructor
        · intro valid
          apply correct.mp
          cases answer with
          | true => rfl
          | false =>
            have forbidden : (ns.map a,ask (ns.map a)) ∈ tab.filter (fun r => r.2 == some false) :=
              List.mem_filter.mpr ⟨member,by simp [report]⟩
            have yes := (CNF.eval_eq_true_iff ..).mp valid _ (List.mem_map_of_mem forbidden)
            have no := (ban_false a full).mpr rfl
            rw [no] at yes
            contradiction
        · intro valid
          have yes := correct.mpr valid
          apply (CNF.eval_eq_true_iff ..).mpr
          intro row used
          obtain ⟨entry,kept,rfl⟩ := List.mem_map.mp used
          obtain ⟨seen,reject⟩ := List.mem_filter.mp kept
          have fromTab := same entry seen
          have size := fromTab.1
          rw [casesAt_exact small,words_exact] at size
          cases val : (ban ns entry.1).eval a with
          | true => rfl
          | false =>
            have eq := (ban_false a size).mp val
            have negative : entry.2 = some false := beq_iff_eq.mp reject
            rw [fromTab.2,eq,report,yes] at negative
            contradiction
  · cases hit

theorem compilePieceAt_spec {width cap : Nat} {pins : Ports.Ends} {ks : List Nat} {f : Form}
    {g : CNF Nat} (hit : compilePieceAt width cap pins ks f = some g) :
    (∀ r ∈ g, r.length ≤ width) ∧
      ∀ a : Nat → Bool, g.eval a = true ↔
        Pinned (conditioned (f,pins) (LocalScope.scope ks f) ((LocalScope.scope ks f).map a)) := by
  let ns := LocalScope.scope ks f
  let ask := fun word => Dominance.solve cap (conditioned (f,pins) ns word)
  change (if ns.length ≤ width then summarize ns ((casesAt width ns).map fun w => (w,ask w)) else none) =
    some g at hit
  split at hit
  · rename_i fits
    obtain ⟨bound,exactness⟩ := summarize_spec fits hit (fun _ _ h => Dominance.solve_sound h)
    exact ⟨fun r used => (bound r used).trans fits,exactness⟩
  · cases hit

theorem compilePiece_spec {cap : Nat} {pins : Ports.Ends} {ks : List Nat} {f : Form}
    {g : CNF Nat} (hit : compilePiece cap pins ks f = some g) :
    (∀ r ∈ g, r.length ≤ 2) ∧ ∀ a : Nat → Bool, g.eval a = true ↔
      Pinned (conditioned (f,pins) (LocalScope.scope ks f) ((LocalScope.scope ks f).map a)) :=
  compilePieceAt_spec hit

theorem compilePieceAt_fits {width cap : Nat} {pins : Ports.Ends} {ks : List Nat} {f : Form}
    {g : CNF Nat} (hit : compilePieceAt width cap pins ks f = some g) :
    (LocalScope.scope ks f).length ≤ width := by
  let ns := LocalScope.scope ks f
  change (if ns.length ≤ width then summarize ns (readingsAt width cap pins f ns) else none) = some g at hit
  split at hit
  · assumption
  · cases hit

theorem compilePieceAt_eq_binary {width cap : Nat} {pins : Ports.Ends} {ks : List Nat} {f : Form}
    (enough : 2 ≤ width) (small : (LocalScope.scope ks f).length ≤ 2) :
    compilePieceAt width cap pins ks f = compilePiece cap pins ks f := by
  let ns := LocalScope.scope ks f
  have fit : ns.length ≤ width := small.trans enough
  have wordsEq : casesAt width ns = casesAt 2 ns := (casesAt_exact fit).trans (casesAt_exact small).symm
  unfold compilePiece compilePieceAt readingsAt
  change (if ns.length ≤ width then summarize ns ((casesAt width ns).map _) else none) =
    (if ns.length ≤ 2 then summarize ns ((casesAt 2 ns).map _) else none)
  rw [ite_eq_left fit,ite_eq_left small,wordsEq]

end

def pieceReports (cap : Nat) (p : Shared.Layout) : List (Option (CNF Nat)) :=
  (pieces p).map (compilePiece cap p.1 p.2.1)

def assemble (pins : Ports.Ends) (reports : List (Option (CNF Nat))) : Option (CNF Nat) :=
  if reports.all Option.isSome then
    some ([(pins.1,true)] :: [(pins.2,false)] :: reports.flatMap (fun result => result.getD []))
  else none

theorem assemble_present {pins : Ports.Ends} {reports : List (Option (CNF Nat))} {g : CNF Nat}
    (hit : assemble pins reports = some g) {out : Option (CNF Nat)} (used : out ∈ reports) :
    ∃ sub, out = some sub := by
  unfold assemble at hit
  split at hit
  · rename_i ready
    have present := List.all_eq_true.mp ready _ used
    cases out with
    | none => contradiction
    | some sub => exact ⟨sub,rfl⟩
  · cases hit

theorem assemble_bounded_spec {k : Nat} {pins : Ports.Ends} {reports : List (Option (CNF Nat))}
    {g : CNF Nat} (units : 1 ≤ k)
    (hit : assemble pins reports = some g)
    (small : ∀ sub, some sub ∈ reports → ∀ row ∈ sub, row.length ≤ k) :
    (∀ r ∈ g, r.length ≤ k) ∧ ∀ a : Nat → Bool, g.eval a = true ↔
      a pins.1 = true ∧ a pins.2 = false ∧ ∀ sub, some sub ∈ reports → sub.eval a = true := by
  have member (r : Cslib.Logic.PL.Clause Nat) :
      r ∈ reports.flatMap (fun out => out.getD []) ↔
        ∃ sub, some sub ∈ reports ∧ r ∈ sub := by
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨out,used,inside⟩
      obtain ⟨sub,rfl⟩ := assemble_present hit used
      exact ⟨sub,used,inside⟩
    · rintro ⟨sub,used,inside⟩
      exact ⟨some sub,used,inside⟩
  unfold assemble at hit
  split at hit
  · obtain rfl := (Option.some.inj hit).symm
    refine ⟨?_,?_⟩
    · intro r used
      rcases List.mem_cons.mp used with rfl | rest
      · exact units
      rcases List.mem_cons.mp rest with rfl | tail
      · exact units
      obtain ⟨sub,used,inside⟩ := (member r).mp tail
      exact small sub used r inside
    · intro a
      rw [CNF.eval_cons,CNF.eval_cons,Bool.and_eq_true,Bool.and_eq_true]
      simp only [Cslib.Logic.PL.Clause.eval_cons,Cslib.Logic.PL.Clause.eval_nil,Bool.or_false,
        Cslib.Logic.PL.Literal.eval]
      have fixed (x : Nat) (b : Bool) : ((a x == b) = true) ↔ a x = b := beq_iff_eq
      rw [fixed,fixed]
      refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
      simp only [CNF.eval_eq_true_iff]
      constructor
      · intro global sub used r inside
        exact global r ((member r).mpr ⟨sub,used,inside⟩)
      · intro all r used
        obtain ⟨sub,seen,inside⟩ := (member r).mp used
        exact all sub seen r inside
  · cases hit

theorem assemble_spec {pins : Ports.Ends} {reports : List (Option (CNF Nat))} {g : CNF Nat}
    (hit : assemble pins reports = some g)
    (small : ∀ sub, some sub ∈ reports → ∀ row ∈ sub, row.length ≤ 2) :
    (∀ r ∈ g, r.length ≤ 2) ∧ ∀ a : Nat → Bool, g.eval a = true ↔
      a pins.1 = true ∧ a pins.2 = false ∧ ∀ sub, some sub ∈ reports → sub.eval a = true :=
  assemble_bounded_spec (by decide) hit small

theorem assemble_total {pins : Ports.Ends} {reports : List (Option (CNF Nat))}
    (ready : ∀ out ∈ reports, ∃ sub, out = some sub) : ∃ g, assemble pins reports = some g := by
  have all : reports.all Option.isSome = true := List.all_eq_true.mpr (by
    intro out used
    obtain ⟨sub,rfl⟩ := ready out used
    rfl)
  rw [assemble,ite_eq_left all]
  exact ⟨_,rfl⟩

def compile (cap : Nat) (q : Query) (candidates : List Nat) : Option (CNF Nat) :=
  assemble q.2 (pieceReports cap (Shared.layout q (boundaryNames q candidates)))

section
attribute [local irreducible] compilePiece conditioned Shared.layout boundaryNames pieces LocalScope.scope

theorem compile_spec {cap : Nat} {q : Query} {candidates : List Nat} {g : CNF Nat}
    (hit : compile cap q candidates = some g) :
    (∀ r ∈ g, r.length ≤ 2) ∧ (g.Satisfiable ↔ Pinned q) := by
  let ks := boundaryNames q candidates
  let fs := pieces (Shared.layout q ks)
  let reports := fs.map (compilePiece cap q.2 ks)
  have layoutHeader : (Shared.layout q ks).1 = q.2 ∧ (Shared.layout q ks).2.1 = ks := by
    unfold Shared.layout
    exact ⟨rfl,rfl⟩
  unfold compile pieceReports at hit
  rw [layoutHeader.1,layoutHeader.2] at hit
  change assemble q.2 reports = some g at hit
  have small (sub : CNF Nat) (used : some sub ∈ reports) : ∀ r ∈ sub, r.length ≤ 2 := by
    obtain ⟨_,_,found⟩ := List.mem_map.mp used
    exact (compilePiece_spec found).1
  obtain ⟨width,meaning⟩ := assemble_spec hit small
  refine ⟨width,?_⟩
  have unique : ks.Nodup := by
    unfold ks boundaryNames
    exact List.nodup_dedup _
  have hi : q.2.1 ∉ ks := fun h => (boundaryNames_exact.mp h).2.1 rfl
  have lo : q.2.2 ∉ ks := fun h => (boundaryNames_exact.mp h).2.2 rfl
  rw [LocalScope.pieces_exact unique hi lo]
  apply exists_congr
  intro a
  rw [meaning]
  refine and_congr_right (fun _ => and_congr_right (fun _ => ?_))
  constructor
  · intro all f used
    have listed : compilePiece cap q.2 ks f ∈ reports := List.mem_map_of_mem used
    obtain ⟨sub,found⟩ := assemble_present hit listed
    exact ((compilePiece_spec found).2 a).mp (all sub (found ▸ listed))
  · intro all sub used
    obtain ⟨f,kept,found⟩ := List.mem_map.mp used
    exact ((compilePiece_spec found).2 a).mpr (all f kept)

end

def solve (cap : Nat) (q : Query) (candidates : List Nat) : Option Bool :=
  (compile cap q candidates).map TwoSAT.solve

theorem solve_sound {cap : Nat} {q : Query} {candidates : List Nat} {answer : Bool}
    (hit : solve cap q candidates = some answer) : answer = true ↔ Pinned q := by
  unfold solve at hit
  cases found : compile cap q candidates with
  | none => simp [found] at hit
  | some g =>
    have equal : TwoSAT.solve g = answer := by simpa [found] using hit
    have spec := compile_spec found
    rw [← equal,TwoSAT.solve_eq_true_iff_mem,mem_TwoSAT,and_iff_right spec.1,spec.2]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Binary
