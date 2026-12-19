import ResidualColourPairRigidAffineProjection

/-! Relative union with no copies of the shared guard in the emitted rows. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn Equations)
open GuardedParityPath.Cut.Streams
open GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome

abbrev Choices := Equations × Equations

def HoldsEither (q : Choices) (a : Nat → Bool) : Prop := q.1.Holds a ∨ q.2.Holds a

theorem holds_append (G F : Equations) (a : Nat → Bool) :
    (G ++ F).Holds a ↔ G.Holds a ∧ F.Holds a := by
  simp only [AffineSystem.Holds,List.forall_mem_append]

private theorem guard_rhs {B G : Equations} (live : XORSAT.solve (B ++ G) = true)
    {e : Eqn} (used : e ∈ B) : Parallels.rightRhs (B ++ G) e = e.rhs := by
  have source (a : Nat → Bool) (fit : (B ++ G).Holds a) : e.Holds a :=
    fit e (List.mem_append_left _ used)
  cases rhs : e.rhs
  · have forced : AffineWidthTwo.implies (B ++ G,Parallels.zeroRow e) = true := by
      apply (AffineWidthTwo.implies_exact ..).mpr
      intro a ha
      simpa only [Parallels.zeroRow,AffineEquation.Holds,rhs] using source a ha
    simp only [Parallels.rightRhs,forced,Bool.not_true]
  · have no : AffineWidthTwo.implies (B ++ G,Parallels.zeroRow e) = false := by
      apply Bool.eq_false_iff.mpr
      intro forced
      obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff ..).mp live
      have zero := (AffineWidthTwo.implies_exact ..).mp forced a fit
      have one := source a fit
      change (e.vars.map a).sum = false at zero
      change (e.vars.map a).sum = e.rhs at one
      exact Bool.false_ne_true (zero.symm.trans (one.trans rhs))
    simp only [Parallels.rightRhs,no,Bool.not_false]

private theorem reframe_guard {B G : Equations} (live : XORSAT.solve (B ++ G) = true) :
    Parallels.reframe B (B ++ G) = B := by
  unfold Parallels.reframe
  conv => rhs; rw [← List.map_id B]
  apply List.map_congr_left
  intro e used
  change AffineEquation.mk e.vars (Parallels.rightRhs (B ++ G) e) = e
  rw [guard_rhs live used]

theorem relative_join_exact {B F G : Equations}
    (parallel : Parallels.parallel (B ++ F) (B ++ G) = true)
    (live : XORSAT.solve (B ++ G) = true) {a : Nat → Bool} (guard : B.Holds a) :
    (Parallels.join F (B ++ G)).Holds a ↔ F.Holds a ∨ G.Holds a := by
  have equivalent := Parallels.reframe_exact ((Parallels.parallel_exact ..).mp parallel)
    ((XORSAT.solve_eq_true_iff ..).mp live) a
  change (Parallels.reframe (B ++ F) (B ++ G)).Holds a ↔ (B ++ G).Holds a at equivalent
  have same : Parallels.reframe (B ++ F) (B ++ G) =
      B ++ Parallels.reframe F (B ++ G) := by
    have split : Parallels.reframe (B ++ F) (B ++ G) =
        Parallels.reframe B (B ++ G) ++ Parallels.reframe F (B ++ G) := by
      simp only [Parallels.reframe,List.map_append]
    rw [split,reframe_guard live]
  rw [same,holds_append,holds_append,and_iff_right guard,and_iff_right guard] at equivalent
  rw [Parallels.join,AffineRows.normalize_eval,Parallels.rawJoin_exact,equivalent]

def fuseUnder (B : Equations) (q : Choices) : Option Equations :=
  let F := B ++ q.1
  let G := B ++ q.2
  if XORSAT.solve F then
    if XORSAT.solve G then
      if Parallels.entails F q.2 then some q.2
      else if Parallels.entails G q.1 then some q.1
      else if Parallels.parallel F G then some (Parallels.join q.1 G) else none
    else some q.1
  else some q.2

private theorem incompatible {B F : Equations} (bad : XORSAT.solve (B ++ F) ≠ true)
    {a : Nat → Bool} (guard : B.Holds a) : ¬ F.Holds a :=
  fun h => bad ((XORSAT.solve_eq_true_iff ..).mpr ⟨a,(holds_append ..).mpr ⟨guard,h⟩⟩)

theorem fuse_under_exact {B : Equations} {q : Choices} {H : Equations} (found : fuseUnder B q = some H)
    {a : Nat → Bool} (guard : B.Holds a) : H.Holds a ↔ HoldsEither q a := by
  unfold fuseUnder at found
  dsimp only at found
  unfold HoldsEither
  split at found
  · split at found
    · rename_i live
      split at found
      · rename_i covered
        obtain rfl := Option.some.inj found
        exact ⟨Or.inr,fun h => h.elim
          (fun l => (Parallels.entails_exact ..).mp covered a ((holds_append ..).mpr ⟨guard,l⟩)) id⟩
      · split at found
        · rename_i covered
          obtain rfl := Option.some.inj found
          exact ⟨Or.inl,fun h => h.elim id
            (fun r => (Parallels.entails_exact ..).mp covered a ((holds_append ..).mpr ⟨guard,r⟩))⟩
        · split at found
          · rename_i common
            obtain rfl := Option.some.inj found
            exact relative_join_exact common live guard
          · contradiction
    · rename_i dead
      obtain rfl := Option.some.inj found
      exact ⟨Or.inl,fun h => h.resolve_right (incompatible dead guard)⟩
  · rename_i dead
    obtain rfl := Option.some.inj found
    exact ⟨Or.inr,fun h => h.resolve_left (incompatible dead guard)⟩

theorem fuse_under_count {B : Equations} {q : Choices} {H : Equations} (found : fuseUnder B q = some H) :
    H.length ≤ q.1.length + q.2.length := by
  unfold fuseUnder at found
  dsimp only at found
  split at found
  · split at found
    · split at found
      · obtain rfl := Option.some.inj found
        omega
      · split at found
        · obtain rfl := Option.some.inj found
          omega
        · split at found
          · obtain rfl := Option.some.inj found
            exact (Parallels.join_count q.1 (B ++ q.2)).trans (Nat.le_add_right ..)
          · contradiction
    · obtain rfl := Option.some.inj found
      omega
  · obtain rfl := Option.some.inj found
    omega

theorem fuse_under_scope {B : Equations} {q : Choices} {H : Equations} {names : List Nat}
    (found : fuseUnder B q = some H) (left : Delayed.Affine.scope names q.1)
    (right : Delayed.Affine.scope names q.2) : Delayed.Affine.scope names H := by
  unfold fuseUnder at found
  dsimp only at found
  split at found
  · split at found
    · split at found
      · exact (Option.some.inj found) ▸ right
      · split at found
        · exact (Option.some.inj found) ▸ left
        · split at found
          · exact (Option.some.inj found) ▸ Parallels.join_scope names left
          · contradiction
    · exact (Option.some.inj found) ▸ left
  · exact (Option.some.inj found) ▸ right

theorem fuse_under_exists (B : Equations) (q : Choices) :
    (∃ H, fuseUnder B q = some H) ↔
      XORSAT.solve (B ++ q.1) = false ∨ XORSAT.solve (B ++ q.2) = false ∨
      Parallels.entails (B ++ q.1) q.2 = true ∨ Parallels.entails (B ++ q.2) q.1 = true ∨
      Parallels.parallel (B ++ q.1) (B ++ q.2) = true := by
  cases a : XORSAT.solve (B ++ q.1) <;> cases b : XORSAT.solve (B ++ q.2) <;>
    cases c : Parallels.entails (B ++ q.1) q.2 <;> cases d : Parallels.entails (B ++ q.2) q.1 <;>
    cases e : Parallels.parallel (B ++ q.1) (B ++ q.2) <;> simp [fuseUnder,a,b,c,d,e]

theorem fuse_under_stable {B : Equations} {q : Choices} {H : Equations}
    (hit : fuseUnder B q = some H) (extra : Equations) :
    ∃ K,fuseUnder (B ++ extra) q = some K := by
  have weaken (F : Equations) (a : Nat → Bool) (fit : ((B ++ extra) ++ F).Holds a) :
      (B ++ F).Holds a := by
    obtain ⟨guard,localFit⟩ := (holds_append ..).mp fit
    exact (holds_append ..).mpr ⟨((holds_append ..).mp guard).1,localFit⟩
  have dead (F : Equations) (h : XORSAT.solve (B ++ F) = false) :
      XORSAT.solve ((B ++ extra) ++ F) = false := by
    apply Bool.eq_false_iff.mpr
    intro possible
    obtain ⟨a,fit⟩ := (XORSAT.solve_eq_true_iff ..).mp possible
    exact Bool.false_ne_true (h.symm.trans ((XORSAT.solve_eq_true_iff ..).mpr ⟨a,weaken F a fit⟩))
  have nested (F G : Equations) (h : Parallels.entails (B ++ F) G = true) :
      Parallels.entails ((B ++ extra) ++ F) G = true :=
    (Parallels.entails_exact ..).mpr fun a fit => (Parallels.entails_exact ..).mp h a (weaken F a fit)
  have shared (h : Parallels.parallel (B ++ q.1) (B ++ q.2) = true) :
      Parallels.parallel ((B ++ extra) ++ q.1) ((B ++ extra) ++ q.2) = true := by
    apply (Parallels.parallel_exact ..).mpr
    intro a
    have same := (Parallels.parallel_exact ..).mp h a
    simp only [Parallels.directions,List.map_append,holds_append] at same ⊢
    exact ⟨fun ⟨⟨b,e⟩,l⟩ => ⟨⟨b,e⟩,((same.mp ⟨b,l⟩).2)⟩,
      fun ⟨⟨b,e⟩,r⟩ => ⟨⟨b,e⟩,((same.mpr ⟨b,r⟩).2)⟩⟩
  apply (fuse_under_exists ..).mpr
  rcases (fuse_under_exists B q).mp ⟨H,hit⟩ with l | r | l | r | h
  · exact .inl (dead q.1 l)
  · exact .inr (.inl (dead q.2 r))
  · exact .inr (.inr (.inl (nested q.1 q.2 l)))
  · exact .inr (.inr (.inr (.inl (nested q.2 q.1 r))))
  · exact .inr (.inr (.inr (.inr (shared h))))

theorem fuse_under_of_absolute {q : Choices} {H : Equations} (hit : fuse q.1 q.2 = some H)
    (B : Equations) : ∃ K,fuseUnder B q = some K :=
  fuse_under_stable (show fuseUnder [] q = some H from hit) B

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual
