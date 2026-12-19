import ResidualContextGroundSeparatorFeedback
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawImage

/-! A solved parity packet supplies a unit while a connected wide packet stays undecided. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Control

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open PhaseJoin
open AffineClauseVolume (Satisfiable)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
attribute [local irreducible] Raw.decode Factor.ground Factor.ask Factor.collect Separator.side
  Separator.tryAt Separator.scan Split.branch Split.narrowAnswer Saturation.attempt Feedback.compressAt

def leftWide : Clause Nat := [(4,true),(5,true),(6,true)]
def rightWide : Clause Nat := [(7,true),(8,true),(9,true)]
def heavy : CNF Nat := [leftWide,rightWide,[(3,true),(4,true)],[(3,false),(7,true)]]
def payload : Mixed := ([],heavy ++ [[(0,true),(3,true)]])
def gate : AffineCertificate.Gate := (0,1,2,false)
def gadget (changed : Bool) : Mixed :=
  ([AffineCertificate.equation gate],
    [[(1,true),(2,true)],[(1,false),(2,false)],[(0,false),(1,true)],[(0,false),(2,!changed)]])
def formula (changed : Bool) : CNF Nat := AffineScopedImage.reify [gate] ((gadget changed).2 ++ payload.2)
def decoded (changed : Bool) : Mixed := ((gadget changed).1,(gadget changed).2 ++ payload.2)

private theorem decoded_raw (changed : Bool) : Raw.decode (formula changed) = decoded changed := by
  cases changed <;> apply beq_iff_eq.mp <;> decide +kernel

theorem raw_width (changed : Bool) : ∀ r ∈ formula changed,r.length ≤ 3 := by
  have all : (formula changed).all (fun c => Decidable.decide (c.length ≤ 3)) = true := by
    cases changed <;> decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp all r hr)

private theorem packets_shape (changed : Bool) :
    packets (decoded changed,0) = [([],[]),payload,gadget changed] := by
  cases changed <;> apply beq_iff_eq.mp <;> decide +kernel

private theorem no_binary_of_wide {s : Mixed} {r : Clause Nat} (used : r ∈ s.2) (wide : 2 < r.length) :
    ¬ ProjectedPins.Binary s.2 := fun thin => (Nat.not_le_of_gt wide) (thin r used)

private theorem narrow_none {s : Mixed} (bad : ¬ ProjectedPins.Binary s.2) : Split.narrowAnswer s = none := by
  cases h : Split.narrowAnswer s with
  | none => rfl
  | some b => exact (bad (((Split.narrow_recognizes s).mp (by simp [h])).2)).elim

private theorem tables_none {s : Mixed} {rank cap held width : Nat}
    (bad : ¬ ProjectedPins.Binary s.2) : Saturation.attempt rank cap held width s = none := by
  have fail : s.2.all AffineBinaryAbsorption.binary ≠ true := fun yes =>
    bad (fun r hr => of_decide_eq_true (List.all_eq_true.mp yes r hr))
  rw [Saturation.attempt,Tables.collect,ite_eq_right fail,Option.bind_none]

private theorem closed_pure {p : Mixed} (plain : p.1 = []) : Fixed.close p = p := by
  have zero : Fixed.fuel p = 0 := by unfold Fixed.fuel; rw [plain]; rfl
  rw [Fixed.close,zero]
  rfl

private theorem branch_wide {p : Mixed} {l : Lit} {rank cap held width : Nat}
    (plain : p.1 = []) (bad : ¬ ProjectedPins.Binary (ContextGround.rewrite p [l]).2) :
    Split.branch rank cap held width p l = none := by
  have noAffine : (ContextGround.rewrite p [l]).1 = [] := by simp only [ContextGround.rewrite,plain,List.map_nil]
  rw [Split.branch,Split.conditioned,closed_pure noAffine,Split.onBranch,narrow_none bad,
    Option.orElse_none,tables_none bad]

private theorem untouched {s : Mixed} {r : Clause Nat} (used : r ∈ s.2) (v : Nat) (bit : Bool)
    (away : ∀ l ∈ r,l.1 ≠ v) : r ∈ (ContextGround.rewrite s [(v,bit)]).2 := by
  apply List.mem_append_right
  apply CNF.mem_restrict.mpr
  refine ⟨r,used,fun bought => away (v,bit) bought rfl,?_⟩
  apply List.filter_eq_self.mpr
  intro l hl
  exact decide_eq_true (fun eq => away l hl (congrArg Prod.fst eq))

private theorem heavy_stays_wide (v : Nat) (b : Bool) :
    ¬ ProjectedPins.Binary (ContextGround.rewrite (([],heavy) : Mixed) [(v,b)]).2 := by
  by_cases first : v = 4 ∨ v = 5 ∨ v = 6
  · refine no_binary_of_wide (untouched (r := rightWide) (by simp [heavy]) v b ?_) (by decide)
    intro l hl
    simp only [rightWide,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases first with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;> decide
  · refine no_binary_of_wide (untouched (r := leftWide) (by simp [heavy]) v b ?_) (by decide)
    intro l hl same
    simp only [leftWide,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with h | h | h
    · exact first (.inl (same.symm.trans (congrArg Prod.fst h)))
    · exact first (.inr (.inl (same.symm.trans (congrArg Prod.fst h))))
    · exact first (.inr (.inr (same.symm.trans (congrArg Prod.fst h))))

private theorem heavy_unknown (rank cap held width : Nat) :
    Factor.ask rank cap held width ([],heavy) = none := by
  have bad : ¬ ProjectedPins.Binary heavy :=
    no_binary_of_wide (s := ([],heavy)) (r := leftWide) (by simp [heavy]) (by decide)
  rw [Factor.ask,narrow_none bad,Option.orElse_none,Split.onPrepared,tables_none bad,Option.orElse_none,
    Split.scan,List.findSome?_eq_none_iff]
  intro v _
  rw [Split.try_at_pair,branch_wide rfl (heavy_stays_wide v false),
    branch_wide rfl (heavy_stays_wide v true)]
  rfl

private theorem high_ground :
    Factor.ground (groundPin 0 true payload) = (([],[[(0,true)]] ++ heavy) : Mixed) := by
  have known : Factor.learned (groundPin 0 true payload) = [(0,true)] := by apply beq_iff_eq.mp; decide +kernel
  rw [Factor.ground,known]
  apply beq_iff_eq.mp
  decide +kernel

theorem payload_high_unknown (rank cap held width : Nat) :
    side rank cap held width 0 [payload] true = none := by
  have inside : (([],heavy) : Mixed) ∈ sidePieces 0 [payload] true := by
    refine List.mem_flatMap.mpr ⟨payload,List.mem_cons_self,?_⟩
    rw [refinePart,high_ground]
    decide +kernel
  cases h : side rank cap held width 0 [payload] true with
  | none => rfl
  | some b =>
    cases b
    · have no := (singleton_side_exact h).mpr
        ⟨([0,3,4,7] : Names).contains,by simp [payload,AffineSystem.Holds],by decide +kernel,rfl⟩
      cases no
    · rw [side] at h
      have got := (Factor.collect_true rank cap held width _).mp h _ inside
      rw [heavy_unknown] at got
      cases got

private theorem payload_low_not_false (rank cap held width : Nat) :
    side rank cap held width 0 [payload] false ≠ some false := by
  intro no
  have bad := (singleton_side_exact no).mpr
    ⟨([3,4,7] : Names).contains,by simp [payload,AffineSystem.Holds],by decide +kernel,rfl⟩
  cases bad

theorem payload_retained (rank cap held width : Nat) :
    replacement rank cap held width 0 payload = payload := by
  rw [replacement,report,payload_high_unknown]
  cases low : side rank cap held width 0 [payload] false with
  | none => simp [replace,complete,forbid]
  | some b =>
    cases b
    · exact (payload_low_not_false rank cap held width low).elim
    · simp [replace,complete,forbid]

private theorem gadget_admits (changed b : Bool) : Admits (gadget changed,0) b ↔ (changed && b) = true := by
  constructor
  · rintro ⟨a,affine,cnf,pin⟩
    have eq := affine (AffineCertificate.equation gate) List.mem_cons_self
    change a 0 + (a 1 + (a 2 + 0)) = false at eq
    have clauses := (CNF.eval_eq_true_iff _ _).mp cnf
    have first := clauses _ (List.mem_cons_self : [(1,true),(2,true)] ∈ (gadget changed).2)
    have second := clauses _ (by simp [gadget] : [(1,false),(2,false)] ∈ (gadget changed).2)
    have third := clauses _ (by simp [gadget] : [(0,false),(1,true)] ∈ (gadget changed).2)
    have fourth := clauses _ (by simp [gadget] : [(0,false),(2,!changed)] ∈ (gadget changed).2)
    simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false,Bool.or_eq_true]
      at first second third fourth
    cases changed <;> cases b <;> cases ha : a 1 <;> cases hb : a 2 <;> simp_all [Bool.add_eq_xor]
  · intro good
    obtain ⟨hChanged,hBit⟩ := Bool.and_eq_true_iff.mp good
    subst changed
    subst b
    refine ⟨([0,1] : Names).contains,?_,by decide +kernel,rfl⟩
    intro e h
    have single : e = AffineCertificate.equation gate := List.mem_singleton.mp h
    subst e
    rfl

private theorem gadget_side (rank cap held width : Nat) (changed b : Bool) :
    side rank cap held width 0 [gadget changed] b = some (changed && b) := by
  have affine : AffineWidthTwo.Narrow (groundPin 0 b (gadget changed)).1 := by
    have all : (groundPin 0 b (gadget changed)).1.all (fun e => Decidable.decide (e.vars.length ≤ 2)) = true := by
      cases changed <;> cases b <;> decide +kernel
    exact fun e he => of_decide_eq_true (List.all_eq_true.mp all e he)
  have binary : ProjectedPins.Binary (groundPin 0 b (gadget changed)).2 := by
    have all : (groundPin 0 b (gadget changed)).2.all AffineBinaryAbsorption.binary = true := by
      cases changed <;> cases b <;> decide +kernel
    exact fun r hr => of_decide_eq_true (List.all_eq_true.mp all r hr)
  obtain ⟨answer,hit⟩ := singleton_side_decides_of_narrow (rank := rank) (cap := cap) (held := held)
    (width := width) affine binary
  exact hit.trans (congrArg some (Bool.eq_iff_iff.mpr ((singleton_side_exact hit).trans (gadget_admits changed b))))

private theorem empty_replaced (rank cap held width : Nat) :
    replacement rank cap held width 0 ([],[]) = ([],[]) := by
  have each (bit : Bool) : side rank cap held width 0 [(([],[]) : Mixed)] bit = some true := by
    have narrow : AffineWidthTwo.Narrow (groundPin 0 bit ([],[])).1 := fun e h => (List.not_mem_nil h).elim
    have thin : ProjectedPins.Binary (groundPin 0 bit ([],[])).2 :=
      ContextGround.rewrite_binary (s := ([],[])) (fun r h => (List.not_mem_nil h).elim) _
    obtain ⟨answer,hit⟩ := singleton_side_decides_of_narrow (rank := rank) (cap := cap) (held := held)
      (width := width) narrow thin
    have value := (singleton_side_exact hit).mpr ⟨fun _ => bit,fun _ h => (List.not_mem_nil h).elim,rfl,rfl⟩
    exact hit.trans (congrArg some value)
  simp only [replacement,report,each]
  rfl

private theorem gadget_replaced (rank cap held width : Nat) (changed : Bool) :
    replacement rank cap held width 0 (gadget changed) =
      ([],if changed then [[(0,true)]] else [[(0,true)],[(0,false)]]) := by
  rw [replacement,report,gadget_side,gadget_side]
  cases changed <;> rfl

theorem compressed_shape (rank cap held width : Nat) (changed : Bool) :
    compressAt rank cap held width (decoded changed,0) =
      ([],payload.2 ++ (if changed then [[(0,true)]] else [[(0,true)],[(0,false)]])) := by
  rw [compressAt,packets_shape]
  simp only [List.map_cons,List.map_nil,empty_replaced,payload_retained,gadget_replaced]
  cases changed <;> rfl

private theorem singleton_into_packet {ps : List Mixed} {p s : Mixed} {bit : Bool}
    (part : p ∈ ps) (piece : s ∈ sidePieces 0 [p] bit) : s ∈ sidePieces 0 ps bit := by
  obtain ⟨q,hq,hs⟩ := List.mem_flatMap.mp piece
  have eq := List.mem_singleton.mp hq
  subst q
  exact List.mem_flatMap.mpr ⟨p,part,hs⟩

private theorem rejected_gadget_side (rank cap held width : Nat) (changed bit : Bool)
    (rejects : (changed && bit) = false) :
    side rank cap held width 0 (packets (decoded changed,0)) bit = some false := by
  have bad := gadget_side rank cap held width changed bit
  rw [rejects,side] at bad
  rw [side]
  obtain ⟨p,hp,ans⟩ := (Factor.collect_false ..).mp bad
  apply (Factor.collect_false ..).mpr
  refine ⟨p,singleton_into_packet (p := gadget changed) ?_ hp,ans⟩
  rw [packets_shape]
  simp

theorem previous_cut_declines (rank cap held width : Nat) :
    Separator.tryAt rank cap held width (decoded true,0) = none := by
  let q : Query := (decoded true,0)
  have low : side rank cap held width q.2 (packets q) false = some false :=
    rejected_gadget_side rank cap held width true false rfl
  have high : side rank cap held width q.2 (packets q) true = none := by
    cases h : side rank cap held width q.2 (packets q) true with
    | none => rfl
    | some b =>
      cases b
      · have yes : Admits q true := by
          apply (packets_exact q true).mpr
          intro p hp
          apply (ground_pin_sat 0 true p).mpr
          change p ∈ packets (decoded true,0) at hp
          rw [packets_shape] at hp
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨fun _ => true,fun _ h => (List.not_mem_nil h).elim,rfl,rfl⟩
          · exact ⟨([0,3,4,7] : Names).contains,by simp [payload,AffineSystem.Holds],by decide +kernel,rfl⟩
          · exact (gadget_admits true true).mpr rfl
        cases (side_exact h).mpr yes
      · have inside : (([],heavy) : Mixed) ∈ sidePieces 0 (packets q) true := by
          apply singleton_into_packet (p := payload) (by change payload ∈ packets (decoded true,0); rw [packets_shape]; simp)
          refine List.mem_flatMap.mpr ⟨payload,List.mem_cons_self,?_⟩
          rw [refinePart,high_ground]
          decide +kernel
        rw [side] at h
        have got := (Factor.collect_true ..).mp h _ inside
        rw [heavy_unknown] at got
        cases got
  change Separator.tryAt rank cap held width q = none
  rw [Separator.try_at_pair,low,high]
  rfl

private def binaryCheck (p : Mixed) : Bool := p.2.all AffineBinaryAbsorption.binary

private theorem checked_binary {p : Mixed} (h : binaryCheck p = true) : ProjectedPins.Binary p.2 :=
  fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)

private def easy (p : Mixed) : Bool :=
  binaryCheck p || (Split.candidates p).any fun v =>
    binaryCheck (ContextGround.rewrite p [(v,false)]) && binaryCheck (ContextGround.rewrite p [(v,true)])

private theorem easy_ask {p : Mixed} {rank cap held width : Nat} (plain : p.1 = [])
    (checked : easy p = true) (sat : Satisfiable p) : Factor.ask rank cap held width p = some true := by
  have narrow {s : Mixed} (empty : s.1 = []) (thin : ProjectedPins.Binary s.2) :
      ∃ b, Split.narrowAnswer s = some b := by
    apply Option.isSome_iff_exists.mp ((Split.narrow_recognizes s).mpr ⟨?_,thin⟩)
    intro e he
    rw [empty] at he
    exact (List.not_mem_nil he).elim
  have ready : binaryCheck p = true ∨ (Split.candidates p).any (fun v =>
      binaryCheck (ContextGround.rewrite p [(v,false)]) && binaryCheck (ContextGround.rewrite p [(v,true)])) = true := by
    simpa only [easy,Bool.or_eq_true] using checked
  rcases ready with thin | split
  · obtain ⟨b,h⟩ := narrow plain (checked_binary thin)
    rw [Factor.ask,h,Option.orElse_some,(Split.narrow_answer_exact h).mpr sat]
  · obtain ⟨v,hv,h⟩ := List.any_eq_true.mp split
    obtain ⟨low,high⟩ := Bool.and_eq_true_iff.mp h
    have trial (bit : Bool) (thin : binaryCheck (ContextGround.rewrite p [(v,bit)]) = true) :
        ∃ b, Split.branch rank cap held width p (v,bit) = some b := by
      have empty : (ContextGround.rewrite p [(v,bit)]).1 = [] := by
        simp only [ContextGround.rewrite,plain,List.map_nil]
      obtain ⟨b,r⟩ := narrow empty (checked_binary thin)
      exact ⟨b,by rw [Split.branch,Split.conditioned,closed_pure empty,Split.onBranch,r,Option.orElse_some]⟩
    obtain ⟨l,hl⟩ := trial false low
    obtain ⟨h,hh⟩ := trial true high
    have hit : Split.tryAt rank cap held width p v = some (l || h) := by
      rw [Split.try_at_pair,hl,hh]
      cases l <;> cases h <;> rfl
    have yes := Split.scan_of_trial hv (hit.trans (congrArg some ((Split.try_at_exact hit).mpr sat)))
    cases r : Split.narrowAnswer p with
    | some b => rw [Factor.ask,r,Option.orElse_some,(Split.narrow_answer_exact r).mpr sat]
    | none =>
      cases t : Saturation.attempt rank cap held width p with
      | some b => rw [Factor.ask,r,Option.orElse_none,Split.onPrepared,t,Option.orElse_some,
          (Saturation.attempt_exact t).mpr sat]
      | none => rw [Factor.ask,r,Option.orElse_none,Split.onPrepared,t,Option.orElse_none,yes]

def residual : Mixed := ([],payload.2 ++ [[(0,true)]])

private theorem ground_residual : Factor.ground residual = (([],[[(0,true)]] ++ heavy) : Mixed) := by
  have known : Factor.learned residual = [(0,true)] := by apply beq_iff_eq.mp; decide +kernel
  rw [Factor.ground,known]
  apply beq_iff_eq.mp
  decide +kernel

private def nextQuery : Query := (Factor.ground residual,3)

private theorem residual_model : Satisfiable residual :=
  ⟨([0,4,7] : Names).contains,by simp [residual,AffineSystem.Holds],by decide +kernel⟩

private theorem next_side_yes (rank cap held width : Nat) :
    side rank cap held width nextQuery.2 (packets nextQuery) false = some true := by
  let ps := sidePieces nextQuery.2 (packets nextQuery) false
  have checked : ps.all (fun p => p.1.isEmpty && easy p) = true := by
    dsimp only [ps,nextQuery]
    rw [ground_residual]
    decide +kernel
  have admit : Admits nextQuery false := by
    refine ⟨([0,4,7] : Names).contains,?_,?_,rfl⟩
    · change (Factor.ground residual).1.Holds _
      rw [ground_residual]
      simp [AffineSystem.Holds]
    · change (Factor.ground residual).2.eval _ = true
      rw [ground_residual]
      decide +kernel
  have all := (side_pieces_exact nextQuery false).mp admit
  rw [side]
  apply (Factor.collect_true ..).mpr
  intro p hp
  have claim := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked p hp)
  exact easy_ask (List.isEmpty_iff.mp claim.1) claim.2 (all p hp)

theorem second_cut_accepts (rank cap held width : Nat) :
    Separator.attemptMixed rank cap held width residual = some true := by
  have inPool : (3 : Nat) ∈ Split.candidates (Factor.ground residual) := by
    rw [ground_residual]
    decide +kernel
  have second : Separator.tryAt rank cap held width nextQuery = some true := by
    rw [Separator.tryAt,finish,next_side_yes]
    rfl
  have late := Separator.scan_from_trial inPool second
  cases early : Factor.attemptMixed rank cap held width residual with
  | some b =>
    have yes := (Factor.attempt_mixed_exact early).mpr residual_model
    unfold Factor.attemptMixed at early
    rw [Separator.attemptMixed,early,Option.orElse_some,yes]
  | none =>
    unfold Factor.attemptMixed at early
    rw [Separator.attemptMixed,early,Option.orElse_none,late]

theorem feedback_accepts (rank cap held width : Nat) :
    Feedback.solveCNF rank cap held width (formula true) = some true := by
  have hit : Feedback.tryAt rank cap held width (decoded true,0) = some true := by
    rw [Feedback.tryAt,compressed_shape]
    exact second_cut_accepts rank cap held width
  have inPool : (0 : Nat) ∈ Split.candidates (decoded true) := by decide +kernel
  have scanned := Feedback.scan_from_trial inPool hit
  rw [Feedback.solveCNF,decoded_raw,Feedback.solveDecoded]
  cases old : Separator.attemptMixed rank cap held width (decoded true) with
  | none => rw [Option.orElse_none,scanned,Option.orElse_some]
  | some b =>
    have yes := (Separator.attempt_mixed_exact old).mpr ((Feedback.try_at_exact hit).mp rfl)
    rw [Option.orElse_some,Option.orElse_some,yes]

theorem changed_unsatisfiable (rank cap held width : Nat) : ¬ (formula false).Satisfiable := by
  intro sat
  have s : Satisfiable (decoded false) := (Raw.decode_sat (formula false)).mpr sat |> (decoded_raw false ▸ ·)
  obtain ⟨a,_,model⟩ := (compress_sat rank cap held width (decoded false,0)).mpr s
  rw [compressed_shape] at model
  change CNF.eval a (payload.2 ++ [[(0,true)],[(0,false)]]) = true at model
  rw [CNF.eval_append] at model
  have units := (Bool.and_eq_true_iff.mp model).2
  have each := (CNF.eval_eq_true_iff _ _).mp units
  have yes := each [(0,true)] (by simp)
  have no := each [(0,false)] (by simp)
  simp only [Clause.eval_cons,Clause.eval_nil,Literal.eval_eq_true_iff,Bool.or_false] at yes no
  exact (by decide : true ≠ false) (yes.symm.trans no)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw.ContextGround.Fixed.Factor.Separator.Feedback.Control
