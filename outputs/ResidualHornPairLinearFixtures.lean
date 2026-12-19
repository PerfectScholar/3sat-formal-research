import ResidualHornPairLinearBarrier

namespace CanonicalResidual.HornPair

open Cslib.Logic.PL

/- The 81-clause instance in Porschen, Speckenmeyer and Zhao,
   Linear CNF formulas and satisfiability, ZAIK 2006-520, pp. 25–26.
   Nonzero signed codes use magnitude v+1, so negative zero stays distinct. -/
private def codes : List (List Int) :=
  [[-43,15,22], [-43,40,39], [-19,2,-13], [-19,-15,16],
   [43,19,25], [-1,25,24], [-3,25,-26], [-2,31,25],
   [41,-1,-40], [41,-34,-3], [41,42,39], [43,-41,38],
   [-3,38,-37], [19,-41,20], [-38,20,-14], [-34,20,12],
   [-35,-23,11], [-23,-30,-3], [-25,-20,-23], [17,1,16],
   [14,-18,16], [-15,-17,18], [-41,23,-17], [-17,35,-29],
   [23,-1,-22], [-1,27,-26], [43,1,-42], [35,3,-42],
   [-25,22,21], [-28,-3,21], [-24,3,-31], [23,-21,-24],
   [-39,31,10], [-20,24,22], [-16,22,-40], [22,-3,-29],
   [-18,30,-36], [-2,-18,-12], [40,-10,28], [-25,18,40],
   [-22,-2,-28], [17,-2,11], [1,28,29], [23,2,29],
   [29,-27,30], [1,-11,-10], [-41,-29,-11], [18,11,-3],
   [-40,3,33], [34,33,37], [15,27,33], [2,-15,9],
   [-20,2,26], [18,-33,26], [2,14,-8], [-38,-26,-8],
   [11,8,13], [-9,13,10], [14,-28,-35], [42,-13,-28],
   [-16,28,34], [1,-34,35], [-33,-35,36], [-21,2,27],
   [2,39,-33], [-19,17,-14], [-2,41,-35], [1,-39,38],
   [3,20,-27], [-38,23,16], [-1,2,3], [-20,1,21],
   [17,24,-39], [19,1,-18], [-2,34,40], [29,26,-31],
   [17,-3,-10], [-21,-33,9], [3,8,15], [-22,34,10],
   [28,31,27]]

private def decode (n : Int) : Literal Nat := (n.natAbs-1,decide (0 < n))

def exampleUnsat : CNF Nat := codes.map (List.map decode)

private inductive SplitTree where
  | leaf
  | branch (v : Nat) (zero one : SplitTree)

private def SplitTree.check (f : CNF Nat) : SplitTree → Bool
  | .leaf => Probe.scan 0 f
  | .branch v left right =>
    left.check (f.unitPropagate.restrict v false) && right.check (f.unitPropagate.restrict v true)

private theorem SplitTree.unsat {t : SplitTree} {f : CNF Nat} (h : t.check f = true) :
    ¬ f.Satisfiable := by
  induction t generalizing f with
  | leaf => exact Probe.scan_sound h
  | branch v left right ihL ihR =>
    have checked : left.check (f.unitPropagate.restrict v false) = true ∧
        right.check (f.unitPropagate.restrict v true) = true := Bool.and_eq_true_iff.mp h
    intro sat
    have residual := (CNF.satisfiable_unitPropagate_iff f).mpr sat
    rcases (CNF.satisfiable_iff_restrict f.unitPropagate v).mp residual with zero | one
    · exact ihL checked.1 zero
    · exact ihR checked.2 one

private def certificate : SplitTree :=
  (.branch 1
  (.branch 2
    (.branch 19
      (.branch 14
        .leaf
        (.branch 18
          (.branch 38 .leaf .leaf)
          .leaf))
      (.branch 22
        (.branch 16
          .leaf
          (.branch 32
            (.branch 17
              .leaf
              (.branch 9 .leaf .leaf))
            .leaf))
        (.branch 34
          (.branch 38
            .leaf
            (.branch 18 .leaf .leaf))
          (.branch 38 .leaf .leaf))))
    (.branch 0
      (.branch 28
        .leaf
        (.branch 16
          .leaf
          (.branch 17
            .leaf
            (.branch 22
              (.branch 37 .leaf .leaf)
              .leaf))))
      (.branch 22
        .leaf
        (.branch 24
          (.branch 40
            (.branch 27 .leaf .leaf)
            (.branch 28 .leaf .leaf))
          (.branch 40
            (.branch 27 .leaf .leaf)
            (.branch 17
              .leaf
              (.branch 13
                .leaf
                (.branch 28 .leaf .leaf))))))))
  (.branch 2
    (.branch 0
      (.branch 34
        (.branch 16
          .leaf
          (.branch 17
            .leaf
            (.branch 37 .leaf .leaf)))
        (.branch 19
          (.branch 27 .leaf .leaf)
          (.branch 27 .leaf .leaf)))
      (.branch 39
        (.branch 24 .leaf .leaf)
        (.branch 21
          (.branch 19 .leaf .leaf)
          (.branch 30 .leaf .leaf))))
    (.branch 0
      (.branch 16
        (.branch 33 .leaf .leaf)
        (.branch 17
          (.branch 21 .leaf .leaf)
          (.branch 33
            (.branch 21
              (.branch 37 .leaf .leaf)
              .leaf)
            .leaf)))
      (.branch 21
        (.branch 24
          .leaf
          (.branch 39
            .leaf
            (.branch 22 .leaf .leaf)))
        (.branch 24
          (.branch 40 .leaf .leaf)
          (.branch 40
            .leaf
            (.branch 17 .leaf .leaf)))))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem example_unsat : ¬ exampleUnsat.Satisfiable := by
  apply SplitTree.unsat (t := certificate)
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem example_linear : LinearThree exampleUnsat := by
  unfold LinearThree
  decide +kernel

def omitted : Clause Nat := [(1,true),(38,true),(32,false)]

def exampleSat : CNF Nat := exampleUnsat.filter (· ≠ omitted)

private def sampleModel (v : Nat) : Bool :=
  ([32,7,13,42,21,39,41,34,35,25,9,28,16,27] : List Nat).contains v

theorem example_sat : exampleSat.Satisfiable := ⟨sampleModel,by decide +kernel⟩

theorem example_sat_linear : LinearThree exampleSat := by
  have sub : exampleSat ⊆ exampleUnsat := fun _ hr => (List.mem_filter.mp hr).1
  exact ⟨fun r hr => example_linear.1 r (sub hr),
    fun r hr q hq => example_linear.2 r (sub hr) q (sub hq)⟩

theorem example_pair_forced {a : Nat → Bool} (model : exampleSat.eval a = true) :
    a 1 = a 38 := by
  have no : omitted.eval a ≠ true := by
    intro yes
    apply example_unsat
    refine ⟨a,(CNF.eval_eq_true_iff ..).mpr ?_⟩
    intro r hr
    by_cases same : r = omitted
    · exact same.symm ▸ yes
    · exact (CNF.eval_eq_true_iff ..).mp model r (List.mem_filter.mpr ⟨hr,decide_eq_true same⟩)
  have off (v : Nat) (inRow : (v,true) ∈ omitted) : a v = false := by
    cases bit : a v
    · rfl
    · exact (no ((Clause.eval_eq_true_iff ..).mpr ⟨_,inRow,bit⟩)).elim
  exact (off 1 (by decide)).trans (off 38 (by decide)).symm

theorem example_unsat_unchanged : run exampleUnsat = exampleUnsat := linear_fixed example_linear

theorem example_sat_unchanged : run exampleSat = exampleSat := linear_fixed example_sat_linear

theorem example_pair_undetected : detects exampleSat (1,38,false) = false :=
  linear_detects_false example_sat_linear _

#guard (exampleUnsat.numVars,exampleUnsat.length,exampleSat.length) == (38,81,80)
#guard (exampleSat.distinctVars.contains 1 && exampleSat.distinctVars.contains 38)

end CanonicalResidual.HornPair

#print axioms CanonicalResidual.HornPair.example_unsat
#print axioms CanonicalResidual.HornPair.example_pair_forced
#print axioms CanonicalResidual.HornPair.example_unsat_unchanged
#print axioms CanonicalResidual.HornPair.example_pair_undetected
