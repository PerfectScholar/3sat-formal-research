import ResidualPivotRupChunks

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupPrefix

open PivotRup

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def first : Nat := 15931
def last : Nat := 15962
def variableNames : Array Nat := #[64, 66, 68, 70, 72, 74, 768, 770, 772, 774, 776, 778, 800, 802, 804, 806, 808, 810, 832, 834, 836, 838, 840, 864, 866, 868, 870, 872, 896, 898, 900, 902, 904, 928, 930, 932, 934, 936]
def restore (n : Nat) : Nat := variableNames[n]?.getD 0

private inductive ClauseTree where
  | leaf
  | node (key : Nat) (row : Mask) (left right : ClauseTree)

private def lookup (id : Nat) : ClauseTree → Mask
  | .leaf => 3
  | .node key row left right =>
    if id = key then row else if id < key then lookup id left else lookup id right

private def tree : ClauseTree :=
  (.node 2346 0x40
    (.node 975 0x400000000002
      (.node 853 0x10000020
        (.node 796 0x100200
          (.node 788 0x10020
            (.node 784 0x4008
              (.node 780 0x1002
                .leaf
                .leaf)
              .leaf)
            (.node 792 0x40080
              .leaf
              .leaf))
          (.node 845 0x1000002
            (.node 800 0x400800
              .leaf
              .leaf)
            (.node 849 0x4000008
              .leaf
              .leaf)))
        (.node 914 0x4000000008
          (.node 865 0x400000800
            (.node 861 0x100000200
              (.node 857 0x40000080
                .leaf
                .leaf)
              .leaf)
            (.node 910 0x1000000002
              .leaf
              .leaf))
          (.node 922 0x40000000080
            (.node 918 0x10000000020
              .leaf
              .leaf)
            (.node 926 0x100000000200
              .leaf
              .leaf))))
      (.node 1056 0x10000000000000200
        (.node 1040 0x100000000000002
          (.node 987 0x10000000000080
            (.node 983 0x4000000000020
              (.node 979 0x1000000000008
                .leaf
                .leaf)
              .leaf)
            (.node 991 0x40000000000200
              .leaf
              .leaf))
          (.node 1048 0x1000000000000020
            (.node 1044 0x400000000000008
              .leaf
              .leaf)
            (.node 1052 0x4000000000000080
              .leaf
              .leaf)))
        (.node 1121 0x4000000000000000200
          (.node 1113 0x400000000000000020
            (.node 1109 0x100000000000000008
              (.node 1105 0x40000000000000002
                .leaf
                .leaf)
              .leaf)
            (.node 1117 0x1000000000000000080
              .leaf
              .leaf))
          (.node 2344 0x4
            (.node 2343 0x1
              .leaf
              .leaf)
            (.node 2345 0x10
              .leaf
              .leaf)))))
    (.node 15946 0x4000000000000
      (.node 15937 0x4000
        (.node 15933 0x1000000000
          (.node 15931 0x1000
            (.node 2348 0x400
              (.node 2347 0x100
                .leaf
                .leaf)
              .leaf)
            (.node 15932 0x1000000
              .leaf
              .leaf))
          (.node 15935 0x100000000000000
            (.node 15934 0x400000000000
              .leaf
              .leaf)
            (.node 15936 0x40000000000000000
              .leaf
              .leaf)))
        (.node 15942 0x100000000000000000
          (.node 15940 0x1000000000000
            (.node 15939 0x4000000000
              (.node 15938 0x4000000
                .leaf
                .leaf)
              .leaf)
            (.node 15941 0x400000000000000
              .leaf
              .leaf))
          (.node 15944 0x10000000
            (.node 15943 0x10000
              .leaf
              .leaf)
            (.node 15945 0x10000000000
              .leaf
              .leaf))))
      (.node 15955 0x100000
        (.node 15951 0x40000000000
          (.node 15949 0x40000
            (.node 15948 0x400000000000000000
              (.node 15947 0x1000000000000000
                .leaf
                .leaf)
              .leaf)
            (.node 15950 0x40000000
              .leaf
              .leaf))
          (.node 15953 0x4000000000000000
            (.node 15952 0x10000000000000
              .leaf
              .leaf)
            (.node 15954 0x1000000000000000000
              .leaf
              .leaf)))
        (.node 15959 0x10000000000000000
          (.node 15957 0x100000000000
            (.node 15956 0x100000000
              .leaf
              .leaf)
            (.node 15958 0x40000000000000
              .leaf
              .leaf))
          (.node 15961 0x400000
            (.node 15960 0x4000000000000000000
              .leaf
              .leaf)
            (.node 15962 0x400000000
              .leaf
              .leaf))))))

def database (id : Nat) : Mask := lookup id tree

private def chunk0 : List Step := [
  ⟨[(2343, (0, false))], 780⟩,
  ⟨[(2343, (0, false))], 845⟩,
  ⟨[(2343, (0, false))], 910⟩,
  ⟨[(2343, (0, false))], 975⟩,
  ⟨[(2343, (0, false))], 1040⟩,
  ⟨[(2343, (0, false))], 1105⟩,
  ⟨[(2344, (1, false))], 784⟩,
  ⟨[(2344, (1, false))], 849⟩,
  ⟨[(2344, (1, false))], 914⟩,
  ⟨[(2344, (1, false))], 979⟩,
  ⟨[(2344, (1, false))], 1044⟩,
  ⟨[(2344, (1, false))], 1109⟩,
  ⟨[(2345, (2, false))], 788⟩,
  ⟨[(2345, (2, false))], 853⟩,
  ⟨[(2345, (2, false))], 918⟩,
  ⟨[(2345, (2, false))], 983⟩,
  ⟨[(2345, (2, false))], 1048⟩,
  ⟨[(2345, (2, false))], 1113⟩,
  ⟨[(2346, (3, false))], 792⟩,
  ⟨[(2346, (3, false))], 857⟩,
  ⟨[(2346, (3, false))], 922⟩,
  ⟨[(2346, (3, false))], 987⟩,
  ⟨[(2346, (3, false))], 1052⟩,
  ⟨[(2346, (3, false))], 1117⟩,
  ⟨[(2347, (4, false))], 796⟩,
  ⟨[(2347, (4, false))], 861⟩,
  ⟨[(2347, (4, false))], 926⟩,
  ⟨[(2347, (4, false))], 991⟩,
  ⟨[(2347, (4, false))], 1056⟩,
  ⟨[(2347, (4, false))], 1121⟩,
  ⟨[(2348, (5, false))], 800⟩,
  ⟨[(2348, (5, false))], 865⟩]

def chunks : List (List Step) := [chunk0]
def steps : List Step := chunks.flatten
def derivedRows : Array KernelRup.Row := #[[(768, false)], [(800, false)], [(832, false)], [(864, false)], [(896, false)], [(928, false)], [(770, false)], [(802, false)], [(834, false)], [(866, false)], [(898, false)], [(930, false)], [(772, false)], [(804, false)], [(836, false)], [(868, false)], [(900, false)], [(932, false)], [(774, false)], [(806, false)], [(838, false)], [(870, false)], [(902, false)], [(934, false)], [(776, false)], [(808, false)], [(840, false)], [(872, false)], [(904, false)], [(936, false)], [(778, false)], [(810, false)]]


private theorem chunk0_checked : checkChunk database 15931 chunk0 = true :=
  by decide +kernel

theorem checkedChunks : checkChunks database first chunks = true := by
  simp only [checkChunks, chunks, first, chunk0_checked, Bool.true_and]

theorem checked : checkChunk database first steps = true :=
  (checkChunks_flatten database first chunks).symm.trans checkedChunks

theorem advances {original : RupChunks.Database}
    (basis : ∀ j < first, j ∈ imports steps → Restores restore (database j) (original j))
    (results : ∀ j, first ≤ j → j < first + steps.length → Restores restore (database j) (original j)) :
    Advances original first (first + steps.length) := packedChunk_advances checked basis results

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupPrefix

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupPrefix.checked
#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupPrefix.advances
