import Matmul4x4.Proofs.ExteriorQuotient

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Anchor176Numeric

def parity (v : UInt32) : Bool :=
  let v := v ^^^ (v >>> 16)
  let v := v ^^^ (v >>> 8)
  let v := v ^^^ (v >>> 4)
  let v := v ^^^ (v >>> 2)
  let v := v ^^^ (v >>> 1)
  (v &&& 1) == 1

def fibers0 : List UInt32 := [2, 4, 8, 16, 32, 64, 128, 256]
def forms0 : List (UInt32 × UInt32) := [(9, 512), (11, 2048), (13, 8192), (14, 16384), (15, 32768), (16, 65536), (17, 131072), (18, 262144), (20, 1048576), (21, 2097152), (22, 4194304), (23, 8388608), (24, 16777216), (25, 33554432), (26, 67108864), (27, 134217728), (28, 268435456), (29, 536870912), (30, 1073741824), (31, 2147483648)]
theorem dual0 :
    forms0.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers0.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers2 : List UInt32 := [1, 2, 3, 8, 16, 32, 64, 128, 256, 2048, 32768, 2097152, 2097160, 1073741824, 1082130432]
def forms2 : List (UInt32 × UInt32) := [(9, 512), (13, 8192), (14, 16384), (16, 65536), (17, 131072), (18, 262144), (20, 1048576), (22, 4194304), (24, 16777216), (25, 33554432), (26, 67108864), (27, 134217728), (28, 268435456), (29, 536870912), (31, 2147483648)]
theorem dual2 :
    forms2.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers2.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers9 : List UInt32 := [16, 32, 64, 128, 256, 65536, 133120, 262144, 262272, 524288, 524320, 16777216, 16777232, 33554432, 68157440]
def forms9 : List (UInt32 × UInt32) := [(11, 133120), (13, 8192), (14, 16384), (15, 32768), (17, 133120), (20, 68157440), (21, 2097152), (22, 4194304), (23, 8388608), (26, 68157440), (27, 134217728), (28, 268435456), (29, 536870912), (30, 1073741824), (31, 2147483648)]
theorem dual9 :
    forms9.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers9.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers11 : List UInt32 := [2, 16, 32, 64, 128, 256, 32772, 131072, 262144, 262272, 1048576, 16777216, 33554432, 33554944, 68157440, 1082130432]
def forms11 : List (UInt32 × UInt32) := [(2, 32772), (13, 8192), (14, 16384), (15, 32772), (16, 65536), (21, 2097152), (22, 4194304), (23, 1082130432), (27, 134217728), (28, 268435456), (29, 536870912), (30, 1082130432), (31, 2147483648)]
theorem dual11 :
    forms11.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers11.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers13 : List UInt32 := [16, 32, 64, 128, 256, 1024, 16384, 524320, 4259840, 134234112, 268436480, 536870912, 536871168, 2147483648]
def forms13 : List (UInt32 × UInt32) := [(15, 32768), (16, 4259840), (17, 131072), (18, 262144), (20, 1048576), (21, 2097152), (22, 4259840), (23, 8388608), (24, 16777216), (25, 33554432), (26, 67108864), (30, 1073741824)]
theorem dual13 :
    forms13.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers13.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers14 : List UInt32 := [16, 32, 64, 128, 256, 134217728, 268436480, 536871168, 2147491840]
def forms14 : List (UInt32 × UInt32) := [(13, 2147491840), (15, 32768), (16, 65536), (17, 131072), (18, 262144), (20, 1048576), (21, 2097152), (22, 4194304), (23, 8388608), (24, 16777216), (25, 33554432), (26, 67108864), (28, 268436480), (30, 1073741824), (31, 2147491840)]
theorem dual14 :
    forms14.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers14.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers15 : List UInt32 := [2, 4, 8, 16, 32, 64, 128, 256, 2048, 2097152, 2097160, 1073741824, 1082130432]
def forms15 : List (UInt32 × UInt32) := [(16, 65536), (17, 131072), (18, 262144), (20, 1048576), (22, 4194304), (24, 16777216), (25, 33554432), (26, 67108864), (27, 134217728), (28, 268435456), (29, 536870912), (31, 2147483648)]
theorem dual15 :
    forms15.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers15.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers16 : List UInt32 := [16, 32, 64, 128, 256, 4096, 4160, 524320, 4194304, 16777232, 33554944, 536870912, 2147483648, 2147491840]
def forms16 : List (UInt32 × UInt32) := [(9, 33554944), (17, 131072), (18, 262144), (20, 1048576), (21, 2097152), (23, 8388608), (25, 33554944), (26, 67108864), (27, 134217728), (28, 268435456), (30, 1073741824)]
theorem dual16 :
    forms16.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers16.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers17 : List UInt32 := [2, 16, 32, 64, 128, 256, 2048, 262144, 262272, 1048576, 16777216, 33554432, 33554944, 68157440, 1082130432]
def forms17 : List (UInt32 × UInt32) := [(21, 2097152), (22, 4194304), (23, 1082130432), (27, 134217728), (28, 268435456), (29, 536870912), (30, 1082130432), (31, 2147483648)]
theorem dual17 :
    forms17.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers17.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers18 : List UInt32 := [16, 32, 64, 128, 256, 133120, 524288, 16777216, 16777232, 33554944, 68157440]
def forms18 : List (UInt32 × UInt32) := [(9, 33554944), (11, 133120), (17, 133120), (20, 68157440), (21, 2097152), (22, 4194304), (23, 8388608), (25, 33554944), (26, 68157440), (27, 134217728), (28, 268435456), (29, 536870912), (30, 1073741824), (31, 2147483648)]
theorem dual18 :
    forms18.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers18.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers20 : List UInt32 := [2, 16, 32, 64, 128, 256, 133120, 262144, 33554432, 33554944, 67108864, 1082130432]
def forms20 : List (UInt32 × UInt32) := [(11, 133120), (17, 133120), (21, 2097152), (22, 4194304), (23, 1082130432), (24, 16777216), (27, 134217728), (28, 268435456), (29, 536870912), (30, 1082130432), (31, 2147483648)]
theorem dual20 :
    forms20.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers20.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers21 : List UInt32 := [2, 8, 16, 32, 64, 128, 256, 32772, 1073741824]
def forms21 : List (UInt32 × UInt32) := [(2, 32772), (15, 32772), (22, 4194304), (23, 8388608), (24, 16777216), (25, 33554432), (26, 67108864), (27, 134217728), (28, 268435456), (29, 536870912), (31, 2147483648)]
theorem dual21 :
    forms21.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers21.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers22 : List UInt32 := [16, 32, 64, 128, 256, 4096, 4160, 65536, 524320, 16777232, 536870912, 2147483648, 2147491840]
def forms22 : List (UInt32 × UInt32) := [(23, 8388608), (25, 33554432), (26, 67108864), (27, 134217728), (28, 268435456), (30, 1073741824)]
theorem dual22 :
    forms22.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers22.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers23 : List UInt32 := [2, 16, 32, 64, 128, 256, 2048, 32772, 133120, 1048576, 33554432, 68157440, 1073741824]
def forms23 : List (UInt32 × UInt32) := [(2, 32772), (15, 32772), (24, 16777216), (27, 134217728), (28, 268435456), (29, 536870912), (31, 2147483648)]
theorem dual23 :
    forms23.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers23.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers24 : List UInt32 := [16, 32, 64, 128, 256, 4096, 65536, 133120, 262272, 524288, 524320, 4259840, 33554944]
def forms24 : List (UInt32 × UInt32) := [(9, 33554944), (11, 133120), (17, 133120), (25, 33554944), (26, 67108864), (27, 134217728), (28, 268435456), (29, 536870912), (30, 1073741824), (31, 2147483648)]
theorem dual24 :
    forms24.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers24.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers25 : List UInt32 := [16, 32, 64, 128, 256, 512, 65536, 133120, 262144, 262272, 524288, 524320, 16777216, 16777232, 68157440, 1082130432]
def forms25 : List (UInt32 × UInt32) := [(11, 133120), (17, 133120), (20, 68157440), (23, 1082130432), (26, 68157440), (27, 134217728), (28, 268435456), (29, 536870912), (30, 1082130432), (31, 2147483648)]
theorem dual25 :
    forms25.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers25.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers26 : List UInt32 := [16, 32, 64, 128, 256, 133120, 262144, 1048576, 33554432, 33554944, 1082130432]
def forms26 : List (UInt32 × UInt32) := [(11, 133120), (17, 133120), (23, 1082130432), (27, 134217728), (28, 268435456), (29, 536870912), (30, 1082130432), (31, 2147483648)]
theorem dual26 :
    forms26.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers26.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers27 : List UInt32 := [16, 32, 64, 128, 256, 16384, 536871168, 2147491840]
def forms27 : List (UInt32 × UInt32) := [(13, 2147491840), (28, 268435456), (30, 1073741824), (31, 2147491840)]
theorem dual27 :
    forms27.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers27.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers28 : List UInt32 := [16, 32, 64, 128, 256, 1024, 16384, 536871168, 2147491840]
def forms28 : List (UInt32 × UInt32) := [(13, 2147491840), (30, 1073741824), (31, 2147491840)]
theorem dual28 :
    forms28.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers28.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers29 : List UInt32 := [16, 32, 64, 128, 256, 1024, 16384, 524320, 4259840, 134234112, 268436480, 2147491840]
def forms29 : List (UInt32 × UInt32) := [(13, 2147491840), (16, 4259840), (22, 4259840), (30, 1073741824), (31, 2147491840)]
theorem dual29 :
    forms29.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers29.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers30 : List UInt32 := [2, 16, 32, 64, 128, 256, 2048, 32772, 133120, 1048576, 2097160, 8388608, 33554432, 68157440]
def forms30 : List (UInt32 × UInt32) := [(2, 32772), (15, 32772), (21, 2097160), (31, 2147483648)]
theorem dual30 :
    forms30.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers30.all (fun row => !(parity (row &&& mask)))) = true := by decide

def fibers31 : List UInt32 := [16, 32, 64, 128, 256, 1024, 4160, 8192, 16384, 524320, 4259840, 134234112, 268436480, 536870912, 536871168]
def forms31 : List (UInt32 × UInt32) := [(16, 4259840), (22, 4259840)]
theorem dual31 :
    forms31.all (fun (j, mask) =>
      ((mask >>> j) &&& 1) == 1 &&
      fibers31.all (fun row => !(parity (row &&& mask)))) = true := by decide

def marked : List UInt32 := [0, 2, 9, 11, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
def neighbors : List UInt32 := [4, 32769, 33554432, 131072, 2147483648, 671088640, 4, 20971520, 2048, 16777216, 67108864, 0, 16842752, 1073741824, 4521984, 512, 1048576, 536887296, 536870912, 402669568, 8388608, 8192]
def countMarked (v : UInt32) : Nat :=
  (marked.filter fun j => ((v >>> j) &&& 1) == 1).length

theorem marked_count : marked.length = 22 := by decide

theorem degree_bound : neighbors.all (fun row => decide (countMarked row ≤ 3)) = true := by decide

theorem common_bound :
    (neighbors.zipIdx).all (fun (row, i) => (neighbors.zipIdx).all (fun (other, j) =>
      if i == j then true else decide (countMarked (row &&& other) ≤ 1))) = true := by decide

end Anchor176Numeric

#print axioms Anchor176Numeric.degree_bound
#print axioms Anchor176Numeric.common_bound

#print axioms Anchor176Numeric.dual0
#print axioms Anchor176Numeric.dual2
#print axioms Anchor176Numeric.dual9
#print axioms Anchor176Numeric.dual11
#print axioms Anchor176Numeric.dual13
#print axioms Anchor176Numeric.dual14
#print axioms Anchor176Numeric.dual15
#print axioms Anchor176Numeric.dual16
#print axioms Anchor176Numeric.dual17
#print axioms Anchor176Numeric.dual18
#print axioms Anchor176Numeric.dual20
#print axioms Anchor176Numeric.dual21
#print axioms Anchor176Numeric.dual22
#print axioms Anchor176Numeric.dual23
#print axioms Anchor176Numeric.dual24
#print axioms Anchor176Numeric.dual25
#print axioms Anchor176Numeric.dual26
#print axioms Anchor176Numeric.dual27
#print axioms Anchor176Numeric.dual28
#print axioms Anchor176Numeric.dual29
#print axioms Anchor176Numeric.dual30
#print axioms Anchor176Numeric.dual31
