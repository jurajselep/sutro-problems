import Matmul4x4

def main : IO Unit :=
  IO.println s!"Matmul4x4 verified bounds: [{Matmul4x4.LowerBound.bestLBScore}, {Matmul4x4.UpperBound.bestUBScore}]"
