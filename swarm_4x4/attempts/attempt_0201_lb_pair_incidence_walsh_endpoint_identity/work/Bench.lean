import Matmul4x4.Proofs.WalshEnvelope
open Matmul4x4.Proofs.WalshEnvelope
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384
example : [430,486,754,1386,1506,1738,2476,2668].all (fun h => decide (ceiling h 0 30 2≤100))=true := by decide
