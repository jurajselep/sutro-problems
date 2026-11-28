RESULT       The unmodified evaluator certified the 449 lower bound against the current 664 program in a clean 111.46-second run.
CHANGE       Traversed the Lean theorem's elaborated local declaration graph and removed unreachable theorem commands whose names were not required by retained source tactics.
CHECKS       The kernel graph contained 5,495 local declarations. Removed 29 commands from 16 modules. The complete source closure fell from 34,905 to 34,535 lines, and from 239,452 to 238,260 XZ bytes relative to 627.
DID NOT WORK The measured clean wall time increased from 107.71 seconds. Most public theorems in the imported proof are reachable or have textual elaboration-time dependencies.
RISKS        This is a single gate timing under concurrent load. The conservative source dependency check can retain unused declarations sharing a short name.
NEXT LEVER   Replace the arithmetic case trees with a proof checker or a global mathematical invariant. Declaration removal alone gave a one-percent line reduction.
