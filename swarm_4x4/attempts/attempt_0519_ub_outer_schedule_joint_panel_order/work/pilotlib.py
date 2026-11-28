"""Load the archived exact fixed-trace allocator."""
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0,str(next(WORK.parents[2].glob('attempts/attempt_0075*/work'))))
import exact_alloc as ea
