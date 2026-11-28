import importlib.util
import sys
from pathlib import Path

swarm = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(swarm.parent))
from matmul import score_4x4

if __name__ == '__main__':
    for path in map(Path, sys.argv[1:]):
        ir = path.read_text()
        score = score_4x4(ir)
        print(path, score)
        if len(sys.argv) == 2:
            spec = importlib.util.spec_from_file_location('locked', swarm / '.locked_eval/evaluator.py')
            locked = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(locked)
            locked.verify_golden_hashes()
            print(locked.independent_verify_ir(ir))
