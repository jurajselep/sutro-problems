import json
from pathlib import Path
import tempfile
import time
import unittest
from unittest.mock import patch

import native_frontier_probe as probe


class NativeFrontierTests(unittest.TestCase):
    def test_upper_bound_change_reuses_the_completed_lower_proof_search(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            snapshots = root / 'snapshots'
            history = root / 'history'
            attempts = root / 'attempts'
            ledger = root / 'ledger'
            first = dict(snapshot_id='base-one', lb_score=447, ub_score=665, lb_sha256='same')
            second = dict(first, snapshot_id='base-two', ub_score=664)
            history.write_text('\n'.join(map(json.dumps, (first, second))))
            ledger.write_text('time | attempt=0007 | decision=REJECT_UNCHANGED |')
            source = snapshots / 'base-two/lean/Matmul4x4/Proofs/NearTierCovers.lean'
            source.parent.mkdir(parents=True)
            source.touch()
            saved = attempts / 'attempt_0007_lb_native_frontier_character_groups'
            saved.mkdir(parents=True)
            (saved / 'meta.json').write_text(json.dumps(dict(attempt_id=7, base_snapshot='base-one')))
            (saved / 'REPORT.md').touch()
            (saved / 'work').mkdir()
            (saved / 'work/frontier.json').write_text(json.dumps(dict(issue='')))
            with patch.multiple(probe.harness, SNAPSHOTS_LOG=history, SNAPSHOTS_DIR=snapshots,
                                ATTEMPTS_DIR=attempts, ATTEMPTS_LOG=ledger), \
                    patch.object(probe.harness, 'allocate_attempt') as allocate:
                probe.run(dict(status='running', deadline_epoch=time.time()+600), 10)
                allocate.assert_not_called()

    def test_row_limit_finishes_without_materializing_rows(self):
        with patch('subprocess.check_output', return_value=str(probe.ROW_LIMIT + 1)) as call:
            result = probe.measure(500, 'scan', 'classify', {}, time.monotonic()+10)
            self.assertEqual(result['status'], 'row limit')
            self.assertNotIn('surviving_rows', result)
            self.assertEqual(call.call_count, 1)
