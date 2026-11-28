from pathlib import Path
import sys
src = Path(sys.argv[1]).read_text()
pre, tail = src.split('private theorem hallScan',1)
scan, post = tail.split('/-- Match first cheap operand',1)
scan = scan.replace('traceNonMulQZero 0 m ops + cancellationReads m ops) := by',
    'traceNonMulQZero 0 m ops + cancellationReads m ops) ∧\n        (cc.Nodup → IntervalClaims S cheap m ops) := by',1)
scan = scan.replace('traceAddSubQZero]⟩','traceAddSubQZero],\n      fun hn => ⟨hn, by simp [boundaries, GapFree], by simp [boundaries]⟩⟩',1)
scan = scan.replace('hmem, hcost⟩ := ih','hmem, hcost, hinterval⟩ := ih')
scan = scan.replace('hmem,hcost⟩ := ih','hmem,hcost,hinterval⟩ := ih')
scan = scan.replace('hsub, hmem, by omega⟩','hsub, hmem, by omega,\n            fun hn => intervalStep hs0 hc (fun _ h => h) id (fun _ => ?_) (hinterval hn)⟩',1)
scan = scan.replace('          exact ⟨cc, hsub, hmem, by omega,','          refine ⟨cc, hsub, hmem, by omega,',1)
scan = scan.replace('      | mul d s t =>','          apply stableUnrecorded\n          intro hq hl _\n          exact ⟨hl, s, v, ⟨hpos, by by_contra h; exact hz ⟨by omega, hq, hl⟩⟩, hm, hq, rfl⟩\n      | mul d s t =>',1)
scan = scan.replace('hmem, by omega⟩\n        · have hc\'', 'hmem, by omega,\n            fun hn => intervalStep hs0 hc (recordCheap_subset S d v cheap) recordCheap_nodup\n              stableRecorded (hinterval hn)⟩\n        · have hc\'',1)
scan = scan.replace('(fun _ h => List.mem_append_right _ h)', '(fun _ h => List.mem_append_right _ h)')
scan = scan.replace('hcsub.trans hold, ?_, ?_⟩','hcsub.trans hold, ?_, ?_, ?_⟩',1)
scan = scan.replace('        · exact ⟨cc, hcsub, hmem, by omega⟩','''          · intro hn
            exact intervalStep hs0 hc (fun _ h => h) id
              (fun _ => stableUnrecorded (fun _ hn _ => False.elim (hn hl)))
              (hinterval (List.nodup_append.mp hn).2.1)
        · exact ⟨cc, hcsub, hmem, by omega,
            fun hn => intervalStep hs0 hc (fun _ h => h) id
              (fun _ => stableUnrecorded (fun _ hn _ => False.elim (hn hl))) (hinterval hn)⟩''',1)
scan = scan.replace('hmem,by omega⟩','hmem,by omega,\n            fun hn => intervalStep hs0 hc (recordCheap_subset S d z cheap) recordCheap_nodup\n              stableRecorded (hinterval hn)⟩',1)
scan = scan.replace('hmem,by dsimp only [z] at hcost; omega⟩','hmem,by dsimp only [z] at hcost; omega,\n            fun hn => intervalStep hs0 hc (fun _ h => h) id\n              (fun _ => stableUnrecorded (fun hq hl _ => False.elim (hz ⟨hq,hl⟩))) (hinterval hn)⟩',1)
post = post.replace('obtain ⟨cc, _, hmem, hcost⟩ := hallScan','obtain ⟨cc, _, hmem, hcost, _⟩ := hallScan')
out = pre + Path('work/interval_helpers.txt').read_text() + '\nprivate theorem hallScan' + scan + '/-- Match first cheap operand' + post
Path(sys.argv[2]).write_text(out)
