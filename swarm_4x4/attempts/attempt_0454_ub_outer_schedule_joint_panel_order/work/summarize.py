"""Summarize complete runs and the last durable checkpoints of longer sweeps."""
import ast
from pathlib import Path

WORK = Path(__file__).resolve().parent


def beam_stats(stem):
    lines = (WORK/f'{stem}.log').read_text().splitlines()
    progress = [line for line in lines if line.startswith(('final','progress'))][-1]
    counts = ast.literal_eval(progress[progress.index('{'):])
    exact = [n for (n,e),count in counts.items() if e and count]
    total = sum(counts.values())
    proven = sum(count for (_,e),count in counts.items() if e)
    print(stem,progress.split('{')[0],total,proven,min(exact),max(exact),counts.get((665,True),0))


def grid_stats(stem):
    lines = (WORK/f'{stem}.log').read_text().splitlines()
    samples = [line for line in lines if line.startswith(('progress','final'))]
    if not samples:
        print(stem,'no printed checkpoint',lines[-1:] )
        return
    line = samples[-1]
    stats = ast.literal_eval(line[line.index('{'):])
    counts = {}
    for marker,n in stats.items():
        label = marker[0] if isinstance(marker,tuple) else marker
        counts[label] = counts.get(label,0)+n
    print(stem,line.split('{')[0],counts)


for name in ('pilot','walk'):
    beam_stats(name)
for name in ('grid-pilot','grid-tight','grid-exhaustive','both-balanced'):
    grid_stats(name)
for name in ('changed-tie','restricted-cutoff','pair-full','column0','tail-balance','unrestricted',
             'normalized-cal','normal-pair','normal-free','normal-tie','normal-balanced-wider','normal-three'):
    p = WORK/f'{name}.log'
    if p.exists():
        print(name,[line for line in p.read_text().splitlines() if line.startswith(('status','placed'))])
