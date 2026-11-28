"""Screen exact unrestricted-tier DP domains using mandatory live cliques."""
import argparse
from pathlib import Path

from cutset_profiles import graph
from frontier_profiles import WORK, ea
from joint_profiles import cuts, maximal
from storage_dual import priced_bound


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--anchor", type=Path, default=WORK/"control.ir")
    parser.add_argument("--windows", required=True)
    parser.add_argument("--bands", default="4")
    args = parser.parse_args()
    pg, _ = ea.parse_ir_to_ssa(args.anchor.read_text())
    life = ea.extract_liveness_and_cliques(pg)
    all_cuts = list(cuts(pg,range(len(pg.ops))))
    for region in args.windows.split(","):
        a,b = map(int,region.split(":"))
        fixed = all_cuts[:a+1]+all_cuts[b:]
        for band in map(int,args.bands.split(",")):
            _, cliques, mandatory, _ = graph(pg,life,a,b,band)
            peak = max(c.bit_count() for c in (*fixed,*cliques.values()))
            tiers = (peak+2)//2
            lo,*_ = priced_bound(life[3],maximal(fixed+mandatory),tiers)
            print(region,"band",band,"states",len(cliques),"peak",peak,
                  "tiers",tiers,"lower",lo/1024,"excludes664",lo>664*1024,flush=True)


if __name__ == "__main__":
    main()
