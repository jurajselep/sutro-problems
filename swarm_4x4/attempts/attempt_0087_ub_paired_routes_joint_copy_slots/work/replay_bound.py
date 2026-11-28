"""Replay a nonnegative dyadic dual against exact bounded-width path pricing."""
import argparse
from pathlib import Path
import numpy as np
from search import Model, menu, previous_dual, dyadic_bound

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("seed",type=Path)
    p.add_argument("menu")
    p.add_argument("--dual",type=Path)
    p.add_argument("--width",type=int,default=7)
    a=p.parse_args()
    m=Model(a.seed,menu(a.seed,a.menu))
    dual=np.load(a.dual) if a.dual else previous_dual(m)
    n,d=dyadic_bound(m,dual,a.width)
    print(n,d,"integer lower bound",(n+d-1)//d)
