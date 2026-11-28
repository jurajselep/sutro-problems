from crosscheck import *
from itertools import product

# Calculate the strongest integer arrival lower bound at each quadratic read
# count by minimizing the two-segment witness inequalities.
dim=(0,8,12,16,16,20,20,24,24,24,28,28,28,32,32,32,32)
def arrival(s,q,overlap):
    def req(k,tail):
        w1=max(0,dim[k]-s)
        w2=min(max(0,dim[max(0,tail-e)]+e-s-q) for e in range(min(s+q,tail)+1))
        return w1+w2+2*(32-s)
    return max([req(k,16-k) for k in range(17)]+([req(7,10)] if overlap else []))

if __name__=='__main__':
    for s in (0,1,4,9,16,25):
        print(s,[arrival(s,q,True) for q in range(9)])
