use std::{collections::BinaryHeap,env,fs,time::Instant};
const S:i32=256;
type Price=[i32;8];
#[derive(Clone)]
struct Move {
    i:usize, j:usize, k:usize, births:Vec<usize>, b:Vec<usize>, e:Vec<usize>, delta:Vec<i32>
}
struct Dual {
    costs:Vec<i32>, size:usize, offset:i32
}
impl Dual {
    fn cost(&self,w:usize,b:usize,e:usize)->i32{
        self.costs[(w*self.size+b)*self.size+e]
    }
    fn total(&self,b:&[usize],e:&[usize],w:&[usize])->i32 {
        (0..w.len()).map(|v|self.cost(w[v],b[v],e[v])).sum::<i32>()-self.offset
    }
    fn new(rows:&[Price],maxw:usize)->Self {
        let size=rows.len();
        let mut costs=vec![0;(maxw+1)*size*size];
        for w in 1..=maxw {
            for (b,start) in rows.iter().enumerate() {
                for (e,stop) in rows.iter().enumerate().skip(b+1) {
                    let mut c=i32::MAX;
                    for t in 0..8 { c=c.min(S*w as i32*(t+1) as i32+stop[t]-start[t]); }
                    costs[(w*size+b)*size+e]=c;
                }
            }
        }
        let offset=(0..7).map(|i|rows[size-1][i]*(2*i+1) as i32).sum();
        Self{costs,size,offset}
    }
}
fn nums(s:&str)->Vec<usize>{s.split_whitespace().map(|s|s.parse().unwrap()).collect()}
fn read(dir:&str)->(Vec<Vec<usize>>,Vec<usize>,Vec<usize>) {
    let txt=fs::read_to_string(format!("{dir}/program")).unwrap();
    let mut lines=txt.lines(); let m=nums(lines.next().unwrap())[0];
    let ops:Vec<Vec<usize>>=(0..m).map(|_|nums(lines.next().unwrap())[1..].to_owned()).collect();
    let outputs=nums(lines.next().unwrap()); let mut w=vec![0;m+32];
    for &v in ops.iter().flatten().chain(&outputs){w[v]+=1;}
    (ops,outputs,w)
}
fn intervals(order:&[usize],ops:&[Vec<usize>],outputs:&[usize])->Option<(Vec<usize>,Vec<usize>)> {
    let m=order.len();let mut b=vec![0;m+32];let mut e=vec![0;m+32];
    for (i,&op) in order.iter().enumerate() {
        b[32+op]=i+1;
        for &v in &ops[op] {
            if v>=32 && (b[v]==0 || b[v]>=i+1){return None;}
            e[v]=i+1;
        }
    }
    for &v in outputs{e[v]=m+1;}
    Some((b,e))
}
fn scramble(mut n:u64)->u64{n=n.wrapping_add(0x9e3779b97f4a7c15);n=(n^(n>>30)).wrapping_mul(0xbf58476d1ce4e5b9);n=(n^(n>>27)).wrapping_mul(0x94d049bb133111eb);n^(n>>31)}
fn main(){
    let args:Vec<_>=env::args().collect(); let dir=&args[1];
    let maxlen=args[2].parse::<usize>().unwrap(); let keep=args[3].parse::<usize>().unwrap();
    let limit=args.get(4).map_or(u64::MAX,|v|v.parse().unwrap());
    let (ops,outputs,w)=read(dir);let m=ops.len();let origin=(0..m).collect::<Vec<_>>();
    let (b,e)=intervals(&origin,&ops,&outputs).unwrap();
    let raw=fs::read_to_string(format!("{dir}/prices")).unwrap();
    let rows:Vec<Price>=raw.lines().map(|s|nums(s).iter().map(|&p|i32::try_from(p).unwrap()).collect::<Vec<_>>().try_into().unwrap()).collect();
    assert_eq!(rows.len()%(m+2),0);let duals=rows.chunks(m+2).map(|p|Dual::new(p,*w.iter().max().unwrap())).collect::<Vec<_>>();
    let baseline=duals.iter().map(|d|d.total(&b,&e,&w)).collect::<Vec<_>>();
    let mut moves=Vec::new();
    for i in 0..m {for j in i+1..=m.min(i+maxlen){for k in j+1..=m.min(j+maxlen){
        let mut ord=origin.clone();ord[i..k].rotate_left(j-i);
        if let Some((bb,ee))=intervals(&ord,&ops,&outputs) {
            let delta=duals.iter().zip(&baseline).map(|(d,&x)|d.total(&bb,&ee,&w)-x).collect();
            moves.push(Move{i,j,k,births:(i+32..k+32).collect(),b:bb,e:ee,delta});
        }
    }}}
    let start=Instant::now();let mut n=0u64;let mut live=0u64;let mut best=i32::MAX;
    let mut ranked=BinaryHeap::new();
    'outer:for (fi,f) in moves.iter().enumerate(){
        for (gi,g) in moves.iter().enumerate().skip(moves.partition_point(|x|x.i<=f.k)){
            if n>=limit {break 'outer;}
            n+=1;
            let mut lb=i32::MIN;
            for (di,d) in duals.iter().enumerate(){
                let mut probe=baseline[di]+f.delta[di]+g.delta[di];
                for &v in &f.births {
                    if g.e[v]!=e[v] {
                        let wt=w[v]; let a=b[v];let z=e[v];let aa=f.b[v];let zz=g.e[v];
                        probe+=d.cost(wt,aa,zz)+d.cost(wt,a,z)-d.cost(wt,aa,z)-d.cost(wt,a,zz);
                    }
                }
                // Cross-check the optimized delta on the first pair in every 65536.
                if n%65536==1{
                    let mut ord=origin.clone();ord[f.i..f.k].rotate_left(f.j-f.i);ord[g.i..g.k].rotate_left(g.j-g.i);
                    let (bb,ee)=intervals(&ord,&ops,&outputs).unwrap();assert_eq!(probe,d.total(&bb,&ee,&w));
                }
                lb=lb.max(probe);if lb>665*S{break;}
            }
            if lb<=665*S {
                best=best.min(lb);live+=1;
                let item=(lb,scramble(fi as u64*((moves.len()+1)as u64)+gi as u64),fi,gi);
                if ranked.len()<keep{ranked.push(item);}else if keep!=0 && Some(&item)<ranked.peek(){ranked.pop();ranked.push(item);}
            }
        }
    }
    let elapsed=start.elapsed().as_secs_f64();
    eprintln!("moves={} duals={} pairs={} survivors={} cutoff=665 best_surviving_dual={} seconds={:.6} pairs_per_second={:.0}",moves.len(),duals.len(),n,live,best as f64/S as f64,elapsed,n as f64/elapsed);
    for (lb,_,fi,gi) in ranked.into_sorted_vec(){
        let f=&moves[fi];let g=&moves[gi]; println!("{} {} {} {} {} {} {}",lb,f.i,f.j,f.k,g.i,g.j,g.k);
    }
}
