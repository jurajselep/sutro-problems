// Replay the actual binary compression X A X^T, not just the corank-one formula.
use std::time::Instant;

fn bit(x: u64) -> u64 { (x.count_ones() % 2) as u64 }
fn act(rows: &[u64], vector: u64) -> u64 {
    rows.iter().enumerate().fold(0, |s,(i,r)| s | (bit(r & vector) << i))
}
fn inverse(a: &[u64]) -> Option<Vec<u64>> {
    let n = a.len();
    let mut m = a.to_vec();
    let mut inv = (0..n).map(|i| 1u64 << i).collect::<Vec<_>>();
    for j in 0..n {
        let pivot=(j..n).find(|&i| m[i] & (1<<j) != 0)?;
        m.swap(j,pivot); inv.swap(j,pivot);
        for i in 0..n {
            if i!=j && m[i] & (1<<j)!=0 {
                m[i]^=m[j]; inv[i]^=inv[j];
            }
        }
    }
    Some(inv)
}
fn check(a: &[u64], w: u64, z: u64) -> usize {
    let n=a.len(); let p=z.trailing_zeros() as usize;
    let x=(0..n).filter(|&i| i!=p)
        .map(|i| (1<<i) | ((z>>i & 1) << p)).collect::<Vec<u64>>();
    let compressed=x.iter().map(|&r| act(&x,act(a,r))).collect::<Vec<u64>>();
    let inv=inverse(&compressed).expect("full rank compression");
    let mut failed=0;
    let edges=a.iter().map(|r| r.count_ones() as usize).sum::<usize>()/2;
    for i in 0..n {
        let column=act(&x,1<<i);
        let q=act(&inv,column);
        let xtq=x.iter().enumerate().fold(0, |s,(k,r)| if q>>k&1==1 {s^r} else {s});
        let actual=act(a,xtq);
        assert_eq!(actual, (1<<i) ^ if w>>i&1==1 {z} else {0});
        if a[i].count_ones()==1 && actual>>i&1==0 {failed+=1}
    }
    assert!(failed + (n-1)/2 <= edges);
    failed
}
fn put(a: &mut [u64], i: usize, j: usize) { a[i]|=1<<j; a[j]|=1<<i; }
fn main(){
    let start=Instant::now(); let mut graphs=0;let mut compressions=0; let mut tight=0;
    let mut any=0;
    for mask in 0u32..1<<10 {
        let mut a=vec![0;5]; let mut k=0;
        for i in 0..5 {for j in i+1..5 {if mask>>k&1==1 {put(&mut a,i,j)} k+=1}}
        if a.contains(&0) {continue}
        let ker=(1..32).filter(|&v|act(&a,v)==0).collect::<Vec<_>>();
        if ker.len()!=1 {continue}
        graphs+=1; let w=ker[0];let e=mask.count_ones() as usize;
        for z in 1u64..32 {
            if z.count_ones()<3 || bit(w&z)==0 {continue}
            let fail=check(&a,w,z);compressions+=1;
            if fail>0 {any+=1}
            if fail>0 && fail+2==e {tight+=1}
        }
    }
    let mut controls=vec![];
    for npath in [3,5] {
        let mut a=vec![0;33]; for i in 0..npath-1 {put(&mut a,i,i+1)}
        for i in (npath..33).step_by(2) {put(&mut a,i,i+1)}
        let w=(0..npath).step_by(2).fold(0,|s,i|s|1<<i);
        let z=if npath==3 {1 | 1<<3 | 1<<4} else {1|1<<2|1<<4};
        let failed=check(&a,w,z);assert_eq!(failed,(npath-1)/2);
        controls.push(failed);
    }
    println!("{{\"occupied_five_vertex_corank_one_graphs\":{graphs},\"distinct_nonzero_direction_compressions\":{compressions},\"nonzero_leaf_failures\":{any},\"positive_tight_graphs_with_direction_maps\":{tight},\"path3_edges17_failed\":{},\"path5_edges18_failed\":{},\"elapsed_us\":{}}}",controls[0],controls[1],start.elapsed().as_micros());
}
