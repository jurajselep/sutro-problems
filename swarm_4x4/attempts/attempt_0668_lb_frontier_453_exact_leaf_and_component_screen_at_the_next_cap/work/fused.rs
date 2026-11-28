use std::collections::BTreeMap;
use std::time::Instant;

#[allow(dead_code)]
mod counters {
    include!("../../../scripts/joint_reserve.rs");
    pub fn rows(cap: i64, emit: &mut dyn FnMut([i64;14])) -> u128 {
        scan(cap,Frontier::SmallProductVisibility,Some(emit)).unwrap()
    }
}
fn leaf_possible(p:i64,d:i64,c:i64)->bool {
    let delta=4*d+8*p-480;
    for b in 2*c..=(delta-c).div_euclid(2) {
        let n=2*p-d-b;
        if n<0 || n>d {continue}
        for z in 0..=(d-n).min((delta-2*b-c).div_euclid(8)) {
            for h in 0..=(delta-2*b-c-8*z)/2 {
                for u in 0..=(15-h).min(delta-2*b-c-8*z-2*h) {
                    let fails=(d-n-z)*(2-h).max(0);
                    let spare=delta-2*b-c-8*z-2*h-u;
                    if fails<=(2+b)*u && (spare>0 || u==0 || fails+c*(u-1)<=(2+b)*u) {return true}
                }
            }
        }
    }
    false
}
fn main(){
    let cap=std::env::args().nth(1).unwrap().parse().unwrap();
    let start=Instant::now();let mut assignments=0;let mut component=0;let mut leaf=0;
    let mut counts=BTreeMap::new();
    let rows=counters::rows(cap,&mut |row|{
        let [c,n,n1,_,m,_,_,p,_,_,r9,_,_,extra]=row;
        let quarters=(c+3)/4;
        let mut h=(120+c+quarters).max(if p<40 {121} else {120});
        if p<=38 || 4*p < 152+3*c+quarters {h=h.max(122+c+c/4)}
        let lo=h-2*p;
        let hi=((n+4+m+32+2*extra)/2).min(4+m+n1+extra)
            .min((n+r9+c-22+32+2*extra)/2).min(r9+c-22+n1+extra);
        assignments+=(hi-lo+1).max(0);
        let supply=4+n+m+extra;
        // Both physical component inequalities decrease monotonically with the total D.
        let small=if p<=38 {1} else {0};
        let end=hi.min((30*supply+26*p-1920-10*small).div_euclid(22))
            .min((20*supply+18*p-1280-5*small).div_euclid(16));
        for d in lo..=end{
            component+=1;
            let entry=counts.entry((p,d,c)).or_insert_with(||(leaf_possible(p,d,c),0u64));
            if entry.0 {entry.1+=1;leaf+=1}
        }
    });
    println!("{} {} {} {} {} {}",cap,rows,assignments,component,leaf,start.elapsed().as_nanos());
    for ((p,d,c),(ok,n)) in counts {if ok {println!("{} {} {} {}",p,d,c,n)}}
}
