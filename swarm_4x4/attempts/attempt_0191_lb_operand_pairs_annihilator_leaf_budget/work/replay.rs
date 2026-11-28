// Enumerate every 2-, 3-, or 4-character subset, deriving its cuts independently.
use std::collections::BTreeMap;

fn mul(mut x: u8, mut y: u8) -> u8 {
    let mut z = 0;
    while y != 0 {
        if y & 1 != 0 { z ^= x; }
        y >>= 1;
        x = (x << 1) ^ if x & 8 != 0 { 19 } else { 0 };
    }
    z
}
fn dot(a: u8, b: u8) -> bool { (a & b).count_ones() % 2 == 1 }
fn mask(pred: impl Fn(u8) -> bool) -> u16 {
    (1..16).fold(0, |bits, f| bits | (u16::from(pred(f)) << f))
}
fn main() {
    let inv: Vec<u8> = (0..16).map(|f| (1..16).find(|x| mul(f,*x)==1).unwrap_or(0)).collect();
    let visibility: Vec<u16> = (0..16).map(|t| mask(|f| dot(f,t))).collect();
    let misses: Vec<Vec<u16>> = (0..16).map(|t|
        (0..16).map(|l| mask(|f| dot(f,t) && !dot(l,inv[f as usize]))).collect()).collect();
    let mut summary = BTreeMap::new();
    for high in (0..=u16::MAX).step_by(2) {
        let h = high.count_ones();
        if !(2..=4).contains(&h) { continue; }
        let compatible: Vec<usize> = (1..16).filter(|&t| misses[t].iter().any(|m| m & !high == 0)).collect();
        let annihilator=mask(|f| compatible.iter().all(|&t| !dot(f,t as u8)));
        let a=annihilator.count_ones();
        *summary.entry((h,a)).or_insert(0u32)+=1;
        match h {
            2 => {
                let choose=if a==15 { 254 } else { annihilator };
                assert_eq!(choose & !annihilator,0);
                assert_eq!(choose.count_ones(),7);
                assert!(visibility.iter().all(|v| (v & choose).count_ones()<=4));
            }
            3 => assert!(a>=1),
            4 if a==0 => {
                let cut=mask(|f| compatible.iter().filter(|&&t|dot(f,t as u8)).count()==2);
                assert_eq!(cut.count_ones(),10);
                assert!(compatible.iter().all(|&t|(cut & visibility[t]).count_ones()<=4));
                for u in &visibility { for v in &visibility {
                    assert!((cut & (u|v)).count_ones()<=9);
                }}
            }
            _ => (),
        }
    }
    print!("[");
    for (i, ((h,a),count)) in summary.iter().enumerate() {
        if i>0 {print!(",");}
        print!("{{\"high\":{},\"annihilators\":{},\"high_sets\":{}}}",h,a,count);
    }
    println!("]");
}
