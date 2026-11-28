// Exact failure counts for a physical leaf on all binary 4 × 4 invertible matrices.
// An arbitrary output tag of rank r can be changed to diag(I_r, 0). Applying
// the two inverse changes of basis to the inverse-pairing functional is bijective.
use std::time::Instant;

fn inverse(a: u16) -> Option<u16> {
    let mut rows = [0u16; 4];
    for (i, row) in rows.iter_mut().enumerate() {
        *row = (a >> (4*i) & 15) | (16 << i);
    }
    for i in 0..4 {
        let pivot = (i..4).find(|&j| rows[j] & (1<<i) != 0)?;
        rows.swap(i, pivot);
        for j in 0..4 {
            if j != i && rows[j] & (1 << i) != 0 {
                rows[j] ^= rows[i];
            }
        }
    }
    Some(rows.iter().enumerate().fold(0, |acc,(i,row)| acc | ((row >> 4) << (4*i))))
}

fn hadamard(freq: &mut [i32]) {
    let mut stride=1;
    while stride<freq.len() {
        for block in freq.chunks_exact_mut(2*stride) {
            let (left,right)=block.split_at_mut(stride);
            for (x,y) in left.iter_mut().zip(right.iter_mut()) {
                let (a,b)=(*x,*y);
                *x=a+b;
                *y=a-b;
            }
        }
        stride *= 2;
    }
}

fn multiply(a: u16, b: u16) -> u16 {
    let mut c=0;
    for i in 0..4 {
        let mut r=0;
        for j in 0..4 {
            if a & (1<<(4*i+j)) != 0 { r ^= (b>>(4*j))&15; }
        }
        c |= r << (4*i);
    }
    c
}

fn count_pencils(gl: &[(u16,u16)]) -> usize {
    // Same binary companion matrix as Algebra.compP1 in the Lean project.
    let x = 8 | 9<<4 | 2<<8 | 4<<12;
    let id=0x8421;
    let basis=[id,x,multiply(x,x),multiply(x,multiply(x,x))];
    let field: Vec<_>=(0..16).map(|n| (0..4).filter(|i| n & (1<<i)!=0).fold(0,|a,i| a^basis[i])).collect();
    let codes=[0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8];
    for f in 1..16 { assert_eq!(multiply(field[f],field[codes[f]]),id); }
    let mut seen=vec![false;1<<16];
    let mut pencils=0;
    for &(a,_) in gl {
        if seen[usize::from(a)] { continue; }
        for &v in &field[1..] {
            let p=usize::from(multiply(a,v));
            assert!(!seen[p]);
            seen[p]=true;
        }
        pencils+=1;
    }
    assert!(gl.iter().all(|&(x,_)| seen[usize::from(x)]));
    assert_eq!(pencils,1344);
    pencils
}

fn check_saturated(gl: &[(u16,u16)]) {
    let mut visibility=vec![0;1<<16];
    for &(a,_) in gl { visibility[usize::from(a)]=1; }
    hadamard(&mut visibility);
    let mut saturated=0;
    let mut floor=i32::MAX;
    for (t,&coefficient) in visibility.iter().enumerate() {
        let count=(gl.len() as i32-coefficient)/2;
        assert!(count<=10752);
        if count!=10752 {continue;}
        saturated+=1;
        let mut tests=vec![0;1<<16];
        for &(a,b) in gl {
            if (a & t as u16).count_ones()%2==1 { tests[usize::from(b)]+=1; }
        }
        hadamard(&mut tests);
        let minimum=(count+tests.iter().copied().min().unwrap())/2;
        assert_eq!(minimum,4608);
        floor=floor.min(minimum);
    }
    assert_eq!(saturated,225);
    println!("pencils {} saturated_tags {} functional_masks_per_tag {} min_saturated_failures {}",
             count_pencils(gl),saturated,1<<16,floor);
}

fn main() {
    let start=Instant::now();
    let gl: Vec<_>=(0..=u16::MAX).filter_map(|a| inverse(a).map(|b| (a,b))).collect();
    assert_eq!(gl.len(),20160);
    for (a,b) in &gl { assert_eq!(inverse(*b),Some(*a)); }
    println!("rank gl selected failures_min worst_functional minimum_count");
    for rank in 1..=4 {
        let t=(0..rank).fold(0u16, |acc,i| acc | 1 << (5*i));
        let mut frequencies=vec![0;1<<16];
        for &(a,b) in &gl {
            if (a&t).count_ones()%2==1 { frequencies[usize::from(b)] += 1; }
        }
        hadamard(&mut frequencies);
        let selected=frequencies[0];
        let min_value=*frequencies.iter().min().unwrap();
        let witness=frequencies.iter().position(|d| *d==min_value).unwrap() as u16;
        let minimizers=frequencies.iter().filter(|&&d| d==min_value).count();
        let misses=gl.iter().filter(|(a,b)| (a&t).count_ones()%2==1 && (b&witness).count_ones()%2==0).count();
        assert_eq!(misses as i32,(selected+min_value)/2);
        println!("{} {} {} {} {} {}",rank,gl.len(),selected,misses,witness,minimizers);
    }
    check_saturated(&gl);
    eprintln!("elapsed_us {}",start.elapsed().as_micros());
}
