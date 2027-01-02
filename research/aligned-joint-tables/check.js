// Exact integer sanity checks. Run: node check.js
function check(x){ if(!x) throw Error("failed"); }
let pairs=0, thresholds=0, supports=0;
for(let M=16; M<=128; M+=8){
  for(let a=0;a<M;a++) for(let b=a+8;b<=M;b++){
    // Midpoints (2k+1)/(2M) in the middle quarter.
    let count=0;
    for(let k=0;k<M;k++){
      let t=4*(2*k+1)-8*a;
      count+=Number(3*(b-a)<=t && t<=5*(b-a));
    }
    check(8*count>=b-a); thresholds++;
  }
}
for(let u=0;u<=32;u++) for(let v=0;v<=32;v++)
for(let z=8;z<=16;z++){
  const x=t=>(64-t)*u+t*v;
  check(64*32-x(z)+x(z+40)>=24*32); pairs++;
}
// Unit-scale game before positive perturbation. Threshold grid size 8.
// At budget s-1+s*k/16, check primal and greedy dual agree.
// Scores in units 1/(16*K*sMax); coverage in sixteenths.
for(let K=1;K<=8;K++) for(let j=0;j<K;j++) for(let k=0;k<=16;k++){
  const S=2**(K-1), R=16*(2**j-1)+2**j*k;
  let primal=0, intercept=0, scores=[];
  for(let l=0;l<K;l++){
    const s=2**l, c=l<j?16:l===j?k:0;
    let load=8;
    primal+=8*(16-c)*S; intercept+=8*16*S;
    for(let t=1;t<16;t+=2){
      primal+=Math.max(t-c,0)*S;
      if(t>c){ load++; intercept+=t*S; }
    }
    for(let i=0;i<s;i++) scores.push(load*S/s);
  }
  scores.sort((a,b)=>b-a);
  let dual=intercept;
  scores.forEach((w,i)=>{ dual-=w*Math.max(0,Math.min(16,R-16*i)); });
  check(dual===primal); supports++;
}
console.log({pairs,thresholds,supports});
