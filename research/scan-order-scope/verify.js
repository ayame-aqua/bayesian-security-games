// node verify.js. Exact rational residual-event checks; no floating point.
"use strict";
function check(ok) { if (!ok) throw Error("failed"); }
let pairs=0, chambers=0;
for (let d=2;d<=14;d++){
  const F=1<<d,m=2*d+2;
  let upper=2*(3*m+1);
  for(let n=1;n<F;n++){
    let y=n,groups=m;
    for(let i=d;i>0;i--){
      const a=1<<(i-1),lo=Math.min(a,y),hi=Math.max(0,y-a);
      for(const f of [lo,hi]) if(f>0 && f<a) groups-=2;
      y=lo-hi;
    }
    const k=31-Math.clz32(n&-n);
    check(groups===2*k+4);
    upper+=2*groups+1; chambers++;
  }
  check(upper===13*F+8*d+1);
  // C=p/q in epsilon units, rho=(U+1)/U. No reduction needed.
  const U=32n*BigInt(m*F*4*F), L=BigInt(F+1)*U;
  let p=0n,q=1n;
  for(let j=0;j<64;j++){
    const den=q*(U+1n), old=p*(U+1n), inc=L*q-p;
    const sink=old+inc, source=old+den;
    check(inc>0n && sink<L*den);
    check((U+1n)*sink===U*(source+BigInt(F)*den));
    check(source-sink<den && source-sink>=-BigInt(F)*den);
    check((L*den-sink)*(U+1n)===(L*den-old)*U);
    check(sink+den-source===inc);
    p=sink;q=den;pairs++;
  }
}
// Two-site illustration: denominator 8*2^j after j pairs,
// sink = 1/4 - 1/(4*2^j), source = sink + 1/8.
for(let j=0n;j<100n;j++){
  const den=16n<<j, t=den/4n-4n, s=t+den/8n;
  const next=t+2n;
  check(2n*next===s+den/8n && next+den/8n===s+2n);
}
console.log({pairs,chambers});