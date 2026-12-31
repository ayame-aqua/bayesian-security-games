// Run: node verify.js. All coverage differences are in units epsilon/2.
"use strict";
function check(b){ if(!b) throw new Error("failed check"); }
let gaps=0;
for(let d=2;d<=12;d++){
  const m=2*d+2, F=2**d, D=4*F;
  const E=32*m*F*D*D; // reciprocal epsilon
  const U=E/D; // reciprocal (rho - 1)
  check(Number.isSafeInteger(2*E) && Number.isInteger(U));
  function c(k){ // k=2t
    const mean=E/2+(2*U+1)*k, out=[];
    for(let i=0;i<=d;i++){
      const period=2**(i+2), r=k%period, z=Math.min(r,period-r);
      out.push(mean+z,mean-z);
    }
    return out;
  }
  const first=c(1);
  check(first.every((v,i)=>v===first[1]+(i%2===0?2:0)));
  check(first[1]>2*U); // 1 < first[0]/first[1] < rho
  for(let j=0;j<F-1;j++){
    const a=c(2*j+1), b=c(2*j+2), h=c(2*j+3);
    check(h[0]-a[0]===4*U+2 && h[m-1]-a[m-1]===4*U);
    for(let i=0;i<m;i++){
      for(const x of [b[i]-a[i],h[i]-b[i]]) check(x===2*U || x===2*U+2);
    }
    gaps++;
  }
  check(2*m*F<E); // terminal coverage slack
}
console.log({gaps});