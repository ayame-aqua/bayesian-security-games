// Run with node verify.js. Exact integer comparisons; no floating point ratios.
"use strict";
const check=b=>{if(!b)throw Error("failed")};
let ramps=0;
for(let d=2n;d<=48n;d++){
  const F=2n**d,D=4n*F,m=2n*d+2n,E=32n*m*F*D*D,W=5n*F-3n;
  // eps=1/E. Strict bypass margin throughout the upper box.
  check(D*(E-2n*F)>3n*F*E);
  check(2n*m*F<E);
  // midpoint index F*E/(2E+D)
  check(2n*F*E>(F-1n)*(2n*E+D));
  // interior estimate at e <= sigma/8
  check(32n*(24n*D+1n)<4n*E && W*E>2n);
  // B/a <= (9/2+(2+D/E)*F)/(1-2FD/E) < 4F
  check(9n*E+2n*(2n*E+D)*F<8n*F*(E-2n*F*D));
  check(1800n*m*F<E);
  check(E===128n*m*F*F*D);
  for(const L of [1n,2n,3n,7n,32n]){
    // u=i/(128 L), scaled loss u(1-2Lu); numerator over 128^2 L
    let best=0n;
    for(let i=0n;i<=64n;i++){
      const loss=i*(128n-2n*i);
      check(loss*8n*L<=128n*128n*L);
      if(loss>best)best=loss;
      ramps++;
    }
    check(best*8n===128n*128n);
  }
}
console.log({ramps});