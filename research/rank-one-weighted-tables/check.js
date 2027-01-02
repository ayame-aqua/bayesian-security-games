// node check.js -- exact integer regressions, not a formal proof
function check(x){ if (!x) throw Error("failed"); }
let shield=0, windows=0, pairs=0, scales=0;
// h=16 units, adjacent mobile step d in [h,2h].
// If an earlier site lies within h of current, sentinel beats current by >=h.
for(let gap=1;gap<=12;gap++) for(let d=16;d<=32;d++)
for(let c=20;c<=28;c++) for(let old=0;old<=gap*d+c+16;old++){
  check(gap*64-old+c>=16);
  check(64-c>=16);
  shield++;
}
// Middle-quarter mass on midpoint grids, endpoints on the grid.
for(let M=16;M<=128;M+=8) for(let a=M/4;a<=3*M/4;a++)
for(let b=a+8;b<=3*M/4;b++){
  let count=0;
  for(let i=0;i<M;i++){
    const z=4*(2*i+1)-8*a;
    if(z>=3*(b-a) && z<=5*(b-a)) count++;
  }
  check(8*count>=b-a); windows++;
}
// At 1/8 and 7/8 wrong probabilities sum to >=1/4.
for(let x=0;x<=128;x++) for(let y=0;y<=128;y++){
  check(8*128-(7*x+y)+(x+7*y)>=2*128); pairs++;
}
// For 2^(-n-1)<eta<=2^(-n), h>=1/n.
// 16 eta^(3/4) < sqrt(eta*h), and 4 eta/h < 1/2.
for(let n=64n;n<=1024n;n++){
  check((1n<<n)>65536n*n*n && (1n<<n)>8n*n); scales++;
}
console.log({shield,windows,pairs,scales});
