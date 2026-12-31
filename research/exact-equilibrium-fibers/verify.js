// Run with node verify.js. Integer eighth-index units, including both ties.
"use strict";
function check(ok) { if (!ok) throw Error("check failed"); }
let knots=0, samples=0;
for(let d=2;d<=12;d++){
  const F=2**d;
  let last=[];
  for(let k=0;k<=12*F;k++){
    const z=[];
    for(let i=0;i<=d;i++){
      const h=8*2**i, r=k%(2*h);
      z.push(!i ? 4 : k<=8*F ? Math.min(r,2*h-r) : i===d ? k : 8*F-k);
    }
    if(k%8===4 && k<8*F){
      knots++;
      last.push(z[1]);
      const j=last.length-1;
      if(j>=2) check(Math.abs(last[j]-2*last[j-1]+last[j-2])===8);
      // Work in twice-flow units for the midpoint attack.
      let y=k/4, edges=0;
      const deg=Array(2*d+2).fill(0);
      for(let i=d;i>0;i--){
        const a=2**i, cross=y>a;
        check(y%2===1 && 0<y && y<2*a && y!==a);
        for(let side=0;side<2;side++){
          deg[2*i+side]++; deg[2*i-2+(side^Number(cross))]++; edges++;
        }
        check(cross ? z[i]+z[i-1]===8*a && z[i]>z[i-1] :
                      z[i]===z[i-1] && z[i]+z[i-1]<8*a);
        y=Math.min(y,2*a-y);
      }
      deg[0]++; deg[1]++; edges++;
      check(y===1 && edges===2*d+1 && deg.every((v,i)=>v===(i>=2*d?1:2)));
    }
    for(let n of new Set([Math.min(F,Math.floor((k+4)/8)),Math.min(F,Math.floor((k+3)/8))])){
      let y=n;
      for(let i=d;i>0;i--){
        const a=2**(i-1), lo=Math.min(a,y), hi=Math.max(0,y-a);
        for(let [flow,gain] of [[lo,z[i]-z[i-1]],[hi,z[i]+z[i-1]-16*a]]){
          check((!flow || gain>=0) && (flow===a || gain<=0));
        }
        y=lo-hi;
      }
      check(z[0]===4 && z[d]===k);
      samples++;
    }
  }
  check(last.length===F);
}
console.log({knots,samples});