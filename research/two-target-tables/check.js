// Run with node check.js. All quantities are integers below 2^53.
let tests=0, chords=0;
function ok(b){if(!b) throw Error("identity failed");}
for(let n=2;n<=160;n+=2){
  for(let j=0;j<=n;j++){
    for(const offset of [-1,0,1]){
      // budget numerator in units 1/(8n); threshold gaps in 1/(32n)
      const R=4*n+4*j+offset;
      let above=n-1; // upper anchor, units 1/(4n)
      for(let h=1;h<=n;h++){
        const gap=(h%2?1:-1)*(R-(4*n+4*h-2));
        ok(Math.abs(gap)>=1);
        if(gap>0) above+=2;
      }
      ok(above===2*n+(j%2?1:-1));
      tests++;
    }
    // (1/(4n)-3/(1024n^2))/(64n)>1/(1024n^2)
    ok(256*n-3>64*n);
  }
}
// Independent finite saddle replay. Priors are uniform over 3 types.
// Lines have intercept i/4 and slope s/4; q=k/4.
// r and u use units 1/16 and 1/64 respectively. x uses units 1/4.
for(let seed=0;seed<120;seed++){
 const k=1+seed%3;
 const lines=Array.from({length:3},(_,i)=>[(seed*(3+i)+i*7)%11-5,(seed*(2+i)+i)%5]);
 const rows=[];
 for(let R=0;R<=32;R++){
   const L=Math.max(0,4*R-64), U=Math.min(64,4*R);
   const a=lines.map(([i,s])=>16*i+s*R);
   const u=Math.max(L,Math.min(U,[...a].sort((x,y)=>y-x)[Math.floor(3*k/4)]));
   let X=a.map(v=>v>u?4:0), rem=3*k-X.reduce((p,v)=>p+v,0);
   for(let i=0;i<3;i++) if(a[i]===u) {X[i]=Math.min(4,Math.max(0,rem));rem-=X[i];}
   const D=3*k-X.reduce((p,v)=>p+v,0);
   ok(D*u===Math.min(D*L,D*U));
   if(R) ok(u>=rows[R-1].u && u<=rows[R-1].u+4);
   rows.push({u,X,D,a});
 }
 for(const base of [0,16]) for(let l=base;l<base+16;l++) for(let r=l+1;r<=base+16;r++){
   const A=rows[l], B=rows[r], R=l+r, u=A.u+B.u;
   const slope=P=>P.X.reduce((v,x,i)=>v+x*lines[i][1],0)+4*P.D*(P.D>=0?base/16:1-base/16);
   const diff=slope(B)-slope(A);
   let cost=0,D=A.D+B.D;
   for(let i=0;i<3;i++){
     const gap=A.a[i]+B.a[i]-u;
     cost+=8*Math.max(0,gap)-(A.X[i]+B.X[i])*gap;
   }
   cost+=D*u-Math.min(D*Math.max(0,4*R-128),D*Math.min(128,4*R));
   ok(cost>=0 && cost<=(r-l)*diff);
   chords++;
 }
}
console.log({tests,chords});
