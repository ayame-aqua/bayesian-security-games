// node verify.js. Coverage tick = epsilon/2; lengths in log(rho) units.
// Endpoint rows only: the paper proof excludes all other targets.
"use strict";
function check(x){ if(!x) throw Error("check failed"); }
let total=0;
for(let d=2;d<=10;d++){
  const F=2**d,m=2*d+2,D=4*F,E=32*m*F*D*D,U=E/D,S=m-2,T=m-1;
  check(Number.isSafeInteger(2*E*m));
  const zero=Array(m).fill(0),start=zero.map((_,i)=>i%2?0:2);
  function C(k){
    const c=[],mean=E/2+(2*U+1)*k;
    for(let i=0;i<=d;i++){
      const p=2**(i+2),r=k%p,z=Math.min(r,p-r);
      c.push(mean+z,mean-z);
    }
    return c;
  }
  function rows(n){
    let y=n;
    const a=[[S,T,-F,F,F-n,1]];
    for(let i=d;i>0;i--){
      const s=2*i,t=s+1,h=2**(i-1),l=Math.min(h,y),b=Math.max(y-h,0);
      a.push([s,s-2,0,h,l,0],[t-2,t,0,h,l,0],
             [s,t-2,2*h,h,b,0],[s-2,t,2*h,h,b,0]);
      y=l-b;
    }
    a.push([0,1,1,1,y,0]);
    return a;
  }
  function move(c,b,n,seed,den=1){
    den=BigInt(den); c=c.map(BigInt);b=b.map(BigInt);
    const arcs=[],load=zero.slice(),q=zero.slice();
    let hit=false;
    for(const [u,v,cost,h,f,w] of rows(n)){
      load[u]+=h-f; load[v]+=f; q[u]+=w?0:h; q[v]+=w?h:0;
      function gap(x){
        const z=x[u]-x[v]-BigInt(2*cost)*den;
        return w ? z*BigInt(U)-x[v] : z;
      }
      const g=gap(c),a=gap(b);
      for(const x of [g,a])check((!f||x>=0)&&(f===h||x<=0));
      if(!g){
        if(f<h)arcs.push([u,v,w]);
        if(f>0)arcs.push([v,u,-w]);
      } else if(!a) hit=true;
    }
    check(load.every((x,i)=>x===q[i]));
    const dist=Array(m).fill(Infinity);dist[seed]=0;
    for(let k=1;k<m;k++)for(const [i,j,w] of arcs)dist[j]=Math.min(dist[j],dist[i]+w);
    for(const [i,j,w] of arcs)check(dist[j]<=dist[i]+w);
    check(dist[seed]===0);
    for(let i=0;i<m;i++){
      const a=b[i]-c[i],s=b[seed]-c[seed];
      check(b[i]<BigInt(2*E)*den && s>0 && a>=0);
      if(dist[i]===Infinity)check(!a);
      else if(dist[i]===0)check(a===s);
      else if(dist[i]===1)check(a*BigInt(U+1)===s*BigInt(U));
      else if(dist[i]===-1)check(a*BigInt(U)===s*BigInt(U+1));
      else throw Error("unexpected distance");
    }
    const budget=b.reduce((x,y)=>x+y,0n);
    check(budget<=BigInt(2*E*(m-1))*den&&(hit||budget===BigInt(2*E*(m-1))*den));
    total++;
  }
  for(const root of [S,1]){
    const q=root===S ? 1n : BigInt(U+1);
    const a=root===S ? start.map(BigInt) : zero.map((_,i)=>i%2 ? 2n*BigInt(F)*BigInt(U):0n);
    move(zero,a,0,root,q);
    move(a,C(1).map(x=>BigInt(x)*q),0,root,q);
    for(let n=1;n<F;n++){
      const left=C(2*n-1),right=C(2*n+1),mid=C(2*n);
      const k=31-Math.clz32(n&-n);
      for(let i=0;i<2*k+2 && (root===S || n%2);i++)
        mid[i]=left[i]+2*U+(root===S ? 0 : 2);
      move(left,mid,n,root);
      move(mid,right,n,root);
    }
    const last=C(2*F-1).map(BigInt);
    const rates=last.map((_,i)=>BigInt(U+Number(i===S || (root===1 && i%2 && i<T))));
    const den=rates.reduce((x,y)=>x+y);
    const slack=BigInt(2*E*(m-1))-last.reduce((x,y)=>x+y);
    move(last.map(x=>x*den),last.map((x,i)=>x*den+slack*rates[i]),F,root,den);
  }
}
console.log({total});