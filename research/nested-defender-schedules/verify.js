// node verify.js. Integer ticks throughout; test exact integrals, not Monte Carlo.
"use strict";
function check(p){if(!p)throw Error("check failed")}
const min=(x,y)=>x<y?x:y, max=(x,y)=>x>y?x:y, sum=a=>a.reduce((x,y)=>x+y,0n);
function matching(A){
  const col=A.map(()=>-1);
  function visit(i,seen){
    for(let j=0;j<A.length;j++)if(A[i][j]>0n&&!seen[j]){
      seen[j]=true;
      if(col[j]<0||visit(col[j],seen)){col[j]=i;return true}
    }
    return false;
  }
  A.forEach((_,i)=>check(visit(i,[])));
  const p=[];col.forEach((i,j)=>p[i]=j);return p;
}
let scenarios=0, identities=0, atoms=0;
for(let d=2;d<=9;d++){
  const m=2*d+2,M=BigInt(m),F=2n**BigInt(d),E=32n*M*F*(4n*F)**2n;
  const H=2n*(E/(4n*F))+1n, Q=24n*M*H*E;
  function coverage(tick){
    const b=BigInt(tick),mean=b*H*E,t=(b-6n*M)*E,out=[];
    for(let i=0;i<=d;i++){
      const h=(2n**BigInt(i))*24n*M*H;
      let z;
      if(t<0n)z=i===0?2n*b*H:0n;
      else if(i===0)z=4n*M*H;
      else if(t>F*24n*M*H)z=i===d?t:F*24n*M*H-t;
      else {const r=t%(2n*h);z=min(r,2n*h-r)}
      out.push(mean+z,mean-z);
    }
    check(sum(out)===b*Q/24n&&out.every(x=>x>=0n&&x<=Q));
    return out;
  }
  const grid=Array.from({length:24*(m-1)+1},(_,i)=>coverage(i));
  for(const K of [1,3]){
    scenarios++;
    const k=BigInt(K),n=m*K;
    function slot(t,s){return min(Q,max(0n,k*grid[t][Math.floor(s/K)]-BigInt(s%K)*Q))}
    const A=Array.from({length:n},(_,i)=>{
      const t=24*i/K;
      if(i>=K*(m-1))return Array.from({length:n},(_,s)=>(Q-slot(24*(m-1),s))/k);
      return Array.from({length:n},(_,s)=>slot(t+24/K,s)-slot(t,s));
    });
    const B=A.map(r=>r.slice());
    const mixture=[];
    let mass=0n;
    while(mass<Q){
      const p=matching(B);
      let w=Q;
      p.forEach((s,i)=>w=min(w,B[i][s]));
      p.forEach((s,i)=>B[i][s]-=w);
      mass+=w;atoms++;
      const count=Array.from({length:m},()=>Array(m).fill(0n));
      p.forEach((s,i)=>count[Math.floor(i/K)][Math.floor(s/K)]++);
      const colors=[];
      for(let l=0;l<K;l++){
        const perm=matching(count);colors.push(perm);
        perm.forEach((j,i)=>count[i][j]--);
      }
      mixture.push({w,p,colors});
      check(count.every(row=>sum(row)===0n));
    }
    check(mass===Q&&B.every(row=>row.every(x=>!x)));
    // One common threshold 2/5 for a pathwise check on one support atom.
    // For sampling choose atom with mass w/Q and permute colors uniformly.
    const {p,colors}=mixture[Math.floor(mixture.length/2)];
    const chosen=colors.map(()=>new Set());
    const slots=p.slice();
    const assigned=colors.map(perm=>perm.map((j,i)=>{
      const a=slots.findIndex((v,l)=>v>=0&&Math.floor(l/K)===i&&Math.floor(v/K)===j);
      check(a>=0);const s=slots[a];slots[a]=-1;return [a,s];
    }));
    for(let t=0;t<=24*(m-1);t++){
      const base=24/K*Math.floor(t*K/24);
      const freq=Array(m).fill(0n);
      assigned.forEach((order,l)=>{
        const now=new Set();
        order.forEach(([i,s])=>{
          const left=i*24/K;
          if(t>=left+24/K || (t>=left && 5n*(slot(t,s)-slot(left,s))>=2n*A[i][s]))
            now.add(Math.floor(s/K));
        });
        check([...chosen[l]].every(j=>now.has(j))); chosen[l]=now;
        check(24*now.size>=t-23&&24*now.size<=t+23);
        now.forEach(j=>freq[j]++);
      });
      check(24n*sum(freq)>k*BigInt(t)-24n && 24n*sum(freq)<k*BigInt(t)+24n);
      freq.forEach((v,j)=>check(v*Q>k*grid[t][j]-Q&&v*Q<k*grid[t][j]+Q));
      const val=Array(m).fill(0n);
      for(let s=0;s<n;s++){
        const x=slot(t,s)-slot(base,s);
        check(x>=0n&&x<=A[K*base/24][s]);
        val[Math.floor(s/K)]+=slot(base,s)+x;
      }
      val.forEach((x,j)=>{check(x===k*grid[t][j]);identities++});
    }
  }
}
console.log({scenarios,identities,atoms});