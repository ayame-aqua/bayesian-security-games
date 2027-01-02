// node check.js -- integer regressions of fractional charging and packing
let charges=0, hulls=0;
function check(x){if(!x)throw Error('inequality');}
// n pairs; labels + and - already oriented by the two desired majorities.
// Per-type budgets split evenly over the pairs with two memberships.
// All preference differences below are sampled from 1-Lipschitz paths.
// Units: tolerance 1; test distances 2 within pairs and 1 between.
for(let n=1;n<=5;n++){
 const a=[];
 function walk(){
  if(a.length<2*n){
   for(let v=-3;v<=3;v++){
    if(a.length && Math.abs(v-a.at(-1))>(a.length%2?2:1))continue;
    a.push(v);walk();a.pop();
   }
   return;
  }
  let C=[];
  for(let j=0;j<n;j++)if(a[2*j]>0&&a[2*j+1]<0)C.push(j);
  if(!C.length)return;
  // lcm(1,...,14)
  const U=360360;
  for(let i=0;i<n;i++){
   const x=a[2*i], y=a[2*i+1];
   const b=Number(x>0)+Number(y<0);
   const cap=(x>0?U/x:0)+(y<0?-U/y:0);
   const charge=C.reduce((s,j)=>s+U/(3*Math.abs(i-j)+2),0);
   // cap >= assigned charge + (memberships - 1)/width
   check(cap*C.length>=charge+(b-1)*(U/2)*C.length); charges++;
  }
 }
 walk();
}
for(let n=2;n<=256;n++){
 const end=[0];
 for(let i=1;i<=n;i++)end.push(end[i-1]+1+(i*i+7*n)%101);
 for(let k=1;2*k<=n;k++){
  let sum=0;
  for(let i=0;i+k<n;i++)sum+=end[i+k+1]-end[i];
  check(sum<=(k+1)*end[n]);hulls++;
 }
}
console.log({charges,hulls});
