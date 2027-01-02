// node check.js. All computations are exact integers below 2^53.
let samples=0, groups=0;
for(let n=2;n<=160;n+=2) for(let j=0;j<=n;j++)
for(let t of [-1,0,1]){
  let above=n/2;
  // units 1/(8n) in budget and 1/(64n) in payoff difference
  for(let i=1;i<=n;i++){
    const delta=(4*j+t-4*i+2)*(i%2?1:-1);
    if(Math.abs(delta)<(i>j?i-j:j-i+1)) throw Error('rank');
    if(delta>0) above++;
  }
  if(above!==n+j%2) throw Error('majority');
  samples++;
}
// Check the ordered packing step on unequal adjacent intervals.
// D_i = right(i+k)-left(i). Verify sum D_i <= (k+1) total length.
for(let n=2;n<=256;n++){
  const a=[0];
  for(let i=1;i<=n;i++) a.push(a[i-1]+1+(i*i+3*n)%97);
  for(let k=1;2*k<=n;k++){
    let sum=0;
    for(let i=0;i+k<n;i++) sum+=a[i+k+1]-a[i];
    if(sum>(k+1)*a[n]) throw Error('overlap');
    groups++;
  }
}
console.log({samples,groups});
