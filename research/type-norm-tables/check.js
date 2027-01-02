// node check.js. Exact integers; no dependencies.
let windows=0, clusters=0, affine=0;
function check(x){ if(!x) throw Error('failed'); }
// Units h/8. Cells [0,64] shifted by 64*i, centers at 32.
// Each sample is >=5h/8 from any switch in [31,33].
// In units h/256 the gap lower bound is 4*5-4=16.
for(let n=1;n<=100;n++) for(let i=0;i<n;i++){
  for(let z of [8,24,40]){
    const l=64*i+z-2,r=64*i+z+2;
    check(l>64*i && r<64*(i+1));
    for(const t of [64*i+31,64*i+33]){
      const dist=z<32?t-r:l-t;
      check(4*dist-4>=16);
    }
    windows++;
  }
}
// Midpoint count in central 1/32 of each cell.
// Coordinate numerators with denominator 64*M*n.
for(let n=1;n<=64;n++) for(let M=64*n;M<=64*n+80;M++){
  let counts=Array(n).fill(0);
  for(let k=0;k<M;k++){
    const y=32*(2*k+1)*n;
    const i=Math.floor(y/(64*M)), offset=y-64*M*i;
    if(31*M<=offset && offset<=33*M) counts[i]++;
  }
  for(const x of counts){check(64*n*x>=M);clusters++;}
}
// For 3 good points verify the incompatible secant slopes,
// probabilities expressed in 64ths, distances in h/8.
for(let a=0;a<=8;a++) for(let b=0;b<=8;b++)
for(let c=56;c<=64;c++) for(let d=12;d<=20;d++)
for(let e=12;e<=20;e++){
  check((b-a)*e<(c-b)*d); affine++;
}
console.log({windows,clusters,affine});
