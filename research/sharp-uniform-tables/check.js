// node check.js. Integer tests of the inequalities driving both lower bounds.
"use strict";
function check(b){if(!b)throw Error("failed")}
let blocks=0, midpoints=0, cases=0;
for(let m=2;m<=160;m++)for(let h=1;h<=m;h++){
  // Twice the unscaled quadratic arch at each integer.
  const V=j=>(2*m+1)*j-j*j;
  let top=0;
  for(let j=0;j<=h;j++){
    const diff=h*V(j)-j*V(h);
    check(diff===h*j*(h-j));top=Math.max(top,diff);
  }
  check(top===h*Math.floor(h*h/4));blocks++;
}
for(let s=1;s<=64;s++){
  let v=[0];
  for(let j=0;j<s;j++)v.push(v[j]+2*s-j);
  for(let i=0;i<s;i++)for(let j=i+1;j<=s;j++){
    const u=(i+j)>>1;
    check(2*((j-i)*v[u]-(j-u)*v[i]-(u-i)*v[j])===(j-i)*(u-i)*(j-u));
    midpoints++;
  }
}
for(let b=6n;b<=16n;b++)for(let k=1n;k<=12n;k++){
  const den=1n<<(2n*b); // eta=1/den
  if(4096n*k>den)continue;
  for(const L of [1n<<(b-1n),1n<<b,(1n<<b)+3n]){
    const m=L*((1n<<k)-1n)+1n, last=L<<(k-1n);
    let prev=0n,prevD=1n,mass=0n;
    const D=2n*last*last;
    for(let i=0n;i<k;i++){
      const s=L<<i;
      if(i)check(prev*s*s>=2n*s*prevD);
      prev=s+1n;prevD=s*s;
      mass+=D*((3n*s*s+s)/2n)/(s*s);
      check((2n*den+s*11n*(1n<<b))<=15n*s*(1n<<b));
    }
    check(2n*m*mass+D<=6n*m*k*D && m>L);cases++;
  }
}
console.log({blocks,midpoints,cases});