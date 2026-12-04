'use strict'
const fs=require('fs')
const [P,Q,F,nodes,root,K]=JSON.parse(fs.readFileSync(process.argv[2],'utf8'))
const add=Array.from({length:9},(_,i)=>P.map((p,j)=>p*(i%3)+Q[j]*Math.floor(i/3)+1))
let calls=0, deepest=0
// All intermediates have absolute value below 2^39, well within exact integers.
// The +1 in add changes balanced digits -1,0,1 to remainders 0,1,2.
function visit(id,i,a,b,c,d,e,f){
  if(id===-2)throw Error('unresolved path at '+i)
  calls++
  if(i>deepest)deepest=i
  const edges=nodes[id]
  for(let j=0;j<edges.length;j++){
    const v=edges[j],end=3*v[0]+3
    for(let t=end-3;t<end;t++){
      const s=add[t]
      const A=a+s[0],aa=Math.floor(A/3)
      let bits=1<<(A-3*aa)
      const B=b+s[1],bb=Math.floor(B/3)
      bits|=1<<(B-3*bb);if((bits&5)===5)continue
      const C=c+s[2],cc=Math.floor(C/3)
      bits|=1<<(C-3*cc);if((bits&5)===5)continue
      const D=d+s[3],dd=Math.floor(D/3)
      bits|=1<<(D-3*dd);if((bits&5)===5)continue
      const E=e+s[4],ee=Math.floor(E/3)
      bits|=1<<(E-3*ee);if((bits&5)===5)continue
      const G=f+s[5],gg=Math.floor(G/3)
      bits|=1<<(G-3*gg);if((bits&5)===5)continue
      visit(v[1],i+1,aa,bb,cc,dd,ee,gg)
    }
  }
}
if(root!==-1)for(let i=0;i<F.length;i++){
  visit(root,0,...F[i])
  if(i%100===0)console.log(i,F.length,calls,deepest)
}
console.log('PASS',process.argv[2],K,F.length,calls,deepest)
