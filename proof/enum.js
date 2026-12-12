// Independent planar list checker. Integer determinant tests on three different rows.
// Column constraints are implied by these tests; there is no column pruning.
'use strict'
const fs=require('fs')
for(let n of [7,8]){
 let all=(1<<n)-1, pop=Array.from({length:all+1},(_,x)=>x.toString(2).split('1').length-1)
 let opts=pop.map((_,v)=>[1,2].map(s=>pop.map((_,i)=>i).filter(i=>pop[i]==s&&(v&i)==i)))
 let choices=opts[all].flat()
 let table=[]
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++){
   let t=table[(i*n+j)*n+k]=new Uint8Array(65536)
   for(let a of choices)for(let b of choices){
     let m=0
     for(let x=0;x<n;x++)if(a>>x&1)for(let y=0;y<n;y++)if(b>>y&1){
       let z=x+(y-x)*(k-i)/(j-i)
       if(z>=0&&z<n&&Number.isInteger(z))m|=1<<z
     }
     t[(a<<8)+b]=m
   }
 }
 let planes=[[],[]],row=[],free=Array.from({length:n+1},()=>new Int32Array(n).fill(all))
 function visit(j,h){
   if(j==n){planes[h].push(row.slice());return}
   for(let s=2;s>=1+h;s--)for(let r of opts[free[j][j]][s-1]){
     row[j]=r
     let holes=h+2-s
     let ok=true
     for(let k=j+1;k<n;k++){
       let m=free[j][k]
       for(let i=0;i<j;i++)m&=~table[(i*n+j)*n+k][(row[i]<<8)+r]
       free[j+1][k]=m
       holes+=Math.max(0,2-pop[m])
       if(holes>1){ok=false;break}
     }
     if(ok)visit(j+1,h+2-s)
   }
 }
 visit(0,0)
 let read=t=>JSON.parse(fs.readFileSync('data/'+t+n+'.json'))
 let sort=p=>p.map(r=>r.join()).sort().join(';')
 for(let d=0;d<2;d++){
   let ref=d?read('near'):read('planes').map(p=>p.map(([a,b])=>(1<<a)|(1<<b)))
   if(sort(planes[d])!=sort(ref))throw Error('inconsistent list')
   console.log(n,d,ref.length,'exact set match')
 }
}
