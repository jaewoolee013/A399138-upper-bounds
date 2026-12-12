// Three mutually perpendicular saturated planes. Exhaustive enumeration.
'use strict'
const fs=require('fs')
for(const n of process.argv.slice(2).map(Number)){
 const read=t=>JSON.parse(fs.readFileSync('data/'+t+n+'.json'))
 const R=read('planes').map(f=>f.map(row=>row.reduce((s,x)=>s|1<<x,0)))
 const C=R.map(r=>r.map((_,x)=>r.reduce((s,t,y)=>s|((t>>x&1)<<y),0)))
 const P=R.map(r=>r.flatMap((t,y)=>r.map((_,x)=>[x,y]).filter(([x])=>t>>x&1)))
 const near=read('near')
 let tables={}
 function table(i,j){
   if(tables[256*i+j])return tables[256*i+j]
   let h=new Map
   for(let rows of [R,near])for(let r of rows){
     let col=0
     for(let y=0;y<n;y++)col|=((r[y]>>i)&1)<<y
     let key=col*256+r[j]
     if(!h.has(key))h.set(key,[])
     h.get(key).push([rows===R?0:1,r])
   }
   tables[256*i+j]=h;return h
 }
 let V=n**3, id=(x,y,z)=>x+n*y+n*n*z
 let coord=Array.from({length:V},(_,i)=>[i%n,Math.floor(i/n)%n,Math.floor(i/n/n)])
 let gcd=(x,y)=>y?gcd(y,x%y):Math.abs(x)
 let rays=coord.map(([x,y,z],p)=>coord.map(([a,b,c],q)=>{
   if(p==q)return []
   let d=gcd(x-a,gcd(y-b,z-c)),l=[]
   for(let s=1-n;s<n;s++)if(s&&s!=d){
     let u=x+s*((a-x)/d),v=y+s*((b-y)/d),w=z+s*((c-z)/d)
     if(u>=0&&u<n&&v>=0&&v<n&&w>=0&&w<n)l.push(id(u,v,w))
   }
   return l
 }))
 let hits=new Int32Array(V),counts=[0,0],hist=Array(n*2+1).fill(0),survive=[]
 let num=0
 // Indices sorted by distance to nearest boundary. Reflect and permute axes.
 for(let i=0;i<n/2;i++)for(let j=i;j<n/2;j++)for(let k=j;k<n/2;k++){
   let t1=table(i,j),t2=table(i,k),t3=table(j,k)
   let h=new Map
   for(let c=0;c<R.length;c++){
     let key=R[c][k]*256+C[c][j]
     if(!h.has(key))h.set(key,[])
     h.get(key).push(c)
   }
   for(let a=0;a<R.length;a++)for(let b=0;b<R.length;b++)if(R[a][j]==R[b][k]){
     let cs=h.get(C[a][i]*256+C[b][i])
     if(!cs)continue
     next:for(let c of cs){
       counts[0]++;num++
       let pts=[...P[a].map(([x,y])=>id(x,y,k)),...P[b].filter(([x,z])=>z!=k).map(([x,z])=>id(x,j,z)),...P[c].filter(([y,z])=>z!=k&&y!=j).map(([y,z])=>id(i,y,z))]
       for(let p=0;p<pts.length;p++){
         if(hits[pts[p]]==num)continue next
         for(let q=0;q<p;q++)for(let r of rays[pts[p]][pts[q]])hits[r]=num
       }
       counts[1]++
       function deficit(T,x0,y0,row,col,sx,sy,sz,skip){
         let total=0,ban=new Uint16Array(n)
         for(let z=0;z<n;z++)if(z!=skip){
           for(let y=0;y<n;y++){
             let mask=0
             for(let x=0;x<n;x++)if(hits[x*sx+y*sy+z*sz]==num)mask|=1<<x
             ban[y]=mask
           }
           let cost=2
           let list=T.get(col[z]*256+row[z])
           if(list) check:for(let [d,r] of list){
             for(let y=0;y<n;y++)if(r[y]&ban[y])continue check
             cost=(Math.min(z,n-1-z)>skip)?Math.max(d,1):d;break
           }
           total+=cost
         }
         return total
       }
       let D=Math.max(deficit(t1,i,j,R[b],R[c],1,n,n*n,k),
          deficit(t2,i,k,R[a],C[c],1,n*n,n,j),
          deficit(t3,j,k,C[a],C[b],n,n*n,1,i))
       hist[D]++
       if(D<=(n==7?9:7))survive.push([i,j,k,a,b,c,D])
     }
   }
 }
 console.log(n,counts,hist,'survive',survive.length,survive.slice(0,3))
 if(n===7)fs.writeFileSync('data/nine7.json',JSON.stringify(survive))
 if(survive.length!==(n===7?72:0))throw Error('unexpected survivors')
}
