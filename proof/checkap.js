// Independent AP argument: anchor the CENTER layer by D4 and reflect the first layer
// in each center point to rule out points of the last layer. No prefiltered triples.
'use strict'
const fs=require('fs')
let R=JSON.parse(fs.readFileSync('data/near7.json'))
let N=R.length
let F=JSON.parse(fs.readFileSync('data/planes7.json')).map(f=>f.map(r=>2**r[0]+2**r[1]))
let catalog=R.concat(F)
const seq=n=>Array.from({length:n},(_,i)=>i)
let D=seq(7),spots=seq(49)
const points=catalog.map(p=>spots.filter(i=>p[i/7|0]>>(i%7)&1))
let col=catalog.map((p,i)=>D.map(x=>points[i].reduce((s,q)=>s+(q%7==x?1<<(q/7|0):0),0)))
let rep=new Set()
let encode=a=>a.reduce((s,v)=>s*128+v,0)
for(let i=0;i<N;i++){
 let vals=[]
 for(let r of [R[i],col[i]])for(let f of [r,r.slice().reverse()]){
   vals.push(encode(f),encode(f.map(x=>D.reduce((s,k)=>2*s+(x>>k&1),0))))
 }
 if(encode(R[i])===Math.min(...vals))rep.add(i)
}
let tests=[]
for(let start=0;start<7;start++)for(let step=1;start+2*step<=6;step++){
 let key=(a,b,c)=>16384*a+128*b+c
 let map=new Map
 let z=[start,start+step,start+2*step]
 for(let i=catalog.length-1;i>=0;i--){
   let v=key(...z.map(k=>catalog[i][k]))
   if(!map.has(v))map.set(v,[])
   map.get(v).push(i)
 }
 // Lookup for the third point forced by a pair, indexed only by in-plane indices.
 let ban=[]
 for(let r=0;r<3;r++)for(let s=r+1;s<3;s++){
   let pair=[]
   for(let p of spots)for(let q of spots){
     let t=[]
     for(let h of D)if(!z.includes(h)){
       let den=z[s]-z[r],num=h-z[r]
       let x=(p%7)*den+((q%7)-(p%7))*num
       let y=(p/7|0)*den+((q/7|0)-(p/7|0))*num
       if(x%den==0&&y%den==0&&x>=0&&x<7*den&&y>=0&&y<7*den)t.push(x/den+7*(y/den)+49*h)
     }
     pair.push(t)
   }
   ban.push([r,s,pair])
 }
 tests.push({z,map,ban,num:0})
}
let triples=0,weighted=0
function account(i,j,k,mult){
 triples++;weighted+=mult
 let ids=[i,j,k]
 next:for(let test of tests){
   let lists=[]
   for(let rows of [R,col]){
     let credit=0
     for(let a=0;a<7;a++){
       let list=test.map.get(16384*rows[i][a]+128*rows[j][a]+rows[k][a])
       lists.push(list)
       if(list)credit+=list[0]>=N?2:1
     }
     if(credit<5)continue next
   }
   test.num++
   let bad=new Uint8Array(343)
   for(let [r,s,pair] of test.ban)for(let p of points[ids[r]])for(let q of points[ids[s]])for(let b of pair[49*p+q])bad[b]=1
   for(let dir of [0,1]){
     let ceiling=0
     for(let a=0;a<7;a++){
       let list=lists[dir*7+a],cap=12
       if(list) opts:for(let f of list){
         for(let p of points[f]){
           let off=(dir?a+7*(p%7):7*a+p%7)+49*(p/7|0)
           if(bad[off])continue opts
         }
         cap=f<N?13:14;break
       }
       ceiling+=cap
     }
     if(ceiling<89)continue next
   }
   throw Error(JSON.stringify([i,j,k,test.z]))
 }
}
// Build compatibility lists for two restricted rows. 
let by=seq(49).map(()=>new Map())
let size=seq(128).map(i=>i.toString(2).replace(/0/g,'').length)
let low=new Int32Array(N),high=new Int32Array(N)
for(let j=0;j<N;j++)for(let q of points[j]){
 if(q<28)low[j]|=1<<q
 else high[j]|=1<<(q-28)
}
let index=0
for(let j of rep){
 let L=new Int32Array(49),H=new Int32Array(49)
 let orbit=new Set()
 for(let r of [R[j],col[j]])for(let f of [r,r.slice().reverse()]){
   orbit.add(encode(f));orbit.add(encode(f.map(x=>D.reduce((s,k)=>2*s+(x>>k&1),0))))
 }
 for(let p of spots)for(let q of points[j]){
    let x=2*(q%7)-p%7,y=2*(q/7|0)-(p/7|0)
    if(x<0||x>6||y<0||y>6)continue
    if(y<4)L[p]|=1<<(7*y+x)
    else H[p]|=1<<(7*(y-4)+x)
 }
 for(let i=0;i<N;i++){
   let l=0,h=0
   for(let p of points[i]){l|=L[p];h|=H[p]}
   let a=-1,b=-1,u=-1,v=-1,A,B
   for(let t=0;t<7;t++){
     let w=(t<4?l>>(7*t):h>>(7*(t-4)))&127,s=size[w]
     if(s>u){v=u;b=a;B=A;u=s;a=t;A=w}
     else if(s>v){v=s;b=t;B=w}
   }
   if(u==7||v>=6)continue
   let hash=128*A+B,map=by[7*a+b],list=map.get(hash)
   if(!list){
     list=[]
     for(let t=0;t<N;t++)if(!(R[t][a]&A)&&!(R[t][b]&B))list.push(t)
     map.set(hash,list)
   }
   for(let k of list)if(!(low[k]&l)&&!(high[k]&h))account(i,j,k,orbit.size)
 }
 if(++index%200==0)console.log(index,triples,weighted)
}
console.log('representatives',index,'triples',triples,'expanded',weighted,'prefilter',tests.map(t=>[t.z,t.num]),'unresolved 0')
if(weighted!==9075988)throw Error("expanded count")
