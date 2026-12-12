// Search seven-grid stacks of almost saturated layers.
'use strict'
const fs=require('fs')
const F=JSON.parse(fs.readFileSync('data/near7.json'))
const N=F.length
const pts=F.map(f=>f.flatMap((r,y)=>f.map((_,x)=>x+7*y).filter(p=>(r>>(p%7))&1)))
const lo=pts.map(p=>p.reduce((m,i)=>i<28?m|1<<i:m,0))
const hi=pts.map(p=>p.reduce((m,i)=>i>=28?m|1<<(i-28):m,0))
let rev=Array.from({length:128},(_,s)=>parseInt(s.toString(2).padStart(7,'0').split('').reverse().join(''),2))
let reps=[]
F.forEach((f,i)=>{
 let g=f.map((_,x)=>f.reduce((v,t,y)=>v|((t>>x&1)<<y),0))
 let D=[]
 for(let p of [f,g])for(let q of [p,p.slice().reverse()])D.push(q.join(),q.map(t=>rev[t]).join())
 if(f.join()==D.sort()[0])reps.push(i)
})
console.log('D4 reps',reps.length)
// Lookup of disjoint planar masks via 7-row trie. Select children compatible with each forbidden row.
const lists=Array.from({length:128},(_,t)=>Array.from({length:128},(_,i)=>i).filter(i=>i&&!(t&i)&&i.toString(2).split('1').length<=3))
let words=Math.ceil(N/32),hits=Array.from({length:7},()=>Array.from({length:128},()=>new Int32Array(words)))
for(let y=0;y<7;y++)for(let i=0;i<N;i++)for(let t=0;t<128;t++)if(!(F[i][y]&t))hits[y][t][i>>5]|=1<<(i%32)
let tiny=lists.map(l=>l.length==0?2:l.length==1?1:0)
let stats=[0,0,0,0],checks=0,weight=[],expanded=0
function query(l,h,callback){
 let a=l&127,b=(l>>7)&127,c=(l>>14)&127,d=l>>21,e=h&127,f=(h>>7)&127,g=h>>14
 if(tiny[a]+tiny[b]+tiny[c]+tiny[d]+tiny[e]+tiny[f]+tiny[g]>1)return
 checks++
 let A=hits[0][a],B=hits[1][b],C=hits[2][c],D=hits[3][d],E=hits[4][e],H=hits[5][f],G=hits[6][g]
 for(let w=0;w<words;w++){
  let r=A[w]&B[w]&C[w]&D[w]&E[w]&H[w]&G[w]
  while(r){
    let k=31-Math.clz32(r&-r)
    callback(32*w+k)
    r&=r-1
  }
 }
}
function pre(d,t){
 let L=new Int32Array(N*49),H=new Int32Array(N*49)
 for(let p=0;p<49;p++){
   let X=[],Y=[]
   for(let q=0;q<49;q++){
     let x=(q%7)*(d-t)+(p%7)*t,y=Math.floor(q/7)*(d-t)+Math.floor(p/7)*t
     let u=(x+7*y)/d
     if(x<0||y<0||x>=7*d||y>=7*d||x%d||y%d)u=-1
     X.push(u>=0&&u<28?1<<u:0);Y.push(u>=28?1<<(u-28):0)
   }
   for(let i=0;i<N;i++){
     let l=0,h=0
     for(let q of pts[i]){l|=X[q];h|=Y[q]}
     L[i*49+p]=l;H[i*49+p]=h
   }
 }
 return [L,H]
}
let [L,H]=pre(2,1)
let A,B,Q
let all=JSON.parse(fs.readFileSync('data/planes7.json')).map(p=>p.map(([x,y])=>(1<<x)|(1<<y))).concat(F)
const cases=[]
for(let d=1;d<=3;d++)for(let s=0;s+d<=3;s++){
 let h=new Map
 for(let [i,p] of all.entries()){
   let key=p[s]+128*p[s+d]+16384*p[s+d+d]
   if(!h.has(key))h.set(key,[])
   h.get(key).push(i)
 }
 cases.push({s,d,h,cheap:0,left:[]})
}
let col=F.map(f=>f.map((_,x)=>f.reduce((v,t,y)=>v|((t>>x&1)<<y),0)))
function middle(k){
 stats[1]++;expanded+=weight[A]
 outer:for(let o of cases){
   let {d,s,h}=o
   for(let R of [F,col]){
     let loss=0
     for(let j=0;j<7;j++){
       let L=h.get(R[A][j]+128*R[k][j]+16384*R[B][j])
       loss+=!L?2:L[0]>=132?1:0
     }
     if(loss>9)continue outer
   }
   o.cheap++
   let u=new Int32Array(49),v=new Int32Array(49)
   for(let [first,second,p,q] of [[A,k,s,s+d],[A,B,s,s+2*d],[k,B,s+d,s+2*d]]){
     for(let a of pts[first])for(let b of pts[second])for(let t=0;t<7;t++){
       if(t==s||t==s+d||t==s+2*d)continue
       let x=((q-t)*(a%7)+(t-p)*(b%7))/(q-p)
       let y=((q-t)*Math.floor(a/7)+(t-p)*Math.floor(b/7))/(q-p)
       if(Number.isInteger(x)&&Number.isInteger(y)&&x>=0&&x<7&&y>=0&&y<7){
         u[7*y+t]|=1<<x;v[7*x+t]|=1<<y
       }
     }
   }
   for(let R of [F,col]){
     let ban=R===F?u:v,loss=0
     for(let j=0;j<7;j++){
       let L=h.get(R[A][j]+128*R[k][j]+16384*R[B][j])
       let cost=2
       if(L)opt:for(let idx of L){
         for(let t=0;t<7;t++)if(all[idx][t]&ban[j*7+t])continue opt
         cost=idx>=132?1:0;break
       }
       loss+=cost
     }
     if(loss>9)continue outer
   }
   o.left.push([A,k,B])
 }
}

for(let t=0;t<reps.length;t++){
 let a=reps[t];A=a
 let orbit=new Set()
 for(let r of [F[a],col[a]])for(let f of [r,r.slice().reverse()]){orbit.add(f.join());orbit.add(f.map(t=>rev[t]).join())}
 weight[a]=orbit.size
 for(let b=0;b<N;b++){
   let l=0,h=0;B=b
   for(let p of pts[b]){l|=L[a*49+p];h|=H[a*49+p]}
   stats[0]++
   query(l,h,middle)
 }
 if(t%100==0)console.log(t,stats,checks)
}
console.log('end',stats,checks,cases.map(({s,d,cheap,left})=>[s,d,cheap,left.length]))

console.log("expanded",expanded)
if(expanded!==9075988||cases.some(o=>o.left.length))throw Error('AP check failed')
