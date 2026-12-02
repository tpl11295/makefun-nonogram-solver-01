import{readFileSync,mkdirSync,writeFileSync}from'node:fs';
import{join}from'node:path';
const I=process.env.MAKEFUN_INPUT_DIR||'/input',O=process.env.MAKEFUN_OUTPUT_DIR||'/output';
let W,H,N,RC,CC,G,Bd;
function mt(n,m){return Array.from({length:n},()=>new Array(m).fill(0));}
function dp(c,bl){
const L=c.length,k=bl.length,F=[0],E=[0];
for(let i=0;i<L;i++){F.push(F[i]+(c[i]===1));E.push(E[i]+(c[i]===2));}
const f=mt(L+1,k+1);
f[0][0]=1;
for(let i=1;i<=L;i++)f[i][0]=F[i]?0:1;
for(let j=1;j<=k;j++)for(let i=1;i<=L;i++){
let v=c[i-1]!==1&&f[i-1][j]?1:0;
const s=i-bl[j-1];
if(s>=0&&E[i]-E[s]===0&&(s===0||c[s-1]!==1)&&(s===0?j===1:f[s-1][j-1]))v=1;
f[i][j]=v;
}
const b=mt(L+1,k+1);
b[L][k]=1;
for(let i=L-1;i>=0;i--)b[i][k]=F[L]-F[i]?0:1;
for(let j=k-1;j>=0;j--)for(let i=L-1;i>=0;i--){
let v=c[i]!==1&&b[i+1][j]?1:0;
const e=i+bl[j];
if(e<=L&&E[e]-E[i]===0&&(e===L||c[e]!==1)&&(e===L?j+1===k:b[e+1][j+1]))v=1;
b[i][j]=v;
}
return{f,b,F,E};
}
function sl(c,bl){
const L=c.length,k=bl.length,{f,b,E}=dp(c,bl);
if(!f[L][k])return 1;
const d=new Array(L+1).fill(0);
for(let j=0;j<k;j++)for(let s=0;s+bl[j]<=L;s++){
const e=s+bl[j];
if(E[e]-E[s]!==0||(s>0&&c[s-1]===1)||(e<L&&c[e]===1))continue;
if(!(s===0?j===0:f[s-1][j]))continue;
if(!(e===L?j+1===k:b[e+1][j+1]))continue;
d[s]++;d[e]--;
}
let ch=0,run=0;
for(let p=0;p<L;p++){
run+=d[p];
let ce=0;
for(let j=0;j<=k;j++)if(f[p][j]&&b[p+1][j]){ce=1;break;}
if(c[p]===1){if(!run)return 1;}
else if(c[p]===2){if(!ce)return 1;}
else{
if(!run&&!ce)return 1;
if(run&&!ce){c[p]=1;ch=1;}
else if(ce&&!run){c[p]=2;ch=1;}
}
}
return ch?2:0;
}
function cp(c,bl){
Bd.u++;
const L=c.length,k=bl.length,P=65,{F,E}=dp(c,bl);
const t=mt(L+1,k+1);
t[0][0]=1;
for(let i=1;i<=L;i++)t[i][0]=F[i]?0:1;
for(let j=1;j<=k;j++)for(let i=1;i<=L;i++){
let v=c[i-1]!==1?t[i-1][j]:0;
const s=i-bl[j-1];
if(s>=0&&E[i]-E[s]===0&&(s===0||c[s-1]!==1))v+=s===0?(j===1?1:0):t[s-1][j-1];
t[i][j]=v>P?P:v;
}
return t[L][k];
}
function ep(c,bl,cap){
Bd.u++;
const L=c.length,k=bl.length,{b,F,E}=dp(c,bl),out=[],st=new Array(k);
(function rec(j,lo){
if(out.length>=cap)return;
if(j===k){if(F[L]-F[lo]===0)out.push(st.slice());return;}
let rem=0;
for(let q=j+1;q<k;q++)rem+=bl[q]+1;
for(let s=lo;s+bl[j]+rem<=L;s++){
const e=s+bl[j];
if(E[e]-E[s]!==0||(e<L&&c[e]===1)||F[s]-F[j===0?0:lo-1]!==0)continue;
if(!(e===L?j+1===k:b[e+1][j+1]))continue;
st[j]=s;rec(j+1,e+1);
if(out.length>=cap)return;
}
})(0,0);
return out;
}
function sd(g){for(let i=0;i<N;i++)if(g[i]===0)return 0;return 1;}
function pr(g,dR,dC){
while(true){
let ix=-1,rw=0;
for(let r=0;r<H;r++)if(dR[r]){ix=r;rw=1;break;}
if(ix<0)for(let c=0;c<W;c++)if(dC[c]){ix=c;break;}
if(ix<0)return 0;
if(rw)dR[ix]=0;else dC[ix]=0;
const L=rw?W:H,bl=rw?RC[ix]:CC[ix],ln=new Array(L);
for(let i=0;i<L;i++)ln[i]=g[rw?ix*W+i:i*W+ix];
let un=0;
for(let i=0;i<L;i++)if(ln[i]===0){un=1;break;}
if(!un)continue;
Bd.u++;
if(Bd.u>Bd.lim)return 1;
const s=sl(ln,bl);
if(s===1)return 2;
if(s===2)for(let i=0;i<L;i++){
const v=ln[i],gi=rw?ix*W+i:i*W+ix;
if(g[gi]!==v){g[gi]=v;if(rw)dC[i]=1;else dR[i]=1;}
}
}
}
function tr(p,v){
const t=G.slice();t[p]=v;
const dR=new Uint8Array(H),dC=new Uint8Array(W);
dR[(p/W)|0]=1;dC[p%W]=1;
const s=pr(t,dR,dC);
if(s===2)return{st:2};
if(s===1)return{st:1};
return{st:sd(t)?3:0,g:t};
}
function pb(){
while(true){
let fx=0;
const un=[];
for(let i=0;i<N;i++)if(G[i]===0)un.push(i);
if(!un.length)return 3;
for(const p of un){
if(G[p]!==0)continue;
const A=tr(p,1),B=tr(p,2);
if(A.st===1||B.st===1)return 1;
if(A.st===2&&B.st===2)return 2;
if(A.st===2){G.set(B.g);if(sd(G))return 3;fx=1;continue;}
if(B.st===2){G.set(A.g);if(sd(G))return 3;fx=1;continue;}
if(A.st===3){G.set(A.g);return 3;}
if(B.st===3){G.set(B.g);return 3;}
let an=0;const ch=[];
for(let i=0;i<N;i++)if(A.g[i]!==0&&A.g[i]===B.g[i]&&G[i]===0){G[i]=A.g[i];an=1;ch.push(i);}
if(an){
const dR=new Uint8Array(H),dC=new Uint8Array(W);
for(const i of ch){dR[(i/W)|0]=1;dC[i%W]=1;}
const s=pr(G,dR,dC);
if(s===2)return 2;
if(s===1)return 1;
if(sd(G))return 3;
fx=1;
}
}
if(!fx)return 0;
}
}
function dfs(g0){
if(Bd.u>Bd.lim)return null;
const cd=[];
for(let r=0;r<H;r++){let u=0;for(let i=0;i<W;i++)if(g0[r*W+i]===0)u++;if(u)cd.push([1,r,u]);}
for(let c=0;c<W;c++){let u=0;for(let i=0;i<H;i++)if(g0[i*W+c]===0)u++;if(u)cd.push([0,c,u]);}
if(!cd.length)return g0;
cd.sort((a,b)=>a[2]-b[2]||b[0]-a[0]||a[1]-b[1]);
let pk=null;
for(const t of cd.slice(0,6)){
const L=t[0]?W:H,bl=t[0]?RC[t[1]]:CC[t[1]],ln=new Array(L);
for(let i=0;i<L;i++)ln[i]=g0[t[0]?t[1]*W+i:i*W+t[1]];
const n=cp(ln,bl);
if(n>=2&&n<=64&&(!pk||n<pk.n))pk={r:t[0],x:t[1],n,ln,bl};
}
if(pk){
const ps=ep(pk.ln,pk.bl,64);
if(ps.length)for(const s of ps){
const ng=g0.slice();
for(let i=0;i<pk.ln.length;i++)ng[pk.r?pk.x*W+i:i*W+pk.x]=2;
for(let j=0;j<pk.bl.length;j++)for(let i=0;i<pk.bl[j];i++)ng[pk.r?pk.x*W+s[j]+i:(s[j]+i)*W+pk.x]=1;
const dR=new Uint8Array(H),dC=new Uint8Array(W);
if(pk.r){dR[pk.x]=1;for(let i=0;i<W;i++)if(ng[pk.x*W+i]!==g0[pk.x*W+i])dC[i]=1;}
else{dC[pk.x]=1;for(let i=0;i<H;i++)if(ng[i*W+pk.x]!==g0[i*W+pk.x])dR[i]=1;}
const st=pr(ng,dR,dC);
if(st!==0)continue;
if(sd(ng))return ng;
const r=dfs(ng);
if(r)return r;
if(Bd.u>Bd.lim)return null;
}
if(ps.length)return null;
}
const t=cd[0];
let p=-1;
if(t[0]){for(let i=0;i<W;i++)if(g0[t[1]*W+i]===0){p=t[1]*W+i;break;}}
else{for(let i=0;i<H;i++)if(g0[i*W+t[1]]===0){p=i*W+t[1];break;}}
for(const v of[1,2]){
const ng=g0.slice();ng[p]=v;
const dR=new Uint8Array(H),dC=new Uint8Array(W);
dR[(p/W)|0]=1;dC[p%W]=1;
const st=pr(ng,dR,dC);
if(st!==0)continue;
if(sd(ng))return ng;
const r=dfs(ng);
if(r)return r;
if(Bd.u>Bd.lim)return null;
}
return null;
}
function sv(){
G=new Int8Array(N);
Bd={u:0,lim:N<=900?20000:N<=2500?100000:25000};
const dR=new Uint8Array(H).fill(1),dC=new Uint8Array(W).fill(1);
let s=pr(G,dR,dC);
if(s===0&&sd(G))return G;
if(s!==0)return null;
s=pb();
if(s===3)return G;
if(s!==0)return null;
return dfs(G);
}
for(let id=1;id<=10;id++){
const n='i'+String(id).padStart(3,'0');
const ls=readFileSync(join(I,n,'puzzle.txt'),'utf8').trim().split('\n');
const wh=ls[0].trim().split(/\s+/).map(Number);
W=wh[0];H=wh[1];N=W*H;
const pc=s=>s.trim()==='0'?[]:s.trim().split(/\s+/).map(Number);
RC=[];CC=[];
for(let i=0;i<H;i++)RC.push(pc(ls[1+i]));
for(let i=0;i<W;i++)CC.push(pc(ls[1+H+i]));
const sol=sv();
mkdirSync(join(O,n),{recursive:true});
let o='';
for(let r=0;r<H;r++){for(let c=0;c<W;c++)o+=sol&&sol[r*W+c]===1?'#':'.';o+='\n';}
writeFileSync(join(O,n,'solution.txt'),o);
}
