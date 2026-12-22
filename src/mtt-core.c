/* MTT core: push/fold/call/overcall equilibrium with arbitrary stacks, antes, card priors and ICM utility.
   One source for the browser (wasm, no libc) and for the native simulator.
   MODEL GAME. Actors act once, in order. The first to enter goes all-in ("shove"); each later actor may call all-in; after one
   caller, one more may overcall. So at most three hands meet (plus: a player already all-in from blind or ante takes one slot).
   Two-way equity: exact 169x169 table with card removal. Three-way: pairwise formula fitted to Monte Carlo (see src/fit.py). */
#define NP 9
#define H 169
#define MAXK 160
#define API __attribute__((visibility("default")))
typedef float f32;
static f32 E[H*H], W[H*H], WE[H*H]; static f32 CB[H], ER[H]; 
static int n, m, F, mode, npay, K, single, playersLeft, lastFree;
static double stk[NP], ante[NP], dpaid[NP], put[NP];  // start stack, matched ante, dead ante (big-blind ante), blind or bet already in
 static int act[NP], flat[NP];
static double pay[1200], tnode[MAXK], twt[MAXK], G[MAXK][NP+1];
static f32 fprior[H]; static int hasF; static f32 prior[NP][H]; static int hasPrior[NP];
static f32 S[NP][H], C[NP][NP][H], O[NP][NP][NP][H];           // average strategies (after solve)
static f32 sS[NP][H], sC[NP][NP][H], sO[NP][NP][NP][H];        // current strategies
static f32 rS[NP][2][H], rC[NP][NP][2][H], rO[NP][NP][NP][2][H];
static double gain[NP], rootU[NP]; static f32 evS[2][H], evC[NP][2][H], evO[NP][NP][2][H];
static double Ufold[NP], Uoverride[NP], Ust[NP][NP], Uhu[NP][NP][2][NP], Uf[NP][2][NP], U3[NP][NP][NP][6][NP], U3f[NP][NP][6][NP];
static double posted[NP];

static inline double ex_(double x){ // exp for x<=0
  if(x<-700) return 0; double k=x*1.4426950408889634; int i=(int)(k-0.5); double r=x-i*0.6931471805599453;
  double y=1+r*(1+r*(1./2+r*(1./6+r*(1./24+r*(1./120+r*(1./720+r*(1./5040+r*(1./40320+r/362880))))))));
  union{double d;unsigned long long u;}z; z.u=(unsigned long long)(1023+i)<<52; return y*z.d; }

/* value of every player given final stacks x. Players who bust now share the places just below the survivors, larger starting stack higher
   (equal stacks split). */
static void util(const double*x,double*out){
  if(mode==0){ for(int p=0;p<n;p++) out[p]=x[p]; return; }
  int al[NP],a=0; for(int p=0;p<n;p++){ if(x[p]>1e-9) al[a++]=p; else out[p]=0; }
  int left=mode==1?n:playersLeft, busted=n-a;
  for(int p=0;p<n;p++) if(x[p]<=1e-9){ int hi=0,eq=0; for(int q=0;q<n;q++) if(x[q]<=1e-9){ if(stk[q]>stk[p]+1e-9)hi++; else if(stk[q]>stk[p]-1e-9)eq++; }
    double s=0; for(int k=0;k<eq;k++){ int pl=left-busted+hi+k; if(pl<npay)s+=pay[pl]; } out[p]=s/eq; }
  if(mode==1){
    static double pr[1<<NP]; double T=0; for(int i=0;i<a;i++){T+=x[al[i]];out[al[i]]=0;}
    static double sm[1<<NP]; int full=1<<a; for(int s=0;s<full;s++)pr[s]=0; pr[0]=1; sm[0]=0;
    for(int s=0;s<full-1;s++){ int c=__builtin_popcount(s); if(s){int b=__builtin_ctz(s);sm[s]=sm[s&(s-1)]+x[al[b]];} if(c>=npay)continue; double q=pr[s]; if(q==0)continue;
      double rem=T-sm[s]; for(int i=0;i<a;i++) if(!(s>>i&1)){ double z=q*x[al[i]]/rem; pr[s|1<<i]+=z; out[al[i]]+=z*pay[c]; } }
    return; }
  for(int i=0;i<a;i++) out[al[i]]=0;
  for(int k=0;k<K;k++){ double q[NP]; for(int i=0;i<a;i++) q[i]=ex_(-x[al[i]]*tnode[k]);      // q = P(not yet finished)
    for(int i=0;i<a;i++){ double d=x[al[i]]*q[i]*twt[k]; if(d<1e-13)continue; double c[NP+1]; int l=1; c[0]=1;
      for(int j=0;j<a;j++) if(j!=i){ double z=1-q[j]; c[l]=c[l-1]*z; for(int u=l-1;u>0;u--) c[u]=c[u]*q[j]+c[u-1]*z; c[0]*=q[j]; l++; }
      double v=0; for(int u=0;u<l;u++) v+=c[u]*G[k][u]; out[al[i]]+=d*v; } } }

/* Chips after a showdown between ord[0..c-1] (best hand first). bet[p] = chips each player has in beyond antes. Side pots by layers;
   a big-blind ante is dead money in the main pot; an unmatched layer returns to its owner. */
static void settle(const int*ord,int c,const double*bet,double*x){
  double t[NP],pool=0; for(int p=0;p<n;p++){ t[p]=ante[p]+bet[p]; x[p]=stk[p]-dpaid[p]-t[p]; pool+=dpaid[p]; }
  int last=ord[0]; double lv=0;
  for(;;){ double nx=1e300; for(int i=0;i<c;i++) if(t[ord[i]]>lv+1e-12&&t[ord[i]]<nx) nx=t[ord[i]]; if(nx>1e299)break;
    double s=pool; pool=0; for(int p=0;p<n;p++){ double v=(t[p]<nx?t[p]:nx)-lv; if(v>0)s+=v; }
    for(int i=0;i<c;i++) if(t[ord[i]]>lv+1e-12){ x[ord[i]]+=s; last=ord[i]; break; } lv=nx; }
  double s=pool; for(int p=0;p<n;p++) if(t[p]>lv) s+=t[p]-lv; x[last]+=s; }
static inline double mn(double a,double b){return a<b?a:b;} static inline double mx(double a,double b){return a>b?a:b;}
static double avail(int p){ return stk[p]-ante[p]-dpaid[p]; }
static void term(const int*ord,int c,const double*bet,double*out){ double x[NP]; settle(ord,c,bet,x); util(x,out); }

static f32 dP[NP][H], dS[NP][H],nS[NP][H], dC[NP][NP][H],nC[NP][NP][H], dO[NP][NP][NP][H],nO[NP][NP][NP][H];
static void nd(const f32*r,int a,f32*restrict d,f32*restrict nu){ // d = combos of the range compatible with h, nu = equity-weighted
  f32 t[H]; for(int h=0;h<H;h++){d[h]=0;t[h]=0;}
  for(int v=0;v<H;v++){ f32 x=r[v]; if(hasPrior[a]) x*=prior[a][v]; if(x<1e-5f)continue; const f32*w=W+v*H,*e=WE+v*H; for(int h=0;h<H;h++){ d[h]+=x*w[h]; t[h]+=x*e[h]; } }
  for(int h=0;h<H;h++){ nu[h]=(d[h]-t[h])*CB[h]; d[h]*=CB[h]; } } // CB = 1/combos

#define P3(eij,eik,ejk) \
  f32 a_=eij-.5f,b_=eik-.5f,c_=ejk-.5f; \
  f32 p1=.33333f+.3935f*(a_+b_)+.7227f*a_*b_-.3465f*(a_-b_)*(a_-b_), p2=.33333f+.3935f*(c_-a_)-.7227f*a_*c_-.3465f*(a_+c_)*(a_+c_), p3=.33333f-.3935f*(b_+c_)+.7227f*b_*c_-.3465f*(b_-c_)*(b_-c_); \
  p1=p1<.005f?.005f:p1; p2=p2<.005f?.005f:p2; p3=p3<.005f?.005f:p3; f32 z_=1/(p1+p2+p3); p1*=z_;p2*=z_;p3*=z_; \
  f32 s1=.5f+1.69f*c_+.475f*(a_-b_), s2=.5f+1.69f*b_+.475f*(-a_-c_), s3=.5f+1.69f*a_+.475f*(c_-b_); \
  s1=s1<.02f?.02f:s1>.98f?.98f:s1; s2=s2<.02f?.02f:s2>.98f?.98f:s2; s3=s3<.02f?.02f:s3>.98f?.98f:s3;
/* s1 = P(j ahead of k | i wins), s2 = P(i ahead of k | j wins), s3 = P(i ahead of j | k wins) */
#define V3(U,p) (p1*(s1*(f32)U[0][p]+(1-s1)*(f32)U[1][p])+p2*(s2*(f32)U[2][p]+(1-s2)*(f32)U[3][p])+p3*(s3*(f32)U[4][p]+(1-s3)*(f32)U[5][p]))

static void terminals(void){
  double b[NP]; for(int p=0;p<n;p++) posted[p]=mn(put[p],avail(p));
  int PM[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
  if(!single){ int L=act[m-1],o[2]; for(int p=0;p<n;p++)b[p]=posted[p];
    if(F<0){o[0]=L;term(o,1,b,Ufold);} else if(!lastFree){o[0]=F;term(o,1,b,Ufold);}
    else { double u[NP],v[NP]; o[0]=L;o[1]=F;term(o,2,b,u);o[0]=F;o[1]=L;term(o,2,b,v); for(int p=0;p<n;p++)Ufold[p]=(u[p]+v[p])/2; } }
  else for(int p=0;p<n;p++)Ufold[p]=Uoverride[p];
  int im=single?1:m; 
  for(int i=0;i<im;i++){ int a=act[i],o[3]; for(int p=0;p<n;p++)b[p]=posted[p]; b[a]=avail(a);
    if(F<0){o[0]=a;term(o,1,b,Ust[i]);} else {o[0]=a;o[1]=F;term(o,2,b,Uf[i][0]);o[0]=F;o[1]=a;term(o,2,b,Uf[i][1]);}
    for(int j=i+1;j<m;j++){ int c=act[j]; b[c]= flat[c]?mn(avail(c),mx(b[a],posted[c])):avail(c);
      if(F<0){ o[0]=a;o[1]=c;term(o,2,b,Uhu[i][j][0]);o[0]=c;o[1]=a;term(o,2,b,Uhu[i][j][1]);
        for(int k=j+1;k<m;k++){ int d=act[k]; b[d]= flat[d]?mn(avail(d),mx(mx(b[a],b[c]),posted[d])):avail(d); int q[3]={a,c,d};
          for(int z=0;z<6;z++){ for(int y=0;y<3;y++)o[y]=q[PM[z][y]]; term(o,3,b,U3[i][j][k][z]); } b[d]=posted[d]; } }
      else { int q[3]={a,c,F}; for(int z=0;z<6;z++){ for(int y=0;y<3;y++)o[y]=q[PM[z][y]]; term(o,3,b,U3f[i][j][z]); } }
      b[c]=posted[c]; } } }

static double PC[NP][NP],PO[NP][NP][NP],eC[NP][NP],eOi[NP][NP][NP],eOj[NP][NP][NP],eF[NP],eFj[NP][NP]; // averages used for players without a hand in the branch
static double VO[NP][NP][NP+1][NP],VF[NP][NP+1][NP],T[NP+1][NP],rch[NP+1];
static void scal(int i,int im){ // averages for first shover i
  f32 inv; (void)inv; 
  { double x=0,y=0; for(int h=0;h<H;h++){ double w=(hasPrior[i]?prior[i][h]:1)*sS[i][h]/CB[h]; x+=w*ER[h]; y+=w; } eF[i]=y>0?x/y:.5; }
  for(int j=i+1;j<m;j++){ double a=0,b=0,e=0,f=0,g=0; for(int h=0;h<H;h++){ double w=(hasPrior[j]?prior[j][h]:1)/CB[h],c=w*sC[i][j][h]; a+=c*dS[i][h]; b+=w*dS[i][h]; e+=c*nS[i][h]; f+=c*ER[h]; g+=c; }
    PC[i][j]=b>0?a/b:0; eC[i][j]=a>1e-9?1-e/a:.5; eFj[i][j]=g>1e-9?f/g:.5;
    if(F<0) for(int k=j+1;k<m;k++){ double a=0,b=0,e=0,g=0; for(int h=0;h<H;h++){ double w=(hasPrior[k]?prior[k][h]:1)/CB[h],r=w*dS[i][h]*dC[i][j][h],c=r*sO[i][j][k][h]; b+=r;a+=c; e+=w*sO[i][j][k][h]*nS[i][h]*dC[i][j][h]; g+=w*sO[i][j][k][h]*dS[i][h]*nC[i][j][h]; }
      PO[i][j][k]=b>0?a/b:0; eOi[i][j][k]=a>1e-9?1-e/a:.5; eOj[i][j][k]=a>1e-9?1-g/a:.5; } } }
static void values(int i){ // backward scalar values after i shoves
  double st[NP]; if(F<0)for(int p=0;p<n;p++)st[p]=Ust[i][p]; else for(int p=0;p<n;p++)st[p]=eF[i]*Uf[i][0][p]+(1-eF[i])*Uf[i][1][p];
  for(int p=0;p<n;p++)VF[i][m][p]=st[p];
  for(int j=m-1;j>i;j--){ double r[NP];
    if(F<0){ for(int p=0;p<n;p++)VO[i][j][m][p]=eC[i][j]*Uhu[i][j][0][p]+(1-eC[i][j])*Uhu[i][j][1][p];
      for(int k=m-1;k>j;k--){ P3((f32)eC[i][j],(f32)eOi[i][j][k],(f32)eOj[i][j][k]); double q=PO[i][j][k]; for(int p=0;p<n;p++)VO[i][j][k][p]=q*V3(U3[i][j][k],p)+(1-q)*VO[i][j][k+1][p]; }
      for(int p=0;p<n;p++)r[p]=VO[i][j][j+1][p]; }
    else { P3((f32)eC[i][j],(f32)eF[i],(f32)eFj[i][j]); for(int p=0;p<n;p++)r[p]=V3(U3f[i][j],p); }
    for(int p=0;p<n;p++)VF[i][j][p]=PC[i][j]*r[p]+(1-PC[i][j])*VF[i][j+1][p]; } }

/* regret matching+ on two actions; avg gets linearly weighted average */
static void upd(f32*s,f32*avg,f32 (*r)[H],const f32*push,f32 fold,const f32*reach,f32 scale,f32 tw){
  for(int h=0;h<H;h++){ f32 d=(push[h]-fold)*reach[h]*scale,x=s[h]; f32 a=r[0][h]+d*(1-x),b=r[1][h]-d*x; a=a>0?a:0; b=b>0?b:0; r[0][h]=a;r[1][h]=b; f32 z=a+b; x=z>1e-12f?a/z:x; s[h]=x; avg[h]+=tw*x; } }
static void acc(int a,int p,const f32*s,const f32*push,f32 fold,const f32*reach,double scale){
  double g=0; for(int h=0;h<H;h++){ double d=push[h]-fold,w=(hasPrior[a]?prior[a][h]:1)/CB[h]; g+=w*reach[h]*(d>0?d*(1-s[h]):-d*s[h]); } gain[p]+=g*scale; }

static void pass(int im,int up,f32 tw){
  f32 ev[H]; static f32 one[H]; for(int h=0;h<H;h++)one[h]=1;
  if(!up)for(int p=0;p<n;p++)gain[p]=0;
  double wt[NP]; for(int a=0;a<m;a++){double s=0;for(int h=0;h<H;h++)s+=(hasPrior[a]?prior[a][h]:1)/CB[h]; wt[a]=s;}
  double reachF=1; double rf[NP]; for(int i=0;i<im;i++){ rf[i]=reachF; double x=0; for(int h=0;h<H;h++)x+=(hasPrior[i]?prior[i][h]:1)/CB[h]*sS[i][h]; reachF*=1-x/wt[i]; }
  for(int i=0;i<im;i++){ scal(i,im); values(i);
    if(F<0) for(int j=i+1;j<m-1;j++){ double none=1; for(int k=j+1;k<m;k++){ int pk=act[k];
      const f32*di=dS[i],*ni=nS[i],*dc=dC[i][j],*nc=nC[i][j]; f32 eij=(f32)eC[i][j]; double (*U)[NP]=U3[i][j][k]; f32 rr[H];
      for(int h=0;h<H;h++){ f32 eki=di[h]>1e-6f?ni[h]/di[h]:.5f, ekj=dc[h]>1e-6f?nc[h]/dc[h]:.5f; P3(eij,(1-eki),(1-ekj)); ev[h]=V3(U,pk); rr[h]=di[h]/dP[i][h]*dc[h]/dP[j][h]; }
      f32 fo=(f32)VO[i][j][k+1][pk];
      if(up)upd(sO[i][j][k],O[i][j][k],rO[i][j][k],ev,fo,rr,1,tw); else { double nb=1; for(int q=i+1;q<j;q++)nb*=1-PC[i][q]; acc(k,pk,sO[i][j][k],ev,fo,rr,rf[i]*nb*none/wt[k]); if(i==0){for(int h=0;h<H;h++){evO[j][k][0][h]=ev[h];evO[j][k][1][h]=fo;}} }
      none*=1-PO[i][j][k]; if(up)nd(sO[i][j][k],k,dO[i][j][k],nO[i][j][k]); } }
    if(up){ scal(i,im); values(i); }
    double nb=1; for(int j=i+1;j<m;j++){ int pj=act[j]; f32 rr[H]; const f32*di=dS[i],*ni=nS[i]; f32 q[H]; for(int h=0;h<H;h++){q[h]=1;ev[h]=0;rr[h]=di[h]/dP[i][h];}
      if(F<0){ for(int k=j+1;k<m;k++){ const f32*d=dO[i][j][k],*nn=nO[i][j][k],*dp=dP[k]; f32 eik=(f32)eOi[i][j][k]; double (*U)[NP]=U3[i][j][k];
          for(int h=0;h<H;h++){ f32 o=d[h]/dp[h], eji=di[h]>1e-6f?ni[h]/di[h]:.5f, ejk=d[h]>1e-6f?nn[h]/d[h]:.5f; P3((1-eji),eik,ejk); ev[h]+=q[h]*o*V3(U,pj); q[h]*=1-o; } }
        f32 a=(f32)Uhu[i][j][1][pj],b=(f32)Uhu[i][j][0][pj]; for(int h=0;h<H;h++){ f32 e=di[h]>1e-6f?ni[h]/di[h]:.5f; ev[h]+=q[h]*(e*a+(1-e)*b); } }
      else { double (*U)[NP]=U3f[i][j]; f32 eif=(f32)eF[i]; for(int h=0;h<H;h++){ f32 e=di[h]>1e-6f?ni[h]/di[h]:.5f; P3((1-e),eif,ER[h]); ev[h]=V3(U,pj); } }
      f32 fo=(f32)VF[i][j+1][pj];
      if(up)upd(sC[i][j],C[i][j],rC[i][j],ev,fo,rr,1,tw); else { acc(j,pj,sC[i][j],ev,fo,rr,rf[i]*nb/wt[j]); if(i==0)for(int h=0;h<H;h++){evC[j][0][h]=ev[h];evC[j][1][h]=fo;} }
      nb*=1-PC[i][j]; if(up)nd(sC[i][j],j,dC[i][j],nC[i][j]); }
    if(up){ scal(i,im); values(i); } }
  for(int p=0;p<n;p++)T[im][p]=Ufold[p];
  for(int i=im-1;i>=0;i--){ int pi=act[i]; f32 q[H]; for(int h=0;h<H;h++){q[h]=1;ev[h]=0;}
    for(int j=i+1;j<m;j++){ const f32*d=dC[i][j],*nn=nC[i][j],*dp=dP[j]; f32 e[H],in[H],q2[H]; for(int h=0;h<H;h++){e[h]=d[h]>1e-6f?nn[h]/d[h]:.5f;in[h]=0;q2[h]=1;}
      if(F<0){ for(int k=j+1;k<m;k++){ const f32*d3=dO[i][j][k],*n3=nO[i][j][k],*dq=dP[k]; f32 ejk=(f32)eOj[i][j][k]; double (*U)[NP]=U3[i][j][k];
          for(int h=0;h<H;h++){ f32 o=d3[h]/dq[h], eik=d3[h]>1e-6f?n3[h]/d3[h]:.5f; P3(e[h],eik,ejk); in[h]+=q2[h]*o*V3(U,pi); q2[h]*=1-o; } }
        f32 a=(f32)Uhu[i][j][0][pi],b=(f32)Uhu[i][j][1][pi]; for(int h=0;h<H;h++) in[h]+=q2[h]*(e[h]*a+(1-e[h])*b); }
      else { double (*U)[NP]=U3f[i][j]; f32 ejf=(f32)eFj[i][j]; for(int h=0;h<H;h++){ P3(e[h],ER[h],ejf); in[h]=V3(U,pi); } }
      for(int h=0;h<H;h++){ f32 c=d[h]/dp[h]; ev[h]+=q[h]*c*in[h]; q[h]*=1-c; } }
    if(F<0){ f32 u=(f32)Ust[i][pi]; for(int h=0;h<H;h++)ev[h]+=q[h]*u; } else { f32 a=(f32)Uf[i][0][pi],b=(f32)Uf[i][1][pi]; for(int h=0;h<H;h++)ev[h]+=q[h]*(ER[h]*a+(1-ER[h])*b); }
    f32 fo=(f32)T[i+1][pi]; int free_=(i==m-1&&(F<0||lastFree));
    if(free_){ for(int p=0;p<n;p++)T[i][p]=Ufold[p]; if(up)for(int h=0;h<H;h++){sS[i][h]=1;S[i][h]+=tw;} }
    else { if(up)upd(sS[i],S[i],rS[i],ev,fo,one,1,tw); else acc(i,pi,sS[i],ev,fo,one,rf[i]/wt[i]);
      double x=0; for(int h=0;h<H;h++)x+=(hasPrior[i]?prior[i][h]:1)/CB[h]*sS[i][h]; x/=wt[i]; for(int p=0;p<n;p++)T[i][p]=x*VF[i][i+1][p]+(1-x)*T[i+1][p]; }
    if(i==0)for(int h=0;h<H;h++){evS[0][h]=ev[h];evS[1][h]=fo;}
    if(up)nd(sS[i],i,dS[i],nS[i]); }
  for(int p=0;p<n;p++)rootU[p]=T[0][p]; }
static void allnd(int im){ for(int i=0;i<im;i++){ nd(sS[i],i,dS[i],nS[i]); for(int j=i+1;j<m;j++){ nd(sC[i][j],j,dC[i][j],nC[i][j]); if(F<0)for(int k=j+1;k<m;k++)nd(sO[i][j][k],k,dO[i][j][k],nO[i][j][k]); } } }
#define EACH(X) for(int i=0;i<im;i++){ {f32*s=sS[i],*A=S[i];f32(*r)[H]=rS[i];int lv=0;X} for(int j=i+1;j<m;j++){ {f32*s=sC[i][j],*A=C[i][j];f32(*r)[H]=rC[i][j];int lv=1;X} if(F<0)for(int k=j+1;k<m;k++){f32*s=sO[i][j][k],*A=O[i][j][k];f32(*r)[H]=rO[i][j][k];int lv=2;X} } }
/* returns the largest single-seat best-response gain (utility units); stops once it is below eps */
API double solve(int iters,double eps){
  int im=single?1:(F<0?m-1:m); double worst=1e9; terminals();
  static f32 one[H],junk[H]; for(int h=0;h<H;h++)one[h]=1; for(int a=0;a<m;a++) nd(one,a,dP[a],junk);
  EACH( for(int h=0;h<H;h++){ s[h]=lv==0?.3f:lv==1?.15f:.06f; A[h]=0; r[0][h]=r[1][h]=0; } )
  { double a[H],b[H]; for(int h=0;h<H;h++){a[h]=b[h]=0; for(int v=0;v<H;v++){ f32 x=hasF?fprior[v]:1; a[h]+=x*W[h*H+v]; b[h]+=x*WE[h*H+v]; } ER[h]=a[h]>0?b[h]/a[h]:.5; } }
  allnd(im); double sum=0;
  for(int t=1;t<=iters;t++){ pass(im,1,(f32)t); sum+=t;
    if(t==iters||(t>=30&&t%20==0)){ // test the average strategy as a whole; swap it in, measure, swap back unless finished
      f32 z=(f32)(1/sum); EACH( (void)lv;(void)r; for(int h=0;h<H;h++){ f32 x=A[h]*z; A[h]=s[h]; s[h]=x<.015f?0:x>.985f?1:x; } )
      // A now holds the current strategy; the exact sum is rebuilt from the cleaned average, an error of at most 1.5% a hand
      allnd(im); pass(im,0,0); worst=0; for(int p=0;p<n;p++)if(gain[p]>worst)worst=gain[p];
      if(worst<=eps||t==iters){ EACH( (void)lv;(void)r; for(int h=0;h<H;h++)A[h]=s[h]; ) return worst; }
      EACH( (void)lv;(void)r; for(int h=0;h<H;h++){ f32 x=s[h]; s[h]=A[h]; A[h]=x*(f32)sum; } ) allnd(im); } }
  return worst; }

/* A showdown with up to six all-in hands: c contestants with ranges prior[], contestant 0 is the hero. For every hero class returns the expected
   utility (evC[0][0]) from sampled opponents and boards. */
#include "ev7.inc"
static unsigned long long RS=0x9E3779B97F4A7C15ull; static inline unsigned rnd(unsigned k){RS^=RS<<13;RS^=RS>>7;RS^=RS<<17;return (unsigned)(((RS*2685821657736338717ull>>32)*k)>>32);}
static double UP[729][NP]; static char UPok[729]; static double betM[NP]; static int con[6]; static double mcW[H],mcV[H];
API int multi(int c,int samples){
  ev_init(); RS=0x9E3779B97F4A7C15ull; for(int i=0;i<729;i++)UPok[i]=0; for(int h=0;h<H;h++)mcW[h]=mcV[h]=0;
  static f32 cum[6][1326]; static unsigned char h1[1326],h2[1326],kl[1326]; int q=0; for(int x=0;x<52;x++)for(int y=x+1;y<52;y++){h1[q]=x;h2[q]=y;kl[q++]=cls7(x,y);}
  for(int i=1;i<c;i++){ double s=0; for(int k=0;k<1326;k++){s+=hasPrior[i]?prior[i][kl[k]]:1;cum[i][k]=s;} if(s<=0)return 0; for(int k=0;k<1326;k++)cum[i][k]/=s; cum[i][1325]=1; }
  int done=0; for(int tr=0;tr<samples*20&&done<samples;tr++){ unsigned long long M=0; int cs[7]; int hn[6],ok=1;
    for(int i=1;i<c&&ok;i++){ f32 u=rnd(1<<24)/16777216.f; int lo=0,hi=1325; while(lo<hi){int md=(lo+hi)>>1; if(cum[i][md]<=u)lo=md+1; else hi=md;} unsigned long long b=1ull<<h1[lo]|1ull<<h2[lo]; if(M&b)ok=0; M|=b; hn[i]=lo; } if(!ok)continue;
    for(int k=0;k<5;){int z=rnd(52); if(!(M>>z&1)){M|=1ull<<z;cs[k++]=z;}} done++;
    unsigned v[6]; for(int i=1;i<c;i++){cs[5]=h1[hn[i]];cs[6]=h2[hn[i]];v[i]=ev7(cs);}
    for(int g=0;g<340;g++){ int x=rnd(52),y=rnd(52); if(x==y||M>>x&1||M>>y&1)continue; cs[5]=x;cs[6]=y; v[0]=ev7(cs); int cl=cls7(x,y);
      int o[6]; for(int i=0;i<c;i++){int k=i; unsigned tie=rnd(2); while(k>0&&(v[o[k-1]]<v[i]||(v[o[k-1]]==v[i]&&tie))){o[k]=o[k-1];k--;} o[k]=i;}
      int id=0; for(int i=0,mul=1;i<c-1;i++){int r=o[i]; for(int k=0;k<i;k++)if(o[k]<o[i])r--; id+=r*mul; mul*=c-i;}
      if(!UPok[id]){int z[6];for(int i=0;i<c;i++)z[i]=con[o[i]];term(z,c,betM,UP[id]);UPok[id]=1;}
      mcW[cl]++; mcV[cl]+=UP[id][con[0]]; } }
  for(int h=0;h<H;h++)evC[0][0][h]=mcW[h]>0?mcV[h]/mcW[h]:-1e9; return done; }

API void setup(void){ // E must be filled
  for(int i=0;i<H;i++){int r=i/13,c=i%13; CB[i]=1.f/(r==c?6:r<c?4:12);}
  // combos of j compatible with one combo set of i, by direct count
  static unsigned char a[H][12],b[H][12]; static int k[H]; for(int i=0;i<H;i++)k[i]=0; for(int x=0;x<52;x++)for(int y=x+1;y<52;y++){int c=cls7(x,y);a[c][k[c]]=x;b[c][k[c]++]=y;}
  for(int i=0;i<H;i++)for(int j=0;j<H;j++){int c=0;for(int p=0;p<k[i];p++)for(int q=0;q<k[j];q++)c+=a[i][p]!=a[j][q]&&a[i][p]!=b[j][q]&&b[i][p]!=a[j][q]&&b[i][p]!=b[j][q]; W[i*H+j]=c; WE[i*H+j]=c*E[i*H+j];}
  for(int h=0;h<H;h++){double s=0,t=0;for(int v=0;v<H;v++){s+=W[h*H+v];t+=WE[h*H+v];}ER[h]=t/s;} }
/* accessors for JS */
static double xin[NP],xout[NP]; static int prm[16];
API void* ptr(int k){ switch(k){case 0:return E;case 1:return stk;case 2:return ante;case 3:return dpaid;case 4:return put;case 5:return act;case 6:return flat;case 7:return pay;case 8:return tnode;case 9:return twt;case 10:return G;
  case 11:return prior;case 12:return hasPrior;case 13:return S;case 14:return C;case 15:return O;case 16:return gain;case 17:return rootU;case 18:return evS;case 19:return evC;case 20:return evO;case 21:return Uoverride;case 22:return xin;case 23:return xout;case 24:return prm;case 25:return betM;case 26:return con;case 27:return PC;case 28:return fprior;} return 0; }
API void cfg(void){ n=prm[0];m=prm[1];F=prm[2];mode=prm[3];npay=prm[4];K=prm[5];single=prm[6];playersLeft=prm[7];lastFree=prm[8];hasF=prm[9]; }
API void utility(void){ util(xin,xout); }
API void setl(int c){ settle(con,c,betM,xout); }
