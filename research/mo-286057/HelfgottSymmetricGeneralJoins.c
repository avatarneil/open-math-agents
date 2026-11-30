/* Exhaustive companion to HelfgottSymmetricGeneralJoins.py.
   For N = 2m labels, H = {(2i,2i+1)}, and all set partitions P, Q without
   singleton blocks (up to Stab(H)), check
     exists h in Stab(H) with P^h v Q connected  <=>  l_H(P) + l_H(Q) <= m+1.
   Also counts the jointly connected but disconnected states, those where no
   single H-transposition (flip) merges, and those where neither a flip nor a
   single exchange of two H-pairs merges.
   Usage: cc -O2 -o sgj HelfgottSymmetricGeneralJoins.c && ./sgj 10      */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 12
int N,M;
int nparts=0; unsigned char (*parts)[MAXN];
int rgs[MAXN];
void gen(int i,int k){ // restricted growth, then filter no singletons
  if(i==N){int cnt[MAXN]={0};for(int j=0;j<N;j++)cnt[rgs[j]]++;for(int b=0;b<k;b++)if(cnt[b]<2)return;
    for(int j=0;j<N;j++)parts[nparts][j]=rgs[j];nparts++;return;}
  for(int b=0;b<=k&&b<MAXN;b++){rgs[i]=b;gen(i+1,b==k?k+1:k);}
}
int nst; unsigned char (*stab)[MAXN];
void genstab(){ int perm[6],used[6]; nst=0;
  // iterate permutations of M via Heap-free recursion
  int idx[6]; for(int i=0;i<M;i++)idx[i]=i;
  // generate all permutations lexicographically
  int c=1; for(int i=2;i<=M;i++)c*=i; stab=malloc((size_t)c*(1<<M)*MAXN);
  int p[6]; for(int i=0;i<M;i++)p[i]=i;
  while(1){
    for(int fl=0;fl<(1<<M);fl++){ for(int i=0;i<M;i++){int a=2*p[i],b=2*p[i]+1; if(fl>>i&1){int t=a;a=b;b=t;} stab[nst][2*i]=a;stab[nst][2*i+1]=b;} nst++;}
    int i=M-2; while(i>=0&&p[i]>p[i+1])i--; if(i<0)break; int j=M-1; while(p[j]<p[i])j--; int t=p[i];p[i]=p[j];p[j]=t;
    for(int a=i+1,b=M-1;a<b;a++,b--){t=p[a];p[a]=p[b];p[b]=t;}
  }
}
static int par[2*MAXN+2];
static int fd(int x){while(par[x]!=x){par[x]=par[par[x]];x=par[x];}return x;}
// components of P v Q (labels), P given as label->block, Q likewise; optional H
int ncomp(const unsigned char*P,const unsigned char*Q,int useH){
  // vertices: P-blocks 0..N-1, Q-blocks N..2N-1
  for(int i=0;i<2*N;i++)par[i]=i;
  int usedv[2*MAXN]={0};
  for(int x=0;x<N;x++){usedv[P[x]]=1;usedv[N+Q[x]]=1;int a=fd(P[x]),b=fd(N+Q[x]);if(a!=b)par[a]=b;}
  if(useH) for(int i=0;i<M;i++){int a=fd(P[2*i]),b=fd(P[2*i+1]);if(a!=b)par[a]=b;}
  int c=0; for(int i=0;i<2*N;i++) if(usedv[i]&&fd(i)==i)c++; return c;
}
void act(const unsigned char*P,const unsigned char*h,unsigned char*out){ // out[h[x]]=P[x]
  for(int x=0;x<N;x++)out[h[x]]=P[x];
}
void canonrgs(unsigned char*a){int map[MAXN];memset(map,-1,sizeof map);int k=0;for(int i=0;i<N;i++){if(map[a[i]]<0)map[a[i]]=k++;a[i]=map[a[i]];}}
int cmp(const unsigned char*a,const unsigned char*b){return memcmp(a,b,N);}
int main(int argc,char**argv){N=atoi(argv[1]);M=N/2; parts=malloc(200000*MAXN); gen(0,0); genstab();
  fprintf(stderr,"parts %d stab %d\n",nparts,nst);
  // Q orbit reps: canonical = min over stab
  int nq=0; unsigned char (*qr)[MAXN]=malloc(nparts*MAXN);
  // use hash-ish: compute canonical for each part, keep if equals itself
  for(int i=0;i<nparts;i++){unsigned char best[MAXN],t[MAXN];memcpy(best,parts[i],N);
    for(int s=0;s<nst;s++){act(parts[i],stab[s],t);canonrgs(t);if(cmp(t,best)<0)memcpy(best,t,N);}
    if(cmp(best,parts[i])==0){memcpy(qr[nq++],parts[i],N);}
  }
  fprintf(stderr,"orbits %d\n",nq);
  long joint=0,fail=0,states=0,stuckflip=0,stuckall=0;
  for(int a=0;a<nq;a++)for(int b=0;b<nq;b++){
    unsigned char *P=qr[a],*Q=qr[b],t[MAXN]; int anyjoint=0,anyconn=0; int crit = ncomp(P,P,1)+ncomp(Q,Q,1) <= M+1;
    for(int s=0;s<nst;s++){act(P,stab[s],t);
      if(ncomp(t,Q,1)==1){anyjoint=1; int c0=ncomp(t,Q,0); if(c0==1)anyconn=1; else {
        states++;
        // local flips
        int ok=0; unsigned char u2[MAXN];
        for(int i=0;i<M&&!ok;i++){memcpy(u2,t,N);u2[2*i]=t[2*i+1];u2[2*i+1]=t[2*i];if(ncomp(u2,Q,0)<c0)ok=1;}
        if(!ok){stuckflip++;
          for(int i=0;i<M&&!ok;i++)for(int j=i+1;j<M&&!ok;j++)for(int o=0;o<2&&!ok;o++){memcpy(u2,t,N);
            u2[2*i]=t[2*j+o];u2[2*i+1]=t[2*j+1-o];u2[2*j+o]=t[2*i];u2[2*j+1-o]=t[2*i+1];
            if(ncomp(u2,Q,1)==1&&ncomp(u2,Q,0)<c0)ok=1;}
          if(!ok){stuckall++; if(stuckall<=3){printf("stuck P:");for(int x=0;x<N;x++)printf("%d",t[x]);printf(" Q:");for(int x=0;x<N;x++)printf("%d",Q[x]);printf("\n");}}
        }
      }}
    }
    if(crit!=anyconn){printf("CRITERION MISMATCH\n");return 1;}
    if(anyjoint){joint++; if(!anyconn){fail++; if(fail<=5){printf("FAIL P:");for(int x=0;x<N;x++)printf("%d",P[x]);printf(" Q:");for(int x=0;x<N;x++)printf("%d",Q[x]);printf("\n");}}}
  }
  printf("criterion exact on all %d x %d orbit pairs\n",nq,nq);printf("N=%d orbit pairs joint=%ld fail=%ld | disconnected joint states=%ld flipstuck=%ld stuck(flip+exchange)=%ld\n",N,joint,fail,states,stuckflip,stuckall);
}

