// HelfgottNextWidthRigidity.c: enumerate perfect matchings B on N points such that every component of R_i u B has width (R-edges) <= K for each anchor R_i. Usage: ./a.out N K nanchors outfile < anchors
#include <stdio.h>
#include <stdlib.h>
int N,K,na; int R[4][32]; int B[32]; FILE*out; long cnt=0;
// check component through edge (u,v) just added in anchor a
static int ok_anchor(int a,int u){
  // walk from u: u -B- v -R- ... until unknown B or back to u
  int x=u, nb=0;
  // forward direction: start by B-edge from u
  int y=u;
  while(1){ int z=B[y]; if(z<0) break; nb++; int w=R[a][z]; if(w==u){ return nb<=K; } y=w; if(nb>K) return 0;}
  // open path forward ended at y (B unknown). walk backward from u via R
  int y2=R[a][u]; int nb2=0;
  while(1){ int z=B[y2]; if(z<0) break; nb2++; y2=R[a][z]; if(nb+nb2>K) return 0;}
  return nb+nb2+1<=K;
}
static void rec(void){
  int u=-1; for(int i=0;i<N;i++) if(B[i]<0){u=i;break;}
  if(u<0){ unsigned char buf[32]; for(int i=0;i<N;i++) buf[i]=B[i]; fwrite(buf,1,N,out); cnt++; return; }
  for(int v=u+1;v<N;v++) if(B[v]<0){
    B[u]=v;B[v]=u; int ok=1;
    for(int a=0;a<na&&ok;a++) ok=ok_anchor(a,u);
    if(ok) rec();
    B[u]=-1;B[v]=-1;
  }
}
int main(int argc,char**argv){
  N=atoi(argv[1]);K=atoi(argv[2]);na=atoi(argv[3]); out=fopen(argv[4],"wb");
  for(int a=0;a<na;a++) for(int i=0;i<N;i++) if(scanf("%d",&R[a][i])!=1) return 1;
  for(int i=0;i<N;i++) B[i]=-1;
  rec(); fclose(out); fprintf(stderr,"%ld\n",cnt); return 0;
}
