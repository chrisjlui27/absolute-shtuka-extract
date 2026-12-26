#include <m4ri/m4ri.h>
#include <stdio.h>
#include <stdlib.h>
// usage: rk2 tan.txt ncols E.txt cand1.txt cand2.txt ...
// prints for each cand: rank of reduced cands, whether E in Tan+span(cand)
static int count_lines(const char*f){FILE*F=fopen(f,"r");int c,n=0;while((c=fgetc(F))!=EOF)if(c=='\n')n++;fclose(F);return n;}
static mzd_t* loadf(const char*f,int nc){int nr=count_lines(f);mzd_t*A=mzd_init(nr?nr:1,nc);FILE*F=fopen(f,"r");char*line=NULL;size_t cap=0;int r=0;
 while(getline(&line,&cap,F)>0){char*p=line;char*e;while(1){long v=strtol(p,&e,10);if(e==p)break;mzd_write_bit(A,r,v,1);p=e;}r++;}fclose(F);free(line);return A;}
int main(int argc,char**argv){int nc=atoi(argv[2]);
 mzd_t*B=loadf(argv[1],nc);rci_t r=mzd_echelonize_m4ri(B,1,0);fprintf(stderr,"tan rank %d\n",r);
 // pivots
 rci_t*piv=malloc(sizeof(rci_t)*r);int c=0;for(int i=0;i<r;i++){while(!mzd_read_bit(B,i,c))c++;piv[i]=c;}
 mzd_t*Br=mzd_submatrix(NULL,B,0,0,r,nc);
 mzd_t*E=loadf(argv[3],nc);
 for(int a=4;a<argc;a++){mzd_t*V=loadf(argv[a],nc);int k=V->nrows;
   mzd_t*W=mzd_init(k+1,nc);for(int i=0;i<k;i++)mzd_copy_row(W,i,V,i);mzd_copy_row(W,k,E,0);
   mzd_t*S=mzd_init(k+1,r);for(int i=0;i<k+1;i++)for(int j=0;j<r;j++)if(mzd_read_bit(W,i,piv[j]))mzd_write_bit(S,i,j,1);
   mzd_t*P=mzd_mul(NULL,S,Br,0);mzd_add(W,W,P);
   mzd_t*W1=mzd_submatrix(NULL,W,0,0,k,nc);rci_t r1=mzd_echelonize_m4ri(W1,0,0);
   rci_t r2=mzd_echelonize_m4ri(W,0,0);
   printf("%s: cand rows %d, reduced rank %d, E in span: %s\n",argv[a],k,r1,r2==r1?"YES":"no");fflush(stdout);
   mzd_free(V);mzd_free(W);mzd_free(S);mzd_free(P);mzd_free(W1);}
 return 0;}
