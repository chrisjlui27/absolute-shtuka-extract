#include <m4ri/m4ri.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
// usage: rk rows.txt ncols [extra.txt ...]  -> rank of rows, then rank after appending each extra file's rows cumulatively
static int count_lines(const char*f){FILE*F=fopen(f,"r");int c,n=0;while((c=fgetc(F))!=EOF)if(c=='\n')n++;fclose(F);return n;}
static void load(mzd_t*A,int r0,const char*f){FILE*F=fopen(f,"r");char*line=NULL;size_t cap=0;int r=r0;
 while(getline(&line,&cap,F)>0){char*p=line;char*e;while(1){long v=strtol(p,&e,10);if(e==p)break;mzd_write_bit(A,r,v,1);p=e;}r++;}fclose(F);free(line);}
int main(int argc,char**argv){int nc=atoi(argv[2]);int nr=count_lines(argv[1]);int tot=nr;
 for(int i=3;i<argc;i++)tot+=count_lines(argv[i]);
 mzd_t*A=mzd_init(tot,nc);load(A,0,argv[1]);
 mzd_t*B=mzd_submatrix(NULL,A,0,0,nr,nc);
 rci_t r=mzd_echelonize_m4ri(B,1,0);printf("rank gens %d codim %d\n",r,nc-r);fflush(stdout);
 // reduce extras against echelon form B (full reduced)
 int row=nr;
 for(int i=3;i<argc;i++){int k=count_lines(argv[i]);load(A,row,argv[i]);
   mzd_t*C=mzd_init(r+k,nc);for(int a=0;a<r;a++)mzd_copy_row(C,a,B,a);for(int a=0;a<k;a++)mzd_copy_row(C,r+a,A,row+a);
   rci_t r2=mzd_echelonize_m4ri(C,1,0);printf("%s: rank %d (+%d)\n",argv[i],r2,r2-r);fflush(stdout);mzd_free(C);row+=k;}
 return 0;}
