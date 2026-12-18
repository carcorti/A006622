/* A006622. Carlo Corti. C17/OpenMP, Linux, OpenSSL libcrypto.
 * Finite existence decisions on 16 x 17 binary matrices avoiding 3 x 4.
 * See the mathematical brief for the external bounds and completeness proof.
 * Use a private local working directory. Checkpoints are native, executable-bound.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <math.h>
#include <omp.h>
#include <openssl/evp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

enum { N=17, M=16, ALL=1<<N, WORDS=ALL/64, MAXSET=24310,
       ROOTS=773, JOBS=43247, TAILS=15, MAXP=5040, LANES=8 };
typedef uint32_t Mask;
typedef uint64_t U;
typedef unsigned char Byte;
typedef struct { Byte w[M]; } Profile;
typedef struct { int W,t,n; Profile h[TAILS]; } Root;
typedef struct { int id; Mask r[4]; } Job;
typedef struct {
    uint16_t pos[M]; /* child rank at parent depth d, pos[0] indexes tail */
    U seven,kept,nodes;
    uint32_t done;
} Cursor;
typedef struct {
    Byte exe[32],catalog[32];
    int trial,weight,stride,offset,sessions,found;
    Mask witness[M];
    U generation;
    Cursor c[JOBS];
} State;
static State state;
static Root root[ROOTS];
static Job job[JOBS];
static int nr,nj,profiles;
static int size[N+1];
static Mask dom[N+1][MAXSET];
static Byte bits[ALL];
static U *deny[ALL]; /* every forbidden quadruple on a common support */
static U zero[WORDS];
static int perm[128][MAXP][7],np[128];
static int shape[ROOTS];
static double start;
static Byte receipt[32];
static void die(const char *msg){
    fprintf(stderr,"ERROR %s\n",msg);
    exit(EXIT_FAILURE);
}
#define REQUIRE(x) do { if(!(x)) die(#x); } while(0)
static double clock_s(void){
    struct timespec ts;
    REQUIRE(clock_gettime(CLOCK_MONOTONIC,&ts)==0);
    return (double)ts.tv_sec+(double)ts.tv_nsec*1e-9;
}
static Mask low(int k){ return (1u<<k)-1u; }
static int pop(Mask x){return __builtin_popcount(x);}
static void bump(U *x){ REQUIRE(*x<UINT64_MAX); ++*x; }
static void digest(const void *p,size_t n,Byte out[32]){
    unsigned len;
    REQUIRE(EVP_Digest(p,n,out,&len,EVP_sha256(),NULL)==1 && len==32);
}
static void executable(Byte out[32]){
    FILE *f=fopen("/proc/self/exe","rb");
    EVP_MD_CTX *ctx=EVP_MD_CTX_new();
    REQUIRE(f && ctx && EVP_DigestInit_ex(ctx,EVP_sha256(),NULL)==1);
    Byte buf[8192]; size_t n; unsigned len;
    while((n=fread(buf,1,sizeof buf,f))) REQUIRE(EVP_DigestUpdate(ctx,buf,n)==1);
    REQUIRE(feof(f) && !ferror(f) && !fclose(f));
    REQUIRE(EVP_DigestFinal_ex(ctx,out,&len)==1 && len==32);
    EVP_MD_CTX_free(ctx);
}
static void tables(void){
    for(Mask x=0;x<ALL;x++){
        int k=pop(x);
        bits[x]=(Byte)k;
        REQUIRE(size[k]<MAXSET);
        dom[k][size[k]++]=x;
        deny[x]=zero;
        if(k<4 || k>7) continue;
        U *p=calloc(WORDS,sizeof(U));
        REQUIRE(p);
        deny[x]=p;
        if(k==4){
            Mask freebits=low(N)^x;
            for(Mask s=freebits;;s=(s-1)&freebits){
                Mask y=s|x;
                p[y/64]|=UINT64_C(1)<<(y%64);
                if(!s)break;
            }
        }else{
            for(Mask s=x;s;s&=s-1){
                const U *q=deny[x^(s&-s)];
                for(int l=0;l<WORDS;l++)p[l]|=q[l];
            }
        }
    }
}
static void addroot(int W,int t,const Profile *p){
    int i=0;
    while(i<nr && (root[i].W!=W || root[i].t!=t || memcmp(p->w,root[i].h[0].w,7)))i++;
    if(i==nr){
        REQUIRE(nr<ROOTS);
        root[i].W=W;root[i].t=t;nr++;
    }
    Root *g=root+i;
    for(int j=0;j<g->n;j++)if(!memcmp(p->w,g->h[j].w,M))return;
    REQUIRE(g->n<TAILS);
    g->h[g->n++]=*p;
}
static void generate(int W,Profile p,int d,int left,int hi){
    if(d==M){
        if(left)return;
        profiles++;
        for(int i=0;i<7;i++)for(int j=i+1;j<7;j++){
            Profile q=p;int n=2;
            q.w[0]=p.w[i];q.w[1]=p.w[j];
            for(int k=0;k<7;k++)if(k!=i&&k!=j)q.w[n++]=p.w[k];
            int sum=q.w[0]+q.w[1];
            if(sum<=23)addroot(W,6,&q);
            if(sum>=W-131)addroot(W,7,&q);
        }
        return;
    }
    static const int cap[9]={0,13,24,39,52,55,65,73,83};
    int lo=W-144;
    for(int k=hi;k>=lo;k--){
        if(left>k*(M-d))break;
        if(left-k<(M-d-1)*lo || (d<8 && W-left+k>cap[d+1]))continue;
        p.w[d]=(Byte)k;
        generate(W,p,d+1,left-k,k);
    }
}
static void orders(int s,const Byte *w,int *p,int d,int used){
    if(d==7){
        REQUIRE(np[s]<MAXP);
        memcpy(perm[s][np[s]++],p,7*sizeof(int));return;
    }
    for(int i=0;i<7;i++)if(!(used&(1<<i)) && w[i]==w[d]){
        p[d]=i;orders(s,w,p,d+1,used|(1<<i));
    }
}
static int equalshape(const Byte *x,const Byte *y){
    for(int i=0;i<7;i++)for(int j=0;j<i;j++)
        if((x[i]==x[j])!=(y[i]==y[j]))return 0;
    return 1;
}
static Mask ties(const Mask *r,int d){
    Mask u=low(N-1);
    for(int i=0;i<d;i++)u&=~(r[i]^(r[i]>>1));
    return u;
}
static int fits(const Mask *r,int d,Mask x,int t){
    for(int i=0;i<d;i++){
        Mask p=x&r[i];
        if(pop(p)>t)return 0;
        for(int j=0;j<i;j++)if(pop(p&r[j])>3)return 0;
    }
    return 1;
}
static void first(int id,Mask *r,int d){
    if(d==4){
        REQUIRE(nj<JOBS);
        job[nj].id=id;memcpy(job[nj++].r,r,4*sizeof(Mask));return;
    }
    int k=root[id].h[0].w[d];
    Mask u=ties(r,d);
    for(int i=0;i<size[k];i++){
        Mask x=dom[k][i];
        if(!((x>>1)&~x&u)&&fits(r,d,x,root[id].t)){
            r[d]=x;first(id,r,d+1);
        }
    }
}
static void catalog(void){
    generate(152,(Profile){{0}},0,152,13);
    REQUIRE(nr==320 && profiles==65);
    generate(151,(Profile){{0}},0,151,13);
    REQUIRE(nr==ROOTS && profiles==227);
    int ns=0;
    for(int i=0;i<nr;i++){
        const Byte *w=root[i].h[0].w;
        int j=0;
        while(j<i && !equalshape(w,root[j].h[0].w))j++;
        if(j==i){
            int p[7];
            REQUIRE(ns<(int)(sizeof np/sizeof *np));
            shape[i]=ns;orders(ns++,w,p,0,0);
        }else shape[i]=shape[j];
        int t=root[i].t;
        Mask r[4]={low(w[0]),low(t)|(low(w[1]-t)<<w[0]),0,0};
        first(i,r,2);
    }
    REQUIRE(nj==JOBS);
}
/* Prefix key: all intersection cardinalities in increasing subset-mask order. */
static int better(const Mask *r,const Root *g,int d,int used,const Mask *orig,Mask *alt){
    if(d==7)return 0;
    int b=1<<d;
    const Byte *w=g->h[0].w;
    for(int i=0;i<7;i++)if(!(used&(1<<i))&&w[i]==w[d]){
        if(d==1&&pop(alt[1]&r[i])!=g->t)continue;
        int j=0;
        for(;j<b;j++){
            alt[b+j]=alt[j]&r[i];
            int diff=pop(alt[b+j])-pop(orig[b+j]);
            if(diff>0)return 1;
            if(diff<0)break;
        }
        if(j==b&&better(r,g,d+1,used|(1<<i),orig,alt))return 1;
    }
    return 0;
}
static int canonical(const Mask *r,const Root *g){
    Mask a[128],b[128];a[0]=b[0]=low(N);
    for(unsigned i=1;i<128;i++)a[i]=a[i&(i-1)]&r[__builtin_ctz(i)];
    return !better(r,g,0,0,a,b);
}
/* Independent key computation from exact column multiplicities. */
static int audited(const Mask *r,int id){
    int a[128]={0};
    for(int j=0;j<N;j++){
        Mask x=0;
        for(int i=0;i<7;i++)x|=((r[i]>>j)&1u)<<i;
        a[x]++;
    }
    for(int bit=1;bit<128;bit*=2)for(int i=0;i<128;i++)if(!(i&bit))a[i]+=a[i+bit];
    int s=shape[id];
    for(int k=0;k<np[s];k++){
        const int *p=perm[s][k];
        if(a[(1<<p[0])|(1<<p[1])]!=root[id].t)continue;
        for(int i=1;i<128;i++){
            int m=0;
            for(unsigned u=(unsigned)i;u;u&=u-1)m|=1<<p[__builtin_ctz(u)];
            if(a[m]>a[i])return 0;
            if(a[m]<a[i])break;
        }
    }
    return 1;
}
static int valid(const Mask *r,int W){
    int sum=0;
    for(int i=0;i<M;i++){
        if(r[i]>=ALL)return 0;
        sum+=pop(r[i]);
        for(int j=0;j<i;j++)for(int k=0;k<j;k++)
            if(pop(r[i]&r[j]&r[k])>3)return 0;
    }
    if(sum!=W)return 0;
    for(int j=0;j<size[4];j++){
        Mask f=dom[4][j];int n=0;
        for(int i=0;i<M;i++)n+=((r[i]&f)==f);
        if(n>2)return 0;
    }
    return 1;
}
typedef struct {
    U blocked[M+1][WORDS];
    Mask pool[M][MAXSET],list[M][MAXSET],r[M];
    Mask base[11][MAXSET];
    int base_n[11],count[M],id,hit,target;
    Cursor *c;
    double end;
} Worker;
static Worker worker[LANES];
/* Extend the union of forbidden quadruple cones by every new row pair. */
static void extend(Worker *w,int d){
    U *dst=w->blocked[d+1];
    memcpy(dst,w->blocked[d],WORDS*sizeof(U));
    for(int i=0;i<d;i++){
        Mask p=w->r[d]&w->r[i];
        REQUIRE(bits[p]<=7);
        if(bits[p]<4)continue;
        const U *bad=deny[p];
        for(int j=0;j<WORDS;j++)dst[j]|=bad[j];
    }
}
/* Primary support list ignores interchangeable columns until emission.
 * Prior seven-row caps must not constrain the tail. Reset at the boundary. */
static int children(Worker *w,int d,const Profile *h){
    const Mask *r=w->r;
    int k=h->w[d],t=(d<7?root[w->id].t:7);
    if(d>=7){
        REQUIRE(k>=7 && k<=10);
        if(w->base_n[k]<0){
            int z=0,seen=0;
            for(int j=0;j<size[k];j++){
                Mask x=dom[k][j];
                if(fits(r,7,x,7))w->base[k][z++]=x;
            }
            for(int j=0;j<size[k];j++){
                Mask x=dom[k][j];
                if((w->blocked[7][x/64]>>(x%64))&1u)continue;
                int a=0;
                while(a<7 && bits[x&r[a]]<=7)a++;
                if(a==7){REQUIRE(seen<z && w->base[k][seen]==x);seen++;}
            }
            REQUIRE(seen==z);
            w->base_n[k]=z;
        }
    }
    int reuse=d!=4 && d!=7 && h->w[d-1]==k;
    const Mask *in=reuse?w->pool[d-1]:(d>=7?w->base[k]:dom[k]);
    int n=reuse?w->count[d-1]:(d>=7?w->base_n[k]:size[k]);
    Mask u=d<7?ties(r,d):0;
    Mask limit=d>7&&reuse?r[d-1]:ALL;
    int m=0,z=0;
    for(int i=0;i<n;i++){
        Mask x=in[i];
        if(x>=limit)break;
        int pass=1;
        if(reuse){
            Mask y=x&r[d-1];
            if(pop(y)>t)continue;
            for(int j=0;j<d-1;j++)if(pop(y&r[j])>3){pass=0;break;}
        }else pass=fits(r,d,x,t);
        if(!pass)continue;
        w->pool[d][m++]=x;
        if(!((x>>1)&~x&u))w->list[d][z++]=x;
    }
    w->count[d]=m;
    if(d>=7){
        /* Independently retest against every extra row starting from the
         * verified seven-row domain. No reuse of primary tail filtering. */
        int seen=0;
        for(int j=0;j<w->base_n[k];j++){
            Mask x=w->base[k][j];
            if(d>7 && h->w[d-1]==k && x>=r[d-1])break;
            int pass=1;
            for(int a=d-1;a>=7 && pass;a--){
                Mask v=x&r[a];
                if(bits[v]>7)pass=0;
                for(int b=a-1;b>=0 && pass;b--)if(bits[v&r[b]]>=4)pass=0;
            }
            if(pass){REQUIRE(seen<z && w->list[d][seen]==x);seen++;}
        }
        REQUIRE(seen==z);
        return z;
    }
    /* Replay from the entire weight domain, without ancestor candidate lists.
       Adjacent column equality via a separate left-to-right comparison. */
    Mask eq=0;
    if(d<7)for(int j=1;j<N;j++){
        int same=1;
        for(int i=0;i<d;i++)if(((r[i]>>j)^(r[i]>>(j-1)))&1u){same=0;break;}
        if(same)eq|=1u<<j;
    }
    int seen=0;
    const U *bad=w->blocked[d];
    for(int j=0;j<size[k];j++){
        Mask x=dom[k][j];
        
        if((x&~(x<<1)&eq)||((bad[x/64]>>(x%64))&1u))continue;
        int i=0;
        while(i<d && bits[x&r[i]]<=t)i++;
        if(i==d){REQUIRE(seen<z && w->list[d][seen]==x);seen++;}
    }
    REQUIRE(seen==z);
    return z;
}
/* Cursor ranks designate the next unfinished child. A completed level resets
 * before its parent's rank advances. Reconstruct lists on every resumption. */
static int walk(Worker *w,int d,const Profile *h){
    Cursor *c=w->c;
    if(d==M){
        REQUIRE(valid(w->r,w->target));w->hit=1;return 0;
    }
    if(clock_s()>=w->end)return 0;
    int n=children(w,d,h);
    REQUIRE(c->pos[d]<=n);
    while(c->pos[d]<n){
        if(clock_s()>=w->end)return 0;
        w->r[d]=w->list[d][c->pos[d]];
        if(d==6){
            const Root *g=root+w->id;
            int keep=canonical(w->r,g);
            REQUIRE(keep==audited(w->r,w->id));
            if(keep){
                extend(w,d);
                for(int j=7;j<=10;j++)w->base_n[j]=-1;
                while(c->pos[0]<g->n){
                    if(!walk(w,7,g->h+c->pos[0]))return 0;
                    c->pos[0]++;
                }
                c->pos[0]=0;bump(&c->kept);
            }
            bump(&c->seven);
        }else{
            if(d<6)extend(w,d);
            if(!walk(w,d+1,h))return 0;
        }
        bump(&c->nodes);
        c->pos[d]++;
    }
    c->pos[d]=0;
    return 1;
}
static void runjob(Worker *w,Cursor *c,int j,double end){
    w->c=c;w->id=job[j].id;w->target=root[w->id].W;w->end=end;
    memcpy(w->r,job[j].r,sizeof job[j].r);
    for(int i=0;i<4;i++)extend(w,i);
    if(walk(w,4,root[w->id].h))c->done=1;
}
static void syncdir(int fd){REQUIRE(fsync(fd)==0);}
static void save(int dir){
    bump(&state.generation);
    Byte hash[32];digest(&state,sizeof state,hash);
    int fd=open("next",O_WRONLY|O_CREAT|O_EXCL|O_NOFOLLOW,0600);
    if(fd<0 && errno==EEXIST)die("next already exists; preserve the orphan and reconcile state before recovery");
    REQUIRE(fd>=0);
    FILE *f=fdopen(fd,"wb");
    REQUIRE(f && fwrite(&state,sizeof state,1,f)==1 && fwrite(hash,1,32,f)==32);
    REQUIRE(!fflush(f) && !fsync(fd) && !fclose(f));
    REQUIRE(!rename("next","state"));
    syncdir(dir);
    memcpy(receipt,hash,32);
}
static void load(const Byte exe[32],const Byte catalog_hash[32]){
    int fd=open("state",O_RDONLY|O_NOFOLLOW|O_NONBLOCK);
    struct stat s;
    REQUIRE(fd>=0 && !fstat(fd,&s) && S_ISREG(s.st_mode));
    FILE *f=fdopen(fd,"rb");Byte hash[32],stored[32];
    REQUIRE(f && fread(&state,sizeof state,1,f)==1 && fread(stored,1,32,f)==32);
    REQUIRE(fgetc(f)==EOF && !ferror(f) && !fclose(f));
    digest(&state,sizeof state,hash);
    REQUIRE(!memcmp(hash,stored,32) && !memcmp(exe,state.exe,32));
    REQUIRE(!memcmp(catalog_hash,state.catalog,32));
    memcpy(receipt,hash,32);
    REQUIRE(state.weight==151||state.weight==152);
    REQUIRE(state.trial==0||state.trial==1);
    REQUIRE(state.stride>0 && state.stride<=JOBS && state.offset>=0 && state.offset<state.stride);
    REQUIRE(state.trial || (state.stride==1 && !state.offset));
    REQUIRE(state.sessions>0 && state.sessions<=48);
    REQUIRE(state.found==0 || (state.found==1 && valid(state.witness,state.weight)));
    for(int j=0;j<JOBS;j++){
        Cursor *c=state.c+j;
        REQUIRE(c->done<=1 && c->kept<=c->seven && c->seven<=c->nodes);
        REQUIRE(!c->pos[1] && !c->pos[2] && !c->pos[3]);
        for(int d=0;d<M;d++)REQUIRE(c->pos[d]<=MAXSET && (!c->done || !c->pos[d]));
        REQUIRE(c->pos[0]<root[job[j].id].n);
        /* The two search weights share one file. A trial stands alone. */
        int weight=root[job[j].id].W;
        if(!state.trial && state.weight==151 && weight==152){
            if(!c->done)die("incomplete 152 stage in a 151 search checkpoint");
        }else if(weight!=state.weight || j%state.stride!=state.offset){
            if(c->done || c->nodes)die("progress outside the active selection");
            for(int d=0;d<M;d++)REQUIRE(!c->pos[d]);
        }
    }
}
static int number(const char *s,int min,int max){
    REQUIRE(*s && (s[0]!='0'||s[1]==0));
    int n=0;
    for(;*s;s++){
        REQUIRE(*s>='0'&&*s<='9');
        n=n*10+(*s-'0');REQUIRE(n<=max);
    }
    REQUIRE(n>=min);return n;
}
static U plus(U x,U y){ REQUIRE(y<=UINT64_MAX-x);return x+y; }
static int report(void){
    int done=0,n=0;U seven=0,kept=0,nodes=0;
    for(int j=state.offset;j<JOBS;j+=state.stride){
        if(root[job[j].id].W!=state.weight)continue;
        Cursor *c=state.c+j;
        n++;done+=(int)c->done;
        seven=plus(seven,c->seven);kept=plus(kept,c->kept);nodes=plus(nodes,c->nodes);
    }
    REQUIRE(n>0);
    const char *status=state.found?"WITNESS":done<n?"PARTIAL":state.trial?"SAMPLE_DONE":"EXHAUSTED";
    REQUIRE(printf("state_sha256=")>0);
    for(int i=0;i<32;i++)REQUIRE(printf("%02x",(unsigned)receipt[i])==2);
    REQUIRE(printf(" stride=%d offset=%d ",state.stride,state.offset)>0);
    if(!state.trial && state.weight==151)REQUIRE(printf("prior152=EXHAUSTED ")>0);
    REQUIRE(printf("%s W=%d session=%d generation=%"PRIu64" jobs=%d/%d seven=%"PRIu64
        " kept=%"PRIu64" nodes=%"PRIu64" status=%s elapsed=%.3f\n",
        state.trial?"TRIAL":"SEARCH",state.weight,state.sessions,state.generation,
        done,n,seven,kept,nodes,status,clock_s()-start)>0);
    if(state.found){
        REQUIRE(valid(state.witness,state.weight));
        for(int i=0;i<M;i++){
            for(int j=0;j<N;j++)REQUIRE(putchar('0'+(int)((state.witness[i]>>j)&1u))!=EOF);
            REQUIRE(putchar('\n')!=EOF);
        }
    }
    REQUIRE(!fflush(stdout));
    return state.found || done==n;
}
static void work(int dir,int threads,double stop){
    omp_set_dynamic(0);
    while(clock_s()<stop){
        double end=fmin(stop,clock_s()+20.0);
        int stop_claims=0,more;
        do{
            more=0;
            #pragma omp parallel num_threads(threads) reduction(|:more)
            {
                Worker *w=worker+omp_get_thread_num();
                #pragma omp for schedule(dynamic,1)
                for(int j=state.offset;j<JOBS;j+=state.stride){
                    if(state.c[j].done || root[job[j].id].W!=state.weight)continue;
                    int halt;
                    #pragma omp atomic read
                    halt=stop_claims;
                    if(halt || clock_s()>=end)continue;
                    runjob(w,state.c+j,j,fmin(end,clock_s()+1.0));
                    if(w->hit){
                        #pragma omp atomic write
                        stop_claims=1;
                    }
                    if(!state.c[j].done)more=1;
                }
            }
        }while(more && !stop_claims && clock_s()<end);
        for(int i=0;i<threads;i++)if(worker[i].hit){
            memcpy(state.witness,worker[i].r,sizeof state.witness);
            REQUIRE(valid(state.witness,state.weight));
            state.found=1;break;
        }
        save(dir);
        if(report())break;
    }
}
static void check(void){
    /* Rosero 17-square minus row three. Exercise a real positive completion. */
    Mask a[M]={119398,32291,123166,113481,63660,95621,53188,68527,
        50539,86265,22871,14204,58289,38559,109685,105906};
    REQUIRE(valid(a,150) && !valid(a,151));
    for(int i=0;i<M;i++)for(int j=0;j<i;j++)
        if(pop(a[i])>pop(a[j]) || (pop(a[i])==pop(a[j]) && a[i]>a[j])){
            Mask tmp=a[i];a[i]=a[j];a[j]=tmp;
        }
    Worker *w=worker;
    Profile h;Cursor c={0};
    for(int i=0;i<M;i++)h.w[i]=(Byte)pop(a[i]);
    /* This fixture meets the pair cap independently of the W >= 151 proof. */
    for(int i=0;i<M;i++)for(int j=0;j<i;j++)REQUIRE(pop(a[i]&a[j])<=7);
    w->target=150;w->c=&c;w->end=HUGE_VAL;
    memcpy(w->r,a,7*sizeof(Mask));
    for(int i=0;i<7;i++)extend(w,i);
    for(int k=7;k<=10;k++)w->base_n[k]=-1;
    for(int d=7;d<15;d++){
        int n=children(w,d,&h),i=0;
        while(i<n && w->list[d][i]!=a[d])i++;
        REQUIRE(i<n);w->r[d]=a[d];
    }
    REQUIRE(!walk(w,15,&h)&&w->hit&&valid(w->r,150));
    for(int j=0;j<JOBS;j++){
        memcpy(w->r,job[j].r,sizeof job[j].r);
        for(int i=0;i<4;i++)extend(w,i);
        w->id=job[j].id;
        (void)children(w,4,root[w->id].h);
    }
    REQUIRE(printf("PASS profiles=%d roots=%d jobs=%d witness=150 state_bytes=%zu\n",
                   profiles,nr,nj,sizeof state+32)>0 && !fflush(stdout));
}
int main(int argc,char **argv){
    start=clock_s();
    if(argc<2)die("check | catalog | status | start THREADS SECONDS | trial THREADS SECONDS W STRIDE OFFSET | resume THREADS SECONDS");
    int test=!strcmp(argv[1],"check"),list=!strcmp(argv[1],"catalog");
    int fresh=!strcmp(argv[1],"start"),trial=!strcmp(argv[1],"trial");
    int status=!strcmp(argv[1],"status"),resume=!strcmp(argv[1],"resume");
    REQUIRE((argc==2&&(test||list||status)) || (argc==4&&(fresh||resume)) || (argc==7&&trial));
    int threads=argc>2?number(argv[2],1,LANES):1;
    int seconds=argc>2?number(argv[3],5,900):5;
    if(trial){
        state.trial=1;state.weight=number(argv[4],151,152);
        state.stride=number(argv[5],1,JOBS);
        state.offset=number(argv[6],0,state.stride-1);
    }else{state.weight=152;state.stride=1;}
    tables();catalog();
    if(test){check();return 0;}
    if(list){
        for(int j=0;j<JOBS;j++){
            const Root *g=root+job[j].id;
            REQUIRE(printf("%d %d %d %d",j,job[j].id,g->W,g->t)>0);
            for(int i=0;i<4;i++)REQUIRE(printf(" %u",job[j].r[i])>0);
            for(int i=0;i<g->n;i++){
                REQUIRE(printf(" :")>0);
                for(int k=0;k<M;k++)REQUIRE(printf(" %d",g->h[i].w[k])>0);
            }
            REQUIRE(putchar('\n')!=EOF);
        }
        REQUIRE(!fflush(stdout));return 0;
    }
    int dir=open(".",O_RDONLY|O_DIRECTORY);
    REQUIRE(dir>=0 && !flock(dir,LOCK_EX|LOCK_NB));
    Byte exe[32],cat[32],parts[64];
    executable(exe);
    digest(root,sizeof root,parts);digest(job,sizeof job,parts+32);
    digest(parts,sizeof parts,cat);
    if(status||resume){
        load(exe,cat);
        int finished=report();
        if(status)return 0;
        if(finished){
            if(state.found)die("witness already saved; no further search");
            if(state.trial)die("trial already complete; use a fresh directory for a new selection");
            if(state.weight!=152)die("search already complete at both weights");
            state.weight=151;
        }
    }else{
        struct stat sb;
        REQUIRE(lstat("state",&sb)<0 && errno==ENOENT);
        memcpy(state.exe,exe,32);memcpy(state.catalog,cat,32);
        int selected=0;
        for(int j=state.offset;j<JOBS;j+=state.stride)
            if(root[job[j].id].W==state.weight)selected++;
        REQUIRE(selected>0);
    }
    if(state.sessions>=48)die("48-session budget exhausted; no work started");
    state.sessions++;
    save(dir);
    (void)report();
    work(dir,threads,start+seconds-1.0);
    REQUIRE(close(dir)==0);
    return 0;
}
