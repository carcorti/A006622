/* Diagnostic translation unit only. Use in an empty temporary directory.
 * The actual candidate never accepts target 150. Never resume this fixture. */
#define main cli_entry
#include "a006622.c"
#undef main
int main(void){
    const Mask r[M]={1023,15423,16323,52700,63084,64432,88661,109146,
                     108901,104089,103794,102054,91926,91377,88298,85801};
    struct stat s;
    REQUIRE(lstat("state",&s)<0 && errno==ENOENT);
    start=clock_s();tables();catalog();
    REQUIRE(valid(r,150));
    int j=0,id=0,p[7];
    Root *g=root+id;
    g->n=1;g->W=150;g->t=6;
    for(int i=0;i<M;i++)g->h[0].w[i]=(Byte)pop(r[i]);
    np[shape[id]]=0;
    orders(shape[id],g->h[0].w,p,0,0);
    REQUIRE(r[0]==low(10) && r[1]==(low(6)|(low(4)<<10)));
    for(int d=2;d<4;d++){
        REQUIRE(fits(r,d,r[d],6));
        REQUIRE(!((r[d]>>1)&~r[d]&ties(r,d)));
    }
    job[j].id=id;
    memcpy(job[j].r,r,sizeof job[j].r);
    REQUIRE(canonical(r,g) && audited(r,id));
    state.trial=1;state.weight=150;state.stride=JOBS;state.offset=j;state.sessions=1;
    Worker *w=worker;
    w->id=id;
    for(int k=7;k<=10;k++)w->base_n[k]=-1;
    for(int d=0;d<M;d++){
        if(d>=4){
            int n=children(w,d,g->h),i=0;
            while(i<n && w->list[d][i]!=r[d])i++;
            REQUIRE(i<n);
            state.c[j].pos[d]=(uint16_t)i;
        }
        w->r[d]=r[d];
        if(d<7)extend(w,d);
    }
    memset(worker,0,sizeof worker);
    int dir=open(".",O_RDONLY|O_DIRECTORY);
    REQUIRE(dir>=0);
    work(dir,2,clock_s()+10);
    REQUIRE(state.found && !memcmp(state.witness,r,sizeof r));
    REQUIRE(close(dir)==0);
    return 0;
}
