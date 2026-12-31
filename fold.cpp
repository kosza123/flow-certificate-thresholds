// Verification of the expanded exclusion tree for period 15120.
// Root fixed by translation. One congruence for each divisor >= 8.
#include <bits/stdc++.h>
using namespace std;
using I=long long;
constexpr int L=432;
using Prefix=vector<pair<int,int>>;
vector<int> moduli;
long long calls,leaves;
I min_gap=LLONG_MAX;
struct V{ I a,b,c,d; };
V hist[L+1][432];
int available[15121];
template<int m> inline I fold(){
    constexpr int n=m%16==0?m*3:m*2;
    I t0=0,t1=0,t2=0,t3=0;
    for(int i=0;i<m;i++){
        auto &q=hist[m][i],&v=hist[n][i],&w=hist[n][i+m];
        q={v.a+w.a,v.b+w.b,v.c+w.c,v.d+w.d};
        if constexpr(n==m*3){
          auto&z=hist[n][i+2*m];
          q.a+=z.a; q.b+=z.b; q.c+=z.c; q.d+=z.d;
        }
        t0=max(t0,q.a); t1=max(t1,q.b); t2=max(t2,q.c); t3=max(t3,q.d);
    }
    return available[m]*t0+available[m*5]*t1+available[m*7]*t2+available[m*35]*t3;
}
unsigned byte_in(){
    int b=getchar_unlocked();
    if(b<0)throw runtime_error("truncated proof");
    return unsigned(b);
}

unsigned read16(){
    int a=getchar_unlocked(),b=getchar_unlocked();
    if(a<0||b<0)throw runtime_error("truncated proof");
    return a+256*b;
}
// Replace the first unused digit on a path by the smallest unused
// sibling. Descendants below an unused child have no previous labels.
int main_power(int a,int p,int power,bool used[28][28]){
    int x=0;
    for(int q=p;q<=power;q*=p){
        int l=q/p;
        int j=(a/l)%p;
        if(!used[q][x+j*l]){
            j=0;
            while(used[q][x+j*l])j++;
        }
        x+=j*l;
    }
    return x;
}
void check(Prefix& c){
    ++calls;
    bool used[28][28]={},fixed[15121]={};
    int a[L],b[L],s[L]={};
    fill(a,a+L,5);fill(b,b+L,7);
    for(auto[d,r]:c){
        fixed[d]=true;
        for(int q:{2,4,8,16,3,9,27})if(d%q==0)used[q][r%q]=true;
        int g=gcd(d,35),p=d/g;
        for(int i=r%p;i<L;i+=p){
            if(g==1)a[i]=0;
            else if(g==5)a[i]=max(0,a[i]-1);
            else if(g==7)b[i]=max(0,b[i]-1);
            else ++s[i];
        }
    }
    int rep[L],t[L],r2[16],r3[27];
    for(int i=0;i<16;++i)r2[i]=main_power(i,2,16,used);
    for(int i=0;i<27;++i)r3[i]=main_power(i,3,27,used);
    vector<int> live;
    for(int i=0;i<L;++i){
        t[i]=a[i]*b[i]-s[i];
        if(t[i]<=0)continue;
        rep[i]=(81*r2[i%16]+352*r3[i%27])%L;
        live.push_back(i);
    }
    if(live.empty())throw runtime_error("no obstruction");
    // A branch fixes only the projection modulo d/gcd(d,35).
    // All children are regenerated from this node, independently of the prover.
    int d=read16();
    if(d>2){
        if(!binary_search(moduli.begin(),moduli.end(),d)||fixed[d])throw runtime_error("invalid modulus");
        int p=d/gcd(d,35);
        set<int> branches;
        for(int i:live)branches.insert(rep[i]%p);
        for(int r:branches){
            c.emplace_back(d,r);
            check(c);
            c.pop_back();
        }
        return;
    }
    leaves++;
    I w[L]={},gap=0;
    for(int i:live)if(rep[i]==i){
        if(d==1)w[i]=byte_in();
        else if(d==2)w[i]=read16();
        else{
            unsigned lo=read16(),hi=read16();
            w[i]=lo+65536LL*hi;
        }
    }
    for(int d:moduli)available[d]=!fixed[d];
    auto margin=[&](I* weights){
        I x0=0,x1=0,x2=0,x3=0,sum=0;
        memset(hist[432],0,sizeof(hist[432]));
        for(int i:live){
            if(t[rep[i]]!=t[i]||rep[rep[i]]!=rep[i])throw runtime_error("wrong orbit");
            I w=weights[rep[i]],u=w*t[i],v=w*min(t[i],b[i]),y=w*min(t[i],a[i]);
            hist[432][i]={u,v,y,w};
            x0=max(x0,u);x1=max(x1,v);x2=max(x2,y);x3=max(x3,w);
            sum+=u;
        }
        I cap=available[432]*x0+available[2160]*x1+available[3024]*x2+available[15120]*x3;
        cap+=fold<216>(); cap+=fold<144>(); cap+=fold<108>(); cap+=fold<72>();
        cap+=fold<54>(); cap+=fold<48>(); cap+=fold<36>(); cap+=fold<27>();
        cap+=fold<24>(); cap+=fold<18>(); cap+=fold<16>(); cap+=fold<12>();
        cap+=fold<9>(); cap+=fold<8>(); cap+=fold<6>(); cap+=fold<4>();
        cap+=fold<3>(); cap+=fold<2>(); cap+=fold<1>();
        return sum-cap;
    };
    gap=margin(w);
    if(gap<=0)throw runtime_error("nonpositive gap");
    min_gap=min(gap,min_gap);
}
int main(){
    for(int d=8;d<=15120;++d)if(15120%d==0)moduli.push_back(d);
    Prefix c={{8,0}};
    try{
       check(c);
       if(getchar()!=EOF)throw runtime_error("trailing bytes");
       if(ferror(stdin))throw runtime_error("input error");
       cout<<"VERIFIED 8:0 calls "<<calls<<" leaves "<<leaves<<" min_gap "<<min_gap<<endl;
       if(calls!=44994648 || leaves!=39533018 || min_gap!=1)throw runtime_error("unexpected tree statistics");
    }catch(const exception& e){
       cerr<<e.what()<<" at node "<<calls<<endl;
       return 1;
    }
}
