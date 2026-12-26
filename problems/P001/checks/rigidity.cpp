#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>
using namespace std;
using bits=uint64_t;
using family=vector<bits>;
constexpr int red[7]={0,0,0,0,10,33,33};
constexpr int blue[7]={5,5,5,10,33,33,33};
inline bits bit(int i) { return bits(1)<<i; }
inline bits interval(int lo,int n) {return (bit(n)-1)<<lo;}
inline int wt(bits a){return __builtin_popcountll(a);}
int score(const int *profile){
    int subtotal=0;
    for (int i=0;i<=6;i++) subtotal+=profile[i]*red[i];
    int result=0;
    for (int i=0;i<=6;i++) if(subtotal+blue[i]-red[i]>32)result+=profile[i];
    return result;
}
vector<bits> draws,corehits;
int profiles=0;
void allprofiles(int *p,int i,int rem){
    if(i<6){
        for(int j=0;j<=rem;j++){
            p[i]=j;
            allprofiles(p,i+1,rem-j);
        }
    }else{
        p[6]=rem;
        int expected=(p[5]+p[6]>0||p[4]>=3)?16:p[4];
        assert(expected==score(p)); profiles++;
    }
}
void make_draws(int i,bits m,int left){
    if(left){
        for(int k=i;k<=33-left;k++)make_draws(k+1,m|bit(k),left-1);
    }else{
        draws.push_back(m);
        if(wt(m&63)>=4)corehits.push_back(m);
    }
}
int full_score(const family& x){
    assert(x.size()==16);
    for(auto b:x)assert(wt(b)==6 && b<bit(33));
    int tot=0;
    for(auto D:draws){
        int p[7]={};
        for(auto b:x)p[wt(D&b)]++;
        tot+=score(p);
    }
    return tot;
}
family seven(bits U){
    family x;
    for(int j=0;j<33;j++)if(U&bit(j))x.push_back(U^bit(j));
    return x;
}
void add(family& x,bits v,int n=3){x.insert(x.end(),n,v);}
void test_overlap(){
    int checks=0;
    for(char mode: {'U','V'})for(int j=0;j<=6;j++){
        auto x=seven(127);
        add(x,interval(7,6));
        add(x,interval(mode=='U'?0:7,j)|interval(13,6-j));
        add(x,interval(19,6));
        auto ans=full_score(x);
        assert((ans==451392)==(j<2));
        assert(ans<=451392);
        if(j==2)assert(ans==(mode=='U'?450432:450816));
        cout<<mode<<"-V overlap "<<j<<" score "<<ans<<"\n";checks++;
    }
    auto x=seven(127);
    for(int i=7;i<22;i+=5)add(x,1|interval(i,5));
    assert(full_score(x)==451392);checks++;
    x=seven(127);
    x.pop_back();
    add(x,interval(7,6),4); add(x,interval(13,6)); add(x,interval(19,6));
    int val=full_score(x); assert(val<=3*86848+184128);checks++;
    cout<<"Heavy multiplicities 4,3,3 and six residual singles score "<<val<<"\n";
    x=family(16,63);assert(full_score(x)==86848);checks++;
    cout<<"Checked "<<checks<<" full families for overlap and heavy repetition.\n";
}
map<string,pair<int,int>> spectra;
int tested=0;
void rgrow(array<int,6>& p,int k,int mx){
    if(k<6){for(int v=0;v<=mx+1;v++){p[k]=v;rgrow(p,k+1,max(v,mx));}return;}
    tested++;
    family x={63};
    string parts(mx+1,'0');
    for(int i=0;i<6;i++){x.push_back((63^bit(i))|bit(6+p[i]));parts[p[i]]++;}
    sort(parts.rbegin(),parts.rend());
    constexpr int den=420;
    int L=0;
    for(auto D:corehits){
        int y=0,z=0;
        for(auto b:x){int h=wt(b&D);y+=(h==4);z+=(h>=5);}
        if(wt(63&D)>4)L+=den*48-den*48/z;
        else L+=den*16-(z?0:y<3?den*3:den*48/y);
    }
    assert(L>=10272*den && (L==10272*den)==(mx==0));
    assert(mx==0||L>=10552*den);
    if(!spectra.count(parts)){
        add(x,interval(12,6));add(x,interval(18,6));add(x,interval(24,6));
        int S=full_score(x);
        assert((S==451392)==(mx==0)&&S<=451392);
        spectra[parts]={L,S};
    }
    assert(spectra[parts].first==L);
}
int main(){
    int p[7]={};allprofiles(p,0,16);
    make_draws(0,0,6);
    assert(profiles==74613 && draws.size()==1107568 && corehits.size()==5428);
    cout<<profiles<<" threshold profiles, "<<draws.size()<<" draws, "<<corehits.size()<<" high/four incidences per block.\n";
    test_overlap();
    array<int,6> part{};rgrow(part,0,-1);assert(tested==203&&spectra.size()==11);
    cout<<"Checked "<<tested<<" replacement partitions up to renaming exterior points.\n";
    for(auto const& [part,sc]:spectra)cout<<"shape "<<part<<" central loss "<<sc.first<<"/420, full score "<<sc.second<<"\n";
}
