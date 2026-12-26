#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <cassert>
using namespace std;
int main() {
    constexpr array<int,7> no_blue{0,0,0,0,10,33,33},yes_blue{5,5,5,10,33,33,33};
    array<uint64_t,16> blocks;
    int classes=0;
    while(cin>>blocks[0]) {
        for(int j=1;j<16;j++) cin>>blocks[j];
        uint64_t score=0,draws=0,good=0;
        for(uint64_t bits=63;bits<(1ull<<33);){
            int amount=0;
            array<int,16> hit;
            for(int j=0;j<16;j++) {
               int v=popcount(bits&blocks[j]); hit[j]=v; amount+=no_blue[v];
            }
            int scored=0;
            for(int h:hit) scored+=amount-no_blue[h]+yes_blue[h]>32;
            assert(scored==0||scored==16);
            score+=scored; good+=scored==16; ++draws;
            uint64_t low=bits&-bits, carry=bits+low;
            bits=carry+(((bits^carry)>>2)/low);
        }
        assert(draws==1107568 && good==28212 && score==451392); ++classes;
    }
    assert(classes==97);
    cout<<classes<<" x 1107568 draws x 16 labels checked."<<endl;
}
