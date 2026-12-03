#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <vector>
int main() {
  constexpr unsigned q=5, n=25, total=1u<<n, all=total-1;
  std::vector<uint8_t> state(total); // top bit = forbidden, lower six = directions demanded.
  std::vector<unsigned> lines;
  for (unsigned m=0;m<=q;++m) for(unsigned t=0;t<q;++t){
    unsigned line=0; for(unsigned x=0;x<q;++x) line|=1u<<(m==q?q*t+x:q*x+(m*x+t)%q);
    lines.push_back(line);state[line]=1u<<m;
  }
  unsigned arcs=0;
  // Gosper's iteration over six-subsets.
  for(unsigned S=(1u<<6)-1; S<total;){
    bool arc=true; for(unsigned l:lines) if(std::popcount(l&S)>=3){arc=false;break;}
    if(arc){state[S]=128;++arcs;}
    unsigned x=S&-S,y=x+S;S=((S^y)>>2)/x|y;
  }
  for(unsigned bit=1;bit<total;bit<<=1) for(unsigned base=0;base<total;base+=2*bit)
    for(unsigned t=0;t<bit;++t) state[base+bit+t]|=state[base+t];
  std::array<unsigned long long,32> old{},adj{}; unsigned long long fresh=0,free=0;
  for(unsigned Z=0;Z<total;++Z){
    if(state[Z]&128) continue;
    ++free;const unsigned dirs=state[Z],ec=n-std::popcount(Z),size=ec+std::popcount(dirs);
    bool min=true; unsigned nonsurvive=0;
    for(unsigned add=all^Z;add;add&=add-1){
      unsigned next=state[Z|(add&-add)]; if(next==dirs){min=false;break;}
      if(!dirs && std::has_single_bit(next) && next<128) nonsurvive|=next;
    }
    if(!min) continue;
    ++old[size];
    if(dirs)++adj[size];else {unsigned a=6-std::popcount(nonsurvive);adj[size+1]+=a;fresh+=a;}
  }
  std::printf("q=5 arcs=%u free=%llu fresh=%llu\n",arcs,free,fresh);
  for(unsigned k=0;k<32;++k) if(old[k]||adj[k]) std::printf("%u %llu %llu\n",k,old[k],adj[k]);
}
