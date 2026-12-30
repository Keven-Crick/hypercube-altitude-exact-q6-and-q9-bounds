// Copyright (c) 2026 Keven Crick. SPDX-License-Identifier: Apache-2.0
// Auxiliary Q_8 increasing vertex-simple path witness (NOT trails; outside the Lean TCB).
#include <rl_cert/dag_closure.hpp>
#include <array>
#include <bitset>
#include <iostream>
#include <stdexcept>
#include <string_view>
using namespace std;
using rl_cert::DagNode;
using Order=array<array<int,8>,256>;
using U=uint64_t;
void require(bool b){ if(!b) throw logic_error("failed certificate or mutation"); }
Order product(){
    // Each round is a perfect matching; refine ties by the smaller endpoint.
    Order a{}; int rank=0;
    for(int r=0;r<8;++r) for(int x=0;x<256;++x){
        int base=4*(r/4), z=(x>>base)&15, s=(z^(z>>2))&3;
        int i=base+((r&1)? 2*((s>>1)^((r>>1)&1)) : 1+2*((s&1)^((r>>1)&1)));
        int y=x^(1<<i);
        if(x<y) a[x][i]=a[y][i]=++rank;
    }
    return a;
}
bool valid(const Order& a){
    bitset<1025> used;
    for(int x=0;x<256;++x) for(int i=0;i<8;++i){
        int y=x^(1<<i), r=a[x][i];
        if(r<1||r>1024||r!=a[y][i]) return false;
        if(x<y){ if(used[r]) return false; used.set(r); }
    }
    return used.count()==1024;
}
struct State {
    bitset<256> seen;
    int x,last;
    bool operator==(const State&) const = default;
};
struct Cert {
    vector<State> states;
    vector<DagNode> nodes;
    vector<U> claim;
    size_t add(const Order& a,State s){
        size_t p=states.size(); states.push_back(s); nodes.emplace_back();
        DagNode n{0,1,{}};
        for(int i=0;i<8;++i){
            int y=s.x^(1<<i), r=a[s.x][i];
            if(s.seen[y]||r<=s.last) continue;
            State t{s.seen,y,r}; t.seen.set(y);
            size_t q=add(a,t); n.deps.push_back(q);
            n.rank=max(n.rank,nodes[q].rank+1);
        }
        require(n.rank<63);
        n.mask=U{1}<<n.rank; nodes[p]=move(n); return p;
    }
    explicit Cert(const Order& a){
        for(int x=0;x<256;++x){ State s{{},x,0}; s.seen.set(x); add(a,s); }
        for(const auto& n:nodes) claim.push_back((U{2}<<n.rank)-1);
    }
    bool check(const Order& a,U cap) const {
        if(!valid(a)||states.size()!=nodes.size()||claim.size()!=nodes.size()||cap>=63) return false;
        size_t roots=0; vector<unsigned> incoming(nodes.size());
        for(size_t p=0;p<nodes.size();++p){
            auto &s=states[p]; auto &n=nodes[p];
            if(s.x<0||s.x>255||!s.seen[s.x]||n.rank>cap||n.mask!=(U{1}<<n.rank)) return false;
            if(!s.last && (s.seen.count()!=1||roots++!=size_t(s.x))) return false;
            U h=0; bitset<256> got;
            for(auto q:n.deps){
                if(q>=nodes.size()||++incoming[q]!=1) return false;
                auto &t=states[q];
                if(t.x<0||t.x>255||got[t.x]) return false;
                got.set(t.x); h=max(h,nodes[q].rank+1);
            }
            if(h!=n.rank) return false;
            for(int i=0;i<8;++i){
                int y=s.x^(1<<i), r=a[s.x][i];
                if(r>s.last&&!s.seen[y]){
                    if(!got[y]) return false;
                    got.reset(y);
                    State t{s.seen,y,r}; t.seen.set(y);
                    if(none_of(n.deps.begin(),n.deps.end(),[&](auto q){return states[q]==t;})) return false;
                }
            }
            if(got.any()) return false;
        }
        for(size_t p=0;p<nodes.size();++p) if(incoming[p]!=unsigned(states[p].last!=0)) return false;
        return roots==256 && rl_cert::verify_closure(nodes,claim)==rl_cert::Status::OK;
    }
};
int main(int argc,char**argv){
    auto a=product(); require(valid(a));
    if(argc==2&&string_view(argv[1])=="--order"){
        for(int x=0;x<256;++x) for(int i=0;i<8;++i) if(!(x&(1<<i)))
            cout<<a[x][i]<<' '<<x<<' '<<(x^(1<<i))<<'\n';
        return 0;
    }
    Cert c(a); require(c.check(a,6)); require(!c.check(a,5));
    array<int,7> count{};
    for(auto &s:c.states) ++count.at(s.seen.count()-1);
    cout<<"Q8 edges=1024 states="<<c.nodes.size()<<" arcs="<<c.nodes.size()-256<<" paths_by_length=";
    for(auto n:count) cout<<' '<<n;
    cout<<"\nmax_path"; size_t p=0;
    while(c.nodes[p].rank<6) ++p;
    while(true){
        auto &s=c.states[p]; auto &n=c.nodes[p]; cout<<' '<<s.x<<':'<<s.last;
        if(!n.rank) break;
        for(auto q:n.deps) if(c.nodes[q].rank+1==n.rank){p=q;break;}
    }
    int r=a[0][0]; a[0][0]=a[1][0]=a[0][1]; require(!c.check(a,6)); a[0][0]=a[1][0]=r;
    c.states[1].seen.flip(0); require(!c.check(a,6)); c.states[1].seen.flip(0);
    auto &root=c.nodes[0]; auto dep=root.deps.back(); root.deps.pop_back(); require(!c.check(a,6)); root.deps.push_back(dep);
    --root.rank; root.mask>>=1; require(!c.check(a,6)); ++root.rank; root.mask<<=1;
    c.claim[0]^=1; require(!c.check(a,6)); c.claim[0]^=1;
    root.deps.back()=0; require(rl_cert::verify_closure(c.nodes,c.claim)==rl_cert::Status::INVALID);
    cout<<"\nrejected cap5 duplicate_rank missing_visit missing_arc wrong_height wrong_closure cycle\n";
}
