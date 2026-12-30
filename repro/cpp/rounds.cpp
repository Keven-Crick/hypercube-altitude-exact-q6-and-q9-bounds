// Copyright (c) 2026 Keven Crick. SPDX-License-Identifier: Apache-2.0
// Auxiliary exhaustive DFS for proper 7-round Q_7 matching schedules (local comparison DAG chain <= 7; outside the Lean TCB; unrestricted f(Q_7) in {5, 6} remains open).
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <vector>
using namespace std;
using Mask=unsigned;
struct State {
    // D[x][r] is the set of candidate bit flips for round r+1 at x.
    Mask D[128][7];
    State(){ for(auto &a:D) fill(a,a+7,127); }
    bool propagate(int first){
        vector<int> todo{first}; bool queued[128]={}; queued[first]=true;
        auto restrictTo=[&](int x,int i,Mask m){
            auto &d=D[x][i]; if((d&m)==d) return true;
            if(!(d&=m)) return false;
            if(!queued[x]) {todo.push_back(x); queued[x]=true;}
            return true;
        };
        while(!todo.empty()){
            int x=todo.back(); todo.pop_back(); queued[x]=false;
            Mask seen=0,many=0;
            for(Mask m:D[x]) {many|=seen&m; seen|=m;}
            if(seen!=127) return false;
            for(int i=0;i<7;++i){
                auto d=D[x][i];
                if(d&~many) if(!restrictTo(x,i,d&~many)) return false;
                d=D[x][i];
                if(!has_single_bit(d)) continue;
                for(int j=0;j<7;++j) if(j!=i && !restrictTo(x,j,~d)) return false;
                int y=x^d;
                if(!restrictTo(y,i,d)) return false;
                // For cyclic block 1..4 or 4..7 swap opposite-parity rounds across i.
                for(int a:{0,3}) if(a<=i && i<=a+3) {
                    int j=a+1-(i-a)%2, k=j+2;
                    for(int t:{j,k}){
                        int u=j+k-t; Mask cap=D[x][t]&D[y][u];
                        if(!restrictTo(y,u,cap) || !restrictTo(x,t,cap)) return false;
                    }
                }
            }
        }
        return true;
    }
};
long long nodes=0;
State solution;
bool solve(const State &s){
    ++nodes;
    int best=10000, a=-1,b=-1;
    for(int x=0;x<128;++x){
        int free=0; for(Mask m:s.D[x]) free+=popcount(m);
        for(int i=0;i<7;++i){
            int c=popcount(s.D[x][i]); if(c==1) continue;
            int score=100*c+free-(i==3?10:0);
            if(score<best) {best=score; a=x; b=i;}
        }
    }
    if(a<0) {solution=s; return true;}
    for(Mask m=s.D[a][b];m;m&=m-1){
        State t=s; t.D[a][b]=m&-m;
        if(t.propagate(a) && solve(t)) return true;
    }
    return false;
}
int main(){
    State s; for(int i=0;i<7;++i) s.D[0][i]=1u<<i;
    bool sat=s.propagate(0)&&solve(s);
    cout<<"Q7_seven_rounds "<<(sat?"SAT":"UNSAT")<<" dfs_nodes="<<nodes<<'\n';
    if(!sat) return 0;
    for(int x=0;x<128;++x){
        unsigned used=0;
        for(int i=0;i<7;++i){
            Mask d=solution.D[x][i];
            if(!has_single_bit(d)||(used&d)||solution.D[x^d][i]!=d) throw logic_error("round");
            used|=d; cout<<countr_zero(d);
        }
        cout<<'\n';
        for(int skip=0;skip<7;++skip){
            int v=x; bool seen[128]={}; seen[x]=true; bool simple=true;
            for(int i=0;i<7;++i) if(i!=skip){
                v^=solution.D[v][i]; if(seen[v]) simple=false; seen[v]=true;
            }
            if(simple) throw logic_error("six");
        }
    }
}
