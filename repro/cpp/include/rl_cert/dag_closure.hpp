#pragma once
#include "rational.hpp"
#include <numeric>
namespace rl_cert {
struct DagNode {
    std::uint64_t rank, mask;
    std::vector<std::size_t> deps;
};
inline Status dag_closure(const std::vector<DagNode>& nodes, std::vector<std::uint64_t>& out) {
    std::vector<std::size_t> order(nodes.size());
    std::iota(order.begin(),order.end(),std::size_t{0});
    std::sort(order.begin(),order.end(),[&](auto a, auto b){return nodes[a].rank<nodes[b].rank;});
    std::vector<std::uint64_t> bits(nodes.size());
    for (auto i:order) {
        bits[i]=nodes[i].mask;
        for (auto d:nodes[i].deps) {
            if (d>=nodes.size() || nodes[d].rank>=nodes[i].rank) return Status::INVALID;
            bits[i]|=bits[d];
        }
    }
    out.swap(bits);
    return Status::OK;
}
inline Status verify_closure(const std::vector<DagNode>& nodes, const std::vector<std::uint64_t>& claim) {
    std::vector<std::uint64_t> bits;
    return dag_closure(nodes,bits)==Status::OK && bits==claim ? Status::OK : Status::INVALID;
}
}
