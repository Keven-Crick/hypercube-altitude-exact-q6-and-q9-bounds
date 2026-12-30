#pragma once
#include "rational.hpp"
#include <limits>
namespace rl_cert {
// Ax <= b. Nonnegative combination yields 0 <= a strictly negative integer.
inline Status verify_farkas(const std::vector<Integers>& a, const Integers& b, const Integers& y) {
    if (a.empty() || a.size()!=b.size() || b.size()!=y.size()) return Status::INVALID;
    std::vector<Accumulator> sums(a.front().size());
    for (std::size_t i=0;i<a.size();++i) {
        if (y[i]<0 || a[i].size()!=sums.size()) return Status::INVALID;
        for (std::size_t j=0;j<sums.size();++j) {
            Int p;
            if (mul(y[i],a[i][j],p)!=Status::OK || sums[j].push(p)!=Status::OK)
                return Status::OVERFLOW;
        }
    }
    Int z;
    for (auto& sum:sums) {
        if (sum.value(z)!=Status::OK) return Status::OVERFLOW;
        if (z) return Status::INVALID;
    }
    auto s=dot(b,y,z);
    if (s!=Status::OK) return s;
    return z<0 ? Status::OK : Status::INVALID;
}
using Clause=std::vector<int>;
struct Resolution { std::size_t left,right; int pivot; Clause result; };
namespace detail {
inline bool canonical(Clause& c) {
    std::sort(c.begin(),c.end());
    for (int v:c) if (!v || v==std::numeric_limits<int>::min() ||
        std::binary_search(c.begin(),c.end(),-v)) return false;
    return std::adjacent_find(c.begin(),c.end())==c.end();
}
}
inline Status verify_resolution(std::vector<Clause> db, const std::vector<Resolution>& steps) {
    if (db.empty()) return Status::INVALID;
    for (auto& c:db) if (!detail::canonical(c)) return Status::INVALID;
    for (auto& step:steps) {
        int p=step.pivot;
        if (p<=0 || step.left>=db.size() || step.right>=db.size()) return Status::INVALID;
        const auto& a=db[step.left];
        const auto& b=db[step.right];
        if (!std::binary_search(a.begin(),a.end(),p) || !std::binary_search(b.begin(),b.end(),-p))
            return Status::INVALID;
        Clause got;
        for (int v:a) if (v!=p) got.push_back(v);
        for (int v:b) if (v!=-p) got.push_back(v);
        std::sort(got.begin(),got.end());
        got.erase(std::unique(got.begin(),got.end()),got.end());
        Clause claimed=step.result;
        if (!detail::canonical(claimed) || got!=claimed) return Status::INVALID;
        db.push_back(std::move(got));
    }
    return db.back().empty() ? Status::OK : Status::INVALID;
}
}
