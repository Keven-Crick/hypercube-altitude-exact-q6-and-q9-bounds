#pragma once
#include <cstddef>
#include <cstdint>
#include <vector>
#include <algorithm>
#include <utility>

namespace rl_cert {
using Int = __int128_t;
using Integers = std::vector<Int>;
enum class Status { OK, INVALID, OVERFLOW };

inline Status add(Int a, Int b, Int& out) {
    Int t;
    if (__builtin_add_overflow(a,b,&t)) return Status::OVERFLOW;
    out=t;
    return Status::OK;
}
inline Status sub(Int a, Int b, Int& out) {
    Int t;
    if (__builtin_sub_overflow(a,b,&t)) return Status::OVERFLOW;
    out=t;
    return Status::OK;
}
inline Status mul(Int a, Int b, Int& out) {
    Int t;
    if (__builtin_mul_overflow(a,b,&t)) return Status::OVERFLOW;
    out=t;
    return Status::OK;
}

// Each lane is monotone, so even the overflow decision is regrouping invariant.
class Accumulator {
    Int pos=0, neg=0;
    Status state=Status::OK;
public:
    Status push(Int x) {
        Int& lane=x<0 ? neg : pos;
        if (state==Status::OK) state=add(lane,x,lane);
        return state;
    }
    Status merge(const Accumulator& other) {
        if (other.state!=Status::OK) state=other.state;
        push(other.pos);
        return push(other.neg);
    }
    Status value(Int& out) const {
        return state==Status::OK ? add(pos,neg,out) : state;
    }
};
inline Status dot(const Integers& a, const Integers& b, Int& out) {
    if (a.size()!=b.size()) return Status::INVALID;
    Accumulator sum;
    for (std::size_t i=0;i<a.size();++i) {
        Int term;
        if (mul(a[i],b[i],term)!=Status::OK || sum.push(term)!=Status::OK)
            return Status::OVERFLOW;
    }
    return sum.value(out);
}
inline Status rne_div(Int a, Int d, Int& out) {
    if (d<=0) return Status::INVALID;
    Int q=a/d, r=a%d;
    if (r<0) r=-r; // |r| < d, even for INT_MIN dividends
    if (r>d-r || (r==d-r && q%2!=0)) return add(q,a<0?-1:1,out);
    out=q;
    return Status::OK;
}
struct Rational { Int num=0, den=1; };
inline Status reduce(Rational x, Rational& out) {
    if (x.den<=0) return Status::INVALID;
    Int a=x.den, b=x.num%a;
    if (b<0) b=-b;
    while (b) { Int r=a%b; a=b; b=r; }
    out={x.num/a,x.den/a};
    return Status::OK;
}
inline Status compare(Rational x, Rational y, int& out) {
    if (x.den<=0 || y.den<=0) return Status::INVALID;
    Int a,b;
    if (mul(x.num,y.den,a)!=Status::OK || mul(y.num,x.den,b)!=Status::OK)
        return Status::OVERFLOW;
    out=(a>b)-(a<b);
    return Status::OK;
}
inline Status combine(Rational x, Rational y, bool subtract, Rational& out) {
    if (x.den<=0 || y.den<=0) return Status::INVALID;
    Int a,b,n,d;
    if (mul(x.num,y.den,a)!=Status::OK || mul(y.num,x.den,b)!=Status::OK ||
        mul(x.den,y.den,d)!=Status::OK ||
        (subtract?sub(a,b,n):add(a,b,n))!=Status::OK) return Status::OVERFLOW;
    return reduce({n,d},out);
}
inline Status add(Rational a, Rational b, Rational& out) { return combine(a,b,false,out); }
inline Status sub(Rational a, Rational b, Rational& out) { return combine(a,b,true,out); }
inline Status mul(Rational x, Rational y, Rational& out) {
    if (x.den<=0 || y.den<=0) return Status::INVALID;
    Int n,d;
    if (mul(x.num,y.num,n)!=Status::OK || mul(x.den,y.den,d)!=Status::OK)
        return Status::OVERFLOW;
    return reduce({n,d},out);
}
inline Status divide(Rational x, Rational y, Rational& out) {
    if (x.den<=0 || y.den<=0 || !y.num) return Status::INVALID;
    if (y.num<0 && (sub(0,y.num,y.num)!=Status::OK || sub(0,y.den,y.den)!=Status::OK))
        return Status::OVERFLOW;
    return mul(x,Rational{y.den,y.num},out);
}
} // namespace rl_cert
