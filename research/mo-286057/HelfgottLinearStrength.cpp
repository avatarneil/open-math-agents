// Fixed-point evaluation of the ordered telescoping lower bound.
// All weights lie between bounds supplied by the exact Python driver.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <limits>
#include <unordered_map>
#include <utility>

namespace {
constexpr int cap = 84;
constexpr int hi = 14;
constexpr int64_t scale = 100000000;
using Interval = std::pair<int64_t, int64_t>;
Interval intensity[cap+1], ratio[cap+1];
std::unordered_map<std::string, int64_t> memo;

int64_t floor_div(__int128 numerator, int64_t denominator) {
    if (numerator < 0)
        return (numerator+1)/denominator-1;
    return numerator/denominator;
}

int64_t mean(int64_t x, int weight, int count) {
    const auto factor = x >= 0 ? ratio[weight-count].first : ratio[weight].second;
    const __int128 exact = static_cast<__int128>(x)*factor;
    assert(exact >= std::numeric_limits<int64_t>::min());
    assert(exact <= std::numeric_limits<int64_t>::max());
    return static_cast<int64_t>(exact);
}

using Values = std::vector<int64_t>;

int64_t bound(Values values, int last, int weight, int count, int repeats) {
    while (!values.empty() && values.back() == 0)
        values.pop_back();
    if (values.empty())
        return 0;

    const int affordable = std::min(last, cap-weight);
    if (affordable < last) {
        int64_t suffix = 0;
        for (int i = static_cast<int>(values.size())-1; i >= 0; --i) {
            const int omitted = i + affordable + 1;
            if (omitted < static_cast<int>(values.size()))
                suffix = std::min(suffix, values[omitted]);
            values[i] = std::min(suffix, values[i]);
        }
        return bound(values, affordable, weight, count, 0);
    }

    if (last < 2)
        return mean(values[0], weight, count);
    std::string key(reinterpret_cast<const char*>(values.data()), values.size()*sizeof(int64_t));
    key += static_cast<char>(last);
    key += static_cast<char>(weight);
    key += static_cast<char>(count);
    key += static_cast<char>(repeats);
    const auto previous = memo.find(key);
    if (previous != memo.end())
        return previous->second;

    int64_t minimum = 0;
    for (int64_t value : values)
        minimum = std::min(minimum, value);
    int64_t estimate = mean(values[0], weight, count);
    for (int size = 2; size <= last; ++size) {
        Values difference = values;
        for (int i = 0; i < static_cast<int>(values.size()); ++i) {
            const int64_t shifted = i+size < static_cast<int>(values.size())
                ? values[i+size] : 0;
            difference[i] = shifted-values[i];
        }
        const int multiplicity = size == last ? repeats+1 : 1;
        const auto child = bound(difference, size, weight+size, count+1, multiplicity);
        const auto factor = child >= 0 ? intensity[size].first : intensity[size].second;
        const auto term = floor_div(static_cast<__int128>(child)*factor, scale*multiplicity);
        const __int128 sum = static_cast<__int128>(estimate) + term;
        assert(sum >= std::numeric_limits<int64_t>::min());
        assert(sum <= std::numeric_limits<int64_t>::max());
        estimate = static_cast<int64_t>(sum);
    }
    const auto result = std::max(estimate, mean(minimum, weight, count));
    if (memo.size() < 2000000)
        memo.emplace(std::move(key), result);
    return result;
}
}  // namespace

int main() {
    for (int i = 2; i <= cap; ++i)
        if (!(std::cin >> intensity[i].first >> intensity[i].second))
            return 1;
    for (auto &interval : ratio)
        if (!(std::cin >> interval.first >> interval.second))
            return 1;
    std::cout << bound(Values(hi+1, 1), cap, 0, 0, 0) << '\n';
}
