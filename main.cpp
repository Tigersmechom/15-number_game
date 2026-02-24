#pragma GCC push_options
#pragma GCC optimize("O3")
#include <algorithm>
#include <bitset>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <deque>
#include <iostream>
#include <map>
#include <ostream>
#include <queue>
#include <set>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

struct Fenwicktree {  // 1-based indexing
  std::vector<int> tree;
  int sz;
  Fenwicktree(int sz) : sz(sz) { tree.assign(sz + 1, 0); }
  void Upd(int ind, int num) {
    for (; ind <= sz; ind += ind & (-ind)) {
      tree[ind] += num;
    }
  }
  // [1; idx]
  int Sum(int ind) {
    int result = 0;
    for (; ind > 0; ind -= ind & (-ind)) {
      result += tree[ind];
    }
    return result;
  }
};

constexpr uint64_t kBit = 0xFULL;
constexpr int kSize = 16;
constexpr int kStr = 4;
constexpr int kMax = 1'000'000;
constexpr int kMaxsz = 200;
constexpr uint64_t kMask = 0xFFFFULL;

static uint8_t gsh[kSize];

constexpr uint32_t hashpow = 20;
constexpr uint32_t maxhash = 1U << hashpow;
static uint64_t tt_key[maxhash];
static uint8_t tt_dep[maxhash];
static uint32_t tt_gen[maxhash];
static uint32_t gen = 1;

__attribute__((always_inline)) inline uint32_t Hash(uint64_t x) {
  return uint32_t((x * 11400714819323198485ull) >> (64 - hashpow));
}


// Memoization
__attribute__((always_inline)) inline bool Memo(uint64_t key, uint8_t dep) {
  uint32_t h = Hash(key);
  for (int k = 0; k < 4; ++k) {
    uint32_t i = (h + k) & (maxhash - 1);
    if (tt_gen[i] != gen) {
      tt_gen[i] = gen;
      tt_key[i] = key;
      tt_dep[i] = dep;
      return false;
    }
    if (tt_key[i] == key) {
      if (tt_dep[i] <= dep) return true;
      tt_dep[i] = dep;
      return false;
    }
  }
  uint32_t i = (h + 3) & (maxhash - 1);
  tt_gen[i] = gen;
  tt_key[i] = key;
  tt_dep[i] = dep;
  return false;
}

struct Bitref {
  uint64_t& map;
  int idx;
  Bitref(uint64_t& map, int idx) : map(map), idx(idx) {}
  void operator=(uint64_t num) {  // 0 <= num <= 15
    uint64_t cur = (kBit & (map >> (idx * 4))) ^ num;
    map ^= (cur << (idx * 4));
  }
  bool operator==(int num) const { return (kBit & (map >> (idx * 4))) == num; }
  operator uint64_t() const { return (kBit & (map >> (idx * 4))); }
};

struct Map {
  Map(uint64_t mp) : map(mp) {}
  Map(const Map& oth) : map(oth.map), cnt(oth.cnt), nul(oth.nul) {}
  Map() : map(0) {}
  uint64_t map;
  int cnt = 0;
  int nul = 0;
  Bitref operator[](int idx) { return Bitref(map, idx); }
  bool operator<(const Map& oth) const { return oth.map < map; }
  Map& operator=(const Map&) = default;
  ~Map() = default;
};

const static std::vector<std::pair<int8_t, int8_t>> kNext = {
    {1, 0}, {-1, 0}, {0, 1}, {0, -1}};

static uint8_t grow[kSize], gcol[kSize];
static uint32_t pack[1 << kSize];
Map mp;

static uint8_t distm[kSize][kSize];

void InitDist() {
  for (int i = 1; i < kSize; ++i) {
    for (int pos = 0; pos < kSize; ++pos) {
      int r = (pos >> 2);
      int c = (pos & 3);
      distm[i][pos] = uint8_t(abs(int(grow[i]) - r) + abs(int(gcol[i]) - c));
    }
  }
}

static int8_t gnxt[kSize][4];

static void InitPoint() {
  for (int v = 0; v < kSize; ++v) {
    int r = (v >> 2);
    int c = (v & 3);
    for (int d = 0; d < 4; ++d) {
      int nr = r + kNext[d].first;
      int nc = c + kNext[d].second;
      gnxt[v][d] =
          (0 <= nr && nr < 4 && 0 <= nc && nc < 4) ? (nr << 2) + nc : -1;
    }
  }
}

__attribute__((always_inline)) inline int Razn(uint64_t tile, int npos,
                                               int pos) {
  return int(distm[tile][npos]) - int(distm[tile][pos]);
}

__attribute__((always_inline)) inline uint64_t Getoth(int idx) {
  return (mp.map >> gsh[idx]) & kBit;
}

__attribute__((always_inline)) inline void Movezero(int nul, int nxnul,
                                                    uint64_t num) {
  mp.map ^= (num << gsh[nxnul]);
  mp.map |= (num << gsh[nul]);
}

__attribute__((always_inline)) inline void Undozero(int nul, int nxnul,
                                                    uint64_t num) {
  mp.map ^= (num << gsh[nul]);
  mp.map |= (num << gsh[nxnul]);
}

__attribute__((always_inline)) inline uint16_t RowKey(int idx) {
  return (mp.map >> (idx * kSize)) & kMask;
}

__attribute__((always_inline)) inline uint16_t ColKey(int idx) {
  uint16_t ans = 0;
  ans |= ((mp.map >> ((idx + 0 * 4) * 4)) & kBit) << 0;
  ans |= ((mp.map >> ((idx + 1 * 4) * 4)) & kBit) << 4;
  ans |= ((mp.map >> ((idx + 2 * 4) * 4)) & kBit) << 8;
  ans |= ((mp.map >> ((idx + 3 * 4) * 4)) & kBit) << 12;
  return ans;
}

__attribute__((always_inline)) static inline uint16_t Lcrow(uint16_t key,
                                                            int idx) {
  return ((pack[key] >> (idx * 4)) & kBit);
}

__attribute__((always_inline)) static inline uint16_t Lccol(uint16_t key,
                                                            int idx) {
  return ((pack[key] >> (kSize + idx * 4)) & kBit);
}

static void Initpack() {
  for (int i = 0; i < kSize; ++i) {
    gsh[i] = i * 4;
  }
  for (int i = 1; i < kSize; ++i) {
    grow[i] = (i - 1) / 4;
    gcol[i] = (i - 1) % 4;
  }
  grow[0] = gcol[0] = 0;
  for (int key = 0; key < (1 << kSize); ++key) {
    uint8_t tp[4];
    tp[0] = uint8_t((key >> 0) & kBit);
    tp[1] = uint8_t((key >> 4) & kBit);
    tp[2] = uint8_t((key >> 8) & kBit);
    tp[3] = uint8_t((key >> 12) & kBit);
    uint32_t mask = 0;
    for (int r = 0; r < 4; ++r) {
      int ans = 0;
      for (int i = 0; i < 4; ++i) {
        uint8_t fir = tp[i];
        if (fir == 0 || grow[fir] != r) {
          continue;
        }
        for (int j = i + 1; j < 4; ++j) {
          uint8_t sec = tp[j];
          if (sec == 0 || grow[sec] != r) {
            continue;
          }
          if (gcol[fir] > gcol[sec]) ans += 3;
        }
      }
      mask |= (uint32_t(ans) & kBit) << (r * 4);
    }

    for (int c = 0; c < 4; ++c) {
      int ans = 0;
      for (int i = 0; i < 4; ++i) {
        uint8_t fir = tp[i];
        if (fir == 0 || gcol[fir] != c) {
          continue;
        }
        for (int j = i + 1; j < 4; ++j) {
          uint8_t sec = tp[j];
          if (sec == 0 || gcol[sec] != c) {
            continue;
          }
          if (grow[fir] > grow[sec]) ans += 2;
        }
      }
      mask |= (uint32_t(ans) & kBit) << (kSize + c * 4);
    }
    pack[key] = mask;
  }
}

inline int Conflict() {
  int ans = 0;
  for (int r = 0; r < 4; ++r) {
    uint16_t rk = RowKey(r);
    ans += Lcrow(rk, r);
  }
  for (int c = 0; c < 4; ++c) {
    uint16_t ck = ColKey(c);
    ans += Lccol(ck, c);
  }
  return ans;
}

int Manhunt(Map& mp) {
  int ans = 0;
  for (int i = 0; i < kSize; ++i) {
    if (mp[i] == 0) {
      continue;
    }
    int yy = i / kStr;
    int xx = i % kStr;
    int num = mp[i] - 1;
    int dy = num / kStr;
    int dx = num % kStr;
    ans += abs(dx - xx);
    ans += abs(dy - yy);
  }
  return ans;
}

int Getinv(std::vector<int>& els) {
  Fenwicktree tree(kSize + 1);
  int ans = 0;
  for (size_t i = 0; i < els.size(); ++i) {
    ans += tree.Sum(els[i]);
    tree.Upd(els[i] + 1, 1);
  }
  return ans;
}

int Ev(Map& mp) { return Manhunt(mp); }

char path[kMaxsz];
int curidx = 0;
int start;
int cnt = 0;
int ev;

int Dfs(int8_t prev) {
  if (ev == 0) {
    return 0;
  }
  if (ev + cnt > start) {
    return ev + cnt;
  }
  if (Memo(mp.map, uint8_t(cnt))) return kMax;
  ++mp.cnt;
  int mi = kMax;
  int nul = mp.nul;
  for (int i = 0; i < 4; ++i) {
    if (prev == -1 || i != (prev ^ 1)) {
      int nxnul = gnxt[nul][i];
      if (nxnul < 0) continue;
      int numm = Getoth(nxnul);
      int razn = Razn(numm, nul, nxnul);
      if ((nul >> 2) == (nxnul >> 2)) {
        uint16_t rk = RowKey((nul >> 2));
        uint16_t ck0 = ColKey((nul & 3));
        uint16_t ck1 = ColKey((nxnul & 3));
        razn -= Lcrow(rk, (nul >> 2));
        razn -= Lccol(ck0, (nul & 3));
        razn -= Lccol(ck1, (nxnul & 3));

        mp.nul = nxnul;
        Movezero(nul, nxnul, numm);

        rk = RowKey((nul >> 2));
        ck0 = ColKey((nul & 3));
        ck1 = ColKey((nxnul & 3));
        razn += Lcrow(rk, (nul >> 2));
        razn += Lccol(ck0, (nul & 3));
        razn += Lccol(ck1, (nxnul & 3));
      } else {
        uint16_t ck = ColKey((nul & 3));
        uint16_t rk0 = RowKey((nul >> 2));
        uint16_t rk1 = RowKey((nxnul >> 2));
        razn -= Lccol(ck, (nul & 3));
        razn -= Lcrow(rk0, (nul >> 2));
        razn -= Lcrow(rk1, (nxnul >> 2));

        mp.nul = nxnul;
        Movezero(nul, nxnul, numm);

        ck = ColKey((nul & 3));
        rk0 = RowKey((nul >> 2));
        rk1 = RowKey((nxnul >> 2));
        razn += Lccol(ck, (nul & 3));
        razn += Lcrow(rk0, (nul >> 2));
        razn += Lcrow(rk1, (nxnul >> 2));
      }
      path[curidx++] = i;
      ++cnt;
      ev += razn;
      int nres = Dfs(i);
      ev -= razn;
      --cnt;
      if (nres == 0) {
        return 0;
      }
      --curidx;
      Undozero(nul, nxnul, numm);
      mp.nul = nul;
      mi = std::min(mi, nres);
    }
  }
  return mi;
}

inline void Solve() {
  int pr = Ev(mp) + Conflict();
  ev = pr;
  int curr = 0;
  while (true) {
    ++gen;
    start = pr;
    int temp = Dfs(-1);
    if (temp == 0) {
      std::cout << curidx << '\n';
      for (int i = 0; i < curidx; ++i) {
        if (path[i] == 0) {
          std::cout << 'U';
        } else if (path[i] == 1) {
          std::cout << 'D';
        } else if (path[i] == 2) {
          std::cout << 'L';
        } else if (path[i] == 3) {
          std::cout << 'R';
        }
      }
      break;
    }
    pr = temp;
  }
}

signed main() {
  std::ios::sync_with_stdio(false);
  std::cin.tie(nullptr);
  std::cout.tie(nullptr);
  std::vector<int> eeels;
  for (int i = 0; i < kSize; ++i) {
    int num;
    std::cin >> num;
    mp[i] = num;
    if (num == 0) {
      mp.nul = i;
    } else {
      eeels.emplace_back(num);
    }
  }
  if (Getinv(eeels) % 2 == (1 + (mp.nul / kStr)) % 2) {
    std::cout << "-1\n";
    return 0;
  }
  std::fill(tt_gen, tt_gen + maxhash, 0);
  InitPoint();
  Initpack();
  InitDist();
  Solve();
}
