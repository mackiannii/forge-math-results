#include <cassert>
#include <cmath>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using Clause = std::vector<int>;

void require(bool ok) { if (!ok) { std::cerr << "invalid input or proof\n"; std::exit(1); } }
size_t check(std::string cnf) {
  std::ifstream input(cnf), proof(cnf + ".trim.lrat");
  std::string kind, format, line;
  int vars, count;
  require(bool(input >> kind >> format >> vars >> count) && kind == "p" && format == "cnf" && vars > 0);
  std::vector<Clause> db(1);
  std::vector<char> alive(1, false);
  int x;
  for (int id = 1; id <= count; ++id) {
    Clause clause;
    while (true) { require(bool(input >> x)); if (!x) break; require(std::abs(x) <= vars); clause.push_back(x); }
    db.push_back(std::move(clause)); alive.push_back(true);
  }
  require(!(input >> x));
  bool refuted = false;
  size_t steps=0;
  while (std::getline(proof,line)) {
    std::istringstream row(line);
    int id; require(bool(row >> id)); row >> std::ws;
    if (row.peek()=='d') { row.get(); while(true) { require(bool(row >> x)); if (!x) break; require(x>0 && x<int(alive.size()) && alive[x]); alive[x]=false; } continue; }
    require(id>=int(db.size()));
    Clause proposed;
    std::vector<int> val(vars+1, 0);
    while (true) { require(bool(row >> x)); if (!x) break; int v=std::abs(x); require(v<=vars); int f=x>0?-1:1; require(val[v]==0 || val[v]==f); val[v]=f; proposed.push_back(x); }
    bool conflict=false;
    while (true) {
      int hint; require(bool(row >> hint)); if (!hint) break;
      require(!conflict && hint>0 && hint<int(alive.size()) && alive[hint]);
      int last=0;
      for (int lit: db[hint]) {
        int a=val[std::abs(lit)] * (lit>0?1:-1);
        require(a<=0);
        if (!a) { require(!last || last==lit); last=lit; }
      }
      if (last) val[std::abs(last)]=last>0?1:-1; else conflict=true;
    }
    require(conflict && !(row >> x));
    if (proposed.empty()) refuted=true;
    db.resize(id+1); alive.resize(id+1,false); db[id]=std::move(proposed); alive[id]=true; ++steps;
  }
  require(refuted); return steps;
}
int main(int argc,char **argv) { size_t total=0; for(int i=1;i<argc;++i) {size_t n=check(argv[i]); std::cout << argv[i] << " " << n << std::endl; total+=n;} std::cout << "total " << total << std::endl; }
