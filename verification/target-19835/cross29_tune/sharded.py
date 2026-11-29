"""Partition the fixed-coordinate root boxes exactly; use the same acceptance arithmetic."""
import os
from pathlib import Path
import re
import subprocess
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F

def cover(work,threshold,shards):
    p=work/'cube.cpp'
    src=p.read_text()
    old='int main() {'
    assert src.count(old)==1
    src=src.replace(old,'''int main(int argc,char **argv) {
      assert(argc==3); int shard=atoi(argv[1]),shards=atoi(argv[2]);
      assert(shards>0 && shard>=0 && shard<shards);
    ''')
    begin=src.index('  for (int b = 0; b < 5; b++)\n    q.push_back(')
    end=src.index('  // Use the exact outward-rounded target.',begin)
    low=re.search(r'V\((V\(\d+LL,\d+LL\)\.l), 4 \* S\)',src[begin:end])
    assert low
    roots='''  int serial=0;
      auto edge=[](I lo,I hi,int i,int d){return lo+(hi-lo)*i/d;};
      for(int b=0;b<5;b++)for(int iz=0;iz<32;iz++)for(int ia=0;ia<16;ia++)for(int iv=0;iv<16;iv++){
        int k=serial++;
        // Affine permutations alone would assign correlated neighboring tiles to the same core.
        int slot=int((uint64_t(k)*2654435761ULL%4294967296ULL)%shards);
        if(slot!=shard)continue;
        I lo=VMIN;
        V z(edge(zs[b][0],zs[b][1],iz,32),edge(zs[b][0],zs[b][1],iz+1,32));
        V u(edge(S/4,4*S,ia,16),edge(S/4,4*S,ia+1,16));
        V v(edge(lo,4*S,iv,16),edge(lo,4*S,iv+1,16));
        q.push_back({{z,u,v},b,0});
      }
      const long long initial_roots=q.size();
      cerr<<"shard="<<shard<<" initial="<<initial_roots<<endl;
    '''
    src=src[:begin]+roots.replace('VMIN',low[1])+src[end:]
    old_assert='assert(count == 2 * leaves - 5 && worst <= target);'
    assert src.count(old_assert)==1
    src=src.replace(old_assert,'assert(count == 2 * leaves - initial_roots && worst <= target);')
    p.write_text(src)
    exe=work/'tiles.exe'
    subprocess.run(['g++','-std=c++17','-O2','-ftrapv',str(p),'-o',str(exe)],check=True)
    def run(i):
        cmd=subprocess.run([str(exe),str(i),str(shards)],text=True,capture_output=True)
        if cmd.returncode:
            raise ValueError((i,cmd.stdout,cmd.stderr))
        a=re.search(r'shard=(\d+) initial=(\d+)',cmd.stderr)
        b=re.search(r'processed=(\d+) certified_leaves=(\d+).*remaining=0 max_certified_bound=(-?\d+)/(\d+)',cmd.stdout)
        assert a and int(a[1])==i and b
        start,n,l=int(a[2]),int(b[1]),int(b[2]); bound=F(int(b[3]),int(b[4]))
        assert n==2*l-start and bound<=threshold
        print('shard',i,'initial',start,'nodes',n,'leaves',l,'upper',str(bound),flush=True)
        return start,n,l,bound
    with ThreadPoolExecutor(max_workers=shards) as pool:records=list(pool.map(run,range(shards)))
    roots=sum(r[0] for r in records); n=sum(r[1] for r in records);l=sum(r[2] for r in records)
    assert roots==5*32*16*16 and n==2*l-roots
    print('all fixed-point shards passed. roots',roots,'nodes',n,'leaves',l,'largest upper bound',max(r[3] for r in records),flush=True)
