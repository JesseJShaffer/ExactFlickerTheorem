"""Targeted high-address measurements beyond the fixed one-billion cross-check."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import subprocess
import sys
import numpy as np
from seal import check, ROOT
from w3.forecast import interval
from w3_post.run import CONVS, MISS, SPECIES, local_bank, prime_range, records, save

X=10**9
TARGETS=(360,420)
LARGE=(720,840,900,2310,5040)
STRIDE=25*10**9

def run(work):
    seal=check()
    work=Path(work).resolve()
    data=np.memmap(work/'primes.u64',mode='r',dtype='<u8')
    census=json.loads((ROOT/'receipts/census.json').read_bytes())
    fixed=json.loads((ROOT/'receipts/w3_cross.json').read_bytes())
    base={r['A']:r for r in fixed['wave_crossovers_exact']}
    assert all(base[a]['t_crit_b1']==base[a]['t_crit_b2']==MISS for a in TARGETS+LARGE)
    coverage=json.loads((work/'high_coverage.json').read_bytes())
    assert coverage['lo']==X and coverage['seal']==seal
    global_end=coverage['hi']
    config=work/'extension_all_gap_widths.tsv'
    config.write_text(''.join(f'{g} {X} {global_end}\n' for g in range(360,2001,2)))
    previous=int(data[census['prime_count']-1])
    assert previous<X<int(data[census['prime_count']])
    found={};trace=[];total_joins=0;qualifying_joins=0;qualifying_internal=0
    chain=sha256()
    def check_gap(p,q):
        if q-p<360:return
        assert 360<=q-p<=2000 and p<q and p>2 and p%2==q%2==1
        chain.update(f'{p} {q}\n'.encode())
        for a in TARGETS:
            for conv in CONVS:
                shift=int(conv=='1idx')
                t=(p+1-shift+a-1)//a
                lo,hi=interval(a,t,conv)
                assert lo>p and lo-a<=p
                if hi<q and (a,conv) not in found:
                    found[a,conv]=(t,p,q)
    for lo in range(X,global_end+1,STRIDE):
        hi=min(global_end,lo+STRIDE-1)
        raw=subprocess.check_output([str(work/'high'),str(lo),str(hi),str(config)],text=True)
        block_first=block_last=0;blocks=0;rare=0;last_contact=0;first=0
        for line in raw.splitlines():
            tag,i,j,*rest=line.split()
            if tag=='B':
                assert int(i)==blocks
                blocks+=1
                block_first=int(j);block_last=int(rest[0])
                if not block_first:
                    assert block_last==0
                    continue
                if not first:first=block_first
                assert lo<=block_first<=block_last<=hi and previous<block_first
                total_joins+=1
                if block_first-previous>=360:qualifying_joins+=1
                check_gap(previous,block_first)
                previous=block_last
            elif tag=='R':
                assert int(i)<=2000 and block_first<=int(j)<int(j)+int(i)<=block_last
            else:
                assert tag=='C'
                g,p=int(i),int(j)
                assert 360<=g<=2000 and g%2==0 and block_first<=p<p+g<=block_last and last_contact<p
                last_contact=p;rare+=1
                check_gap(p,p+g)
        qualifying_internal+=rare
        trace.append(dict(lo=lo,hi=hi,native_blocks=blocks,first_prime=first,last_prime=previous,qualifying_internal=rare))
        if len(found)==len(TARGETS)*len(CONVS):break
    assert len(found)==4,found
    results=[]
    for a in TARGETS:
        byconv={}
        for conv in CONVS:
            t,p,q=found[a,conv]
            assert prime_range(local_bank(q),p,q)==[p,q]
            lo,hi=interval(a,t,conv)
            assert not prime_range(local_bank(hi),lo,hi)
            killed=records(a,t,conv,data)
            counts=Counter(r['species'] for r in killed)
            byconv[conv]=dict(t_crit=t,endpoints=[lo,hi],gap=[p,q,q-p],phi_slots=len(killed),
               first_owner_source_waves=dict(Counter(r['source_birth_wave'] for r in killed)),
               counts_14={k:counts[k] for k in SPECIES},killed_slots=killed)
        assert byconv['0idx']['t_crit']==byconv['1idx']['t_crit']
        results.append(dict(A=a,conventions=byconv))
    # Latest independent contiguous record sweep has supplied a global upper bound.
    # When only the earlier registry is present, its last verified right endpoint
    # is an exact admissible boundary; the full release replays with the final receipt.
    coverage=json.loads((work/'high_coverage.json').read_bytes())
    allrec=coverage['first_and_repeats']
    if 'records_beyond_last_supplied' in coverage:
        allrec=allrec+coverage['records_beyond_last_supplied']
        end=coverage['hi']
    else:end=sum(allrec[-1][:2])
    max_gap=max(row[1] for row in allrec)
    assert max_gap<min(LARGE)
    edge=prime_range(local_bank(end),end-min(LARGE),end)
    assert edge and end-edge[-1]<min(LARGE)
    no_dead=[]
    for a in LARGE:
        for conv in CONVS:
            shift=int(conv=='1idx')
            max_t=(end-shift+1)//a-1
            assert interval(a,max_t,conv)[1]<=end<interval(a,max_t+1,conv)[1]
            no_dead.append(dict(A=a,convention=conv,waves_including_prefix=max_t+1,
                       last_fully_checked_wave=max_t,last_wave_bounds=list(interval(a,max_t,conv))))
    receipt=dict(seal=seal,evidence_class='POST_OPENING_TARGETED_EXTENSION',
         base_crosscheck_end=X,config_even_widths=[360,2000],scan_domain=[X,trace[-1]['hi']],
         incoming_prime_before_first_high_block=int(data[census['prime_count']-1]),
         contiguous_chunks=trace,total_joins=total_joins,qualifying_joins=qualifying_joins,
         qualifying_internal=qualifying_internal,chronological_gap_sha256=chain.hexdigest(),
         first_dead_extensions=results,global_full_wave_nonobstruction=no_dead,
         full_wave_domain_end=end,last_prime_in_domain=edge[-1],maximum_completed_gap=max_gap,
         final_incomplete_gap_known_composite_addresses=end-edge[-1],
         method='Complete low prefix joined to contiguous high blocks. All sufficiently long block-interior gaps and all block seams evaluated in order. Each winning surrounding gap and each prime-power factorization independently checked.')
    save('w3_targeted_extension.json',receipt)
    print('W3 high aligned first waves',[(r['A'],r['conventions']['1idx']['t_crit']) for r in results],
          'global maximum verified gap',max_gap,'through',end,flush=True)
    return receipt

if __name__=='__main__':run(sys.argv[1])
