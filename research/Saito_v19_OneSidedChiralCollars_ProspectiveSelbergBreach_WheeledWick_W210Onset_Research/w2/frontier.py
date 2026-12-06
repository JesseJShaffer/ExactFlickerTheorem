"""Full supported-clique certification, fixed normalizations and affine ratio enclosures."""
from forecast import *
OPEN={(2048,1),(4096,1),(4096,2),(8192,1),(8192,2),(32768,6)}
def normed(v,den):
    if not v or v[0]!=den or den<=0:raise ValueError('lambda_1 must equal 1')
    return tuple(v)
def only_constant(j,x):
    mass={}
    for k,p in x.items():
        d=j.dr[k][0]
        if all(d%e for e in j.es[1:]):mass[d]=mass.get(d,0)+p
    return sum((z*F(ln(j.n*j.n)[0]-ln(d)[1],S)for d,z in mass.items()),F(0))
def tables_one(n,b,datasets,tables,discover):
    old=old_standard(n,b);H=hnorm(n,b,tuple(divisor_amp(n,b)[1].values()))
    labels=['p2']+(['b1','p3']if n<=4096 else [])
    components={k:solve(n,b,k,(4,8),datasets[k],False)for k in labels}
    j=Mixed(n,b);std=normed(j.stdv,j.den);store=HERE/'seeds'
    base=store/f'G{n}_{b}.bin';g,x,l,u=j.forecast(std,base,discover)
    primary=g.copy();Hlow=F(g['full_ticks'][0],T);Gup=F(g['full_ticks'][1],T)
    # Projecting a split feasible mass to x_d preserves every old cap and
    # shared resource. Its full unsplit PSD Gram satisfies every parent cut.
    Gup=min(Gup,old[1])
    law=x;scale=F(g['shrink']);best_id=base.name
    alt=store/f'R{n}_{b}.bin';refined=None
    if alt.exists():
        jr=j.canonical();gr,xx,ll,uu=jr.forecast(std,alt,discover);refined=gr
        Gup=min(Gup,uu)
        if ll*F(gr['shrink'])>Hlow:
            Hlow=ll*F(gr['shrink']);law=xx;scale=F(gr['shrink']);best_id=alt.name
    try:
        from cone_plugin import enclose,saturated
    except ModuleNotFoundError as exc:
        if exc.name!='cone_plugin':raise
        enclose=None;saturated=None
    sat=saturated(j,std) if saturated else None
    if sat:Hlow=max(Hlow,F(sat[0]))
    refinement=enclose(j,std) if enclose else None
    if refinement:
        a,c=refinement;Hlow=max(Hlow,F(a));Gup=min(Gup,F(c))
        if Hlow>Gup:raise ArithmeticError('disagreement between independent cone certificates')
    admissible={i:z*scale for i,z in law.items()}
    populations={base.name:x}
    if refined:populations[alt.name]=xx
    extra_cut=store/f'Z{n}_{b}.bin';extra_support=None
    if extra_cut.exists():
        ze=j.canonical();zg,zx,zl,zu=ze.forecast(std,extra_cut,False,with_cone=False)
        Gup=min(Gup,zu);populations[extra_cut.name]=zx
        extra_support={'source':extra_cut.name,'finite_ticks':zg['finite_ticks'],'cuts':zg['explicit_cut_count']}
    face_matrices={};face_proofs=[];floor=only_constant(j,admissible)
    for prefix in ('P','PZ'):
        path=store/f'{prefix}{n}_{b}.bin'
        if path.exists():
            from repair_face import face_price
            den,group_grid,source=unpack(path)
            pl,px,total=face_price(j,std,populations[source],path)
            Hlow=max(Hlow,pl);floor=max(floor,only_constant(j,px))
            face_matrices[path.name]=mixed_matrix(j,px)
            face_proofs.append(dict(file=path.name,underlying=source,groups=len(group_grid),full_blocks=total,lower_tick=ticks(pl)))
    atompath=store/f'K{n}_{b}.bin'
    if atompath.exists():
        from residual_atoms import verify as atom_verify
        kl,kx,kn=atom_verify(j,std,atompath);Hlow=max(Hlow,kl)
        floor=max(floor,only_constant(j,kx));face_matrices[atompath.name]=mixed_matrix(j,kx)
    donor_subset=store/f'Q{n}_{b}.bin'
    if donor_subset.exists():
        from residual_atoms import verify as atom_verify
        ql,qx,qn=atom_verify(j,std,donor_subset);Hlow=max(Hlow,ql);floor=max(floor,only_constant(j,qx))
        if grid(n,b):face_matrices[donor_subset.name]=mixed_matrix(j,qx)
    quota_path=store/f'H{n}_{b}.bin'
    if quota_path.exists():
        from residual_atoms import verify as atom_verify
        hl,hx,hn=atom_verify(j,std,quota_path);Hlow=max(Hlow,hl);floor=max(floor,only_constant(j,hx))
        if grid(n,b):face_matrices[quota_path.name]=mixed_matrix(j,hx)
    rounded_path=store/f'N{n}_{b}.bin'
    if rounded_path.exists()and not atompath.exists():
        from residual_atoms import rounded
        nl,nx,nn=rounded(j,std,rounded_path)
        floor=max(floor,only_constant(j,nx));Hlow=max(Hlow,nl)
        face_matrices[rounded_path.name]=mixed_matrix(j,nx)
    quota_rounded=store/f'NV{n}_{b}.bin'
    if quota_rounded.exists():
        from residual_atoms import rounded
        qvl,qvx,qvn=rounded(j,std,quota_rounded)
        floor=max(floor,only_constant(j,qvx));Hlow=max(Hlow,qvl)
        face_matrices[quota_rounded.name]=mixed_matrix(j,qvx)
    if sat:
        sl,sx=sat;floor=max(floor,only_constant(j,sx))
        face_matrices['saturated']=mixed_matrix(j,sx)
    if Hlow>Gup:raise ArithmeticError('inconsistent supported primal and dual')
    if floor<=0:raise ArithmeticError(('affine floor',n,b))
    # The physical shell contributes at most 2N copies of the constant target feature.
    # Every weighted smooth term is negative and every mixed term is admissible to G.
    axes,global_gram=j.matrices[1,0]
    assert axes==j.es and j.stdv[0]==j.den
    root_cap=min(2*n,sum(j.stdv[k]*j.stdv[l]*z for k,rr in enumerate(global_gram)for l,z in enumerate(rr))//j.den**2)
    upper=1+F(root_cap*ln(n*n)[1],S)/floor
    out=dict(N=n,base=b,within_32=grid(n,b),std_split=primary,refined_std_split=refined,
      combined_full_ticks=directed(Hlow,Gup),compression=directed(Hlow/old[1],min(F(1),Gup/old[0])),
      common_law=best_id,common_law_scale=str(scale),head_basis=j.es,moduli=j.ms,
      affine_floor_ticks=ticks(floor),root_target_cap=root_cap,physical_uniform_upper=str(upper),
      equal_width_units=6*n,cone_scope='all maximal horizon-supported principal cliques on each rail and full unsplit global Gram')
    if b==1:
        from residual_atoms import obstruction
        forced=obstruction(j);out['forced_positive_residual']={'visible_entries':len(forced),'first':forced[0]if forced else None}
    if atompath.exists():
        out['nonzero_rank_one_residual']={'source':atompath.name,'blocks':kn,'lower_tick':ticks(kl)}
    if quota_path.exists():out['pattern_quota_lower']={'source':quota_path.name,'blocks':hn,'lower_tick':ticks(hl)}
    if donor_subset.exists():out['donor_subset_lower']={'source':donor_subset.name,'blocks':qn,'lower_tick':ticks(ql)}
    if rounded_path.exists()and not atompath.exists():
        out['nonzero_residual_rounded']={'source':rounded_path.name,'blocks':nn,'lower_tick':ticks(nl)}
    if quota_rounded.exists():out['quota_rounded']={'source':quota_rounded.name,'blocks':qvn,'lower_tick':ticks(qvl)}
    if sat:out['saturated_lower_tick']=ticks(sat[0])
    if face_proofs:out['repaired_faces']=face_proofs
    if extra_support:out['extra_cut_upper']=extra_support
    if refinement:out['independent_cone_refinement']=directed(F(a),F(c))
    track={}
    if grid(n,b):
        candidates={}
        D=store/f'D{n}_{b}.bin';O=store/f'O{n}_{b}.bin';B=store/f'{n}_{b}_p2_4-8opt.bin'
        if D.exists() and O.exists() and B.exists():
            v=unpack(D);normed(v,1<<24);jo=j.canonical()
            og,ox,ol,ou=jo.forecast(v,O,discover);ob,op=solve(n,b,'p2',(4,8),datasets['p2'],False,vector=v,suffix='opt')
            osat=saturated(jo,v) if saturated else None
            if osat:
                og['saturated_lower_tick']=ticks(osat[0]);og['full_ticks'][0]=max(og['full_ticks'][0],og['saturated_lower_tick'])
            independent=enclose(jo,v) if enclose else None
            if independent:
                al,au=independent
                og['independent_full_ticks']=directed(F(al),F(au))
                og['full_ticks']=[max(og['full_ticks'][0],ticks(F(al))),min(og['full_ticks'][1],-ticks(-F(au)))]
            candidates=dict(direction=v,g=og,b=ob)
        if not candidates and n>=16384:
            trial=store/f'A{n}_{b}.bin'
            if trial.exists():v=unpack(trial)
            elif discover:
                v=propose_vector(j,prepare_gradient(n,b,datasets['p2'],components['p2'][1],j),x,j.stdv);pack(trial,v)
            else:raise FileNotFoundError(trial)
            if list(v)!=list(j.stdv):
                normed(v,1<<24)
                # Existing nonnegative dual prices stay valid after repricing every
                # changed objective column and paying the residual at its own cap.
                ob=project_dual(n,b,'p2',(4,8),datasets['p2'],v,components['p2'][1])
                _,ul,uh=j.compact(v,None,base.with_suffix('.compact'),False)
                out['alternative_repriced']={'direction':v,'budget':ob,'G_upper':-ticks(-uh),
                    'certified_ratio_lower':ticks(F(ob['budget_abs_ticks'][0],T)/uh)}
        out['candidate']=candidates
        more={}
        second=store/f'E{n}_{b}.bin'
        if second.exists():
            extra_v=unpack(second);normed(extra_v,1<<26)
            je=j.canonical();extra_g,_,_,_=je.forecast(extra_v,store/f'GE{n}_{b}.bin',False)
            extra_b,_=solve(n,b,'p2',(4,8),datasets['p2'],False,vector=extra_v,suffix='search')
            more=dict(direction=extra_v,g=extra_g,b=extra_b);out['searched_candidate']=more
        # A feasible head law majorizes the minimized B quadratic at every selector.
        # The common allocation minorizes the maximized G for every selector.
        out['common_G_lower_190']=mixed_matrix(j,admissible)
        gmats={best_id:out['common_G_lower_190']}
        if candidates and osat:
            gmats['saturated_alternate']=mixed_matrix(jo,osat[1])
            out['alternate_saturated_G_lower_190']=gmats['saturated_alternate']
        if candidates:
            gmats[O.name]=mixed_matrix(jo,{i:v1*F(og['shrink'])for i,v1 in ox.items()})
        mats=[head_matrix(n,b,j.es,datasets[k][3],components[k][1])for k in labels]
        con=compose_upper(j,mats,law,{'shrink':str(scale)})
        if refinement:
            from cone_plugin import path_for
            import gzip
            witness=json.loads(gzip.decompress(path_for(j,std).read_bytes()));sc=1<<witness['bits']
            xp={i:F(int(z),sc)for i,z in enumerate(witness['x'])if int(z)}
            gm=mixed_matrix(j,xp);out['independent_G_lower_190']=gm
            candidates_upper=[generalized_upper(m,gm) for m in mats]
            con=[min(t for t in (aa,cc)if t is not None)if aa is not None or cc is not None else None for aa,cc in zip(con,candidates_upper)]
        for name,gm in face_matrices.items():
            gmats[name]=gm
            altup=[generalized_upper(m,gm)for m in mats]
            con=[min(t for t in (aa,cc)if t is not None)if aa is not None or cc is not None else None for aa,cc in zip(con,altup)]
        if face_matrices:out['repaired_G_lower_190']=list(face_matrices.values())
        commonfile=store/f'C{n}_{b}.bin'
        if commonfile.exists():
            from common import reprice
            witness=reprice(j,commonfile);gm=mixed_matrix(j,witness)
            common=[generalized_upper(m,gm)for m in mats]
            if any(u is not None for u in common):
                con=[min(t for t in (a,c) if t is not None) if a is not None or c is not None else None for a,c in zip(con,common)]
                out['additional_common_law']=commonfile.name
                out['additional_G_lower_190']=gm
                gmats[commonfile.name]=gm
        blend=store/f'J{n}_{b}.bin'
        if blend.exists():
            from law_mix import rep
            ub=rep(n,b,datasets['p2'],gmats,blend);con[0]=min(con[0],ub)if con[0] is not None else ub
            out['joint_convex_law_upper']=str(ub)
        adaptive=store/f'U{n}_{b}.bin'
        if adaptive.exists():
            from law_mix import rep
            bound=rep(n,b,datasets['p2'],gmats,adaptive)
            con[0]=min(con[0],bound)if con[0] is not None else bound
            out['adaptive_common_law_upper']=str(bound)
        broad=store/f'UY{n}_{b}.bin'
        if broad.exists():
            from law_mix import rep,exact_mix
            _,keys,_,counts=unpack(broad)
            limit=rep(n,b,datasets['p2'],gmats,broad)
            con[0]=min(con[0],limit)if con[0] is not None else limit
            out['global_mixture_upper']=str(limit)
            out['global_mixture_G_lower_rational']=[sum(counts),exact_mix([gmats[key]for key in keys],counts)]
        paired=store/f'UV{n}_{b}.bin'
        if paired.exists():
            from law_mix import rep,exact_mix
            from residual_atoms import verify as reprice_atoms
            _,keys,_,counts=unpack(paired)
            for key in keys:
                if key in gmats:continue
                if not key.startswith(f'V{n}_{b}_'):raise ArithmeticError('unknown mixed witness')
                _,source_law,_=reprice_atoms(j,std,store/key)
                gmats[key]=mixed_matrix(j,source_law)
            limit=rep(n,b,datasets['p2'],gmats,paired);con[0]=min(con[0],limit)if con[0] is not None else limit
            num=exact_mix([gmats[key]for key in keys],counts)
            out['paired_G_lower_rational']=[sum(counts),num]
            out['paired_common_law_upper']=str(limit)
        responsive=store/f'UW{n}_{b}.bin'
        if responsive.exists():
            from law_mix import rep,exact_mix
            from residual_atoms import rounded,verify as reprice_atoms
            _,keys,_,counts=unpack(responsive)
            for key in keys:
                if key in gmats:continue
                if key.startswith(f'Dmix{n}_{b}_'):
                    _,law0,_=rounded(j,std,store/key)
                elif key.startswith(f'V{n}_{b}_'):
                    _,law0,_=reprice_atoms(j,std,store/key)
                else:raise ArithmeticError('unknown supported response')
                gmats[key]=mixed_matrix(j,law0)
            limit=rep(n,b,datasets['p2'],gmats,responsive)
            con[0]=min(con[0],limit)if con[0] is not None else limit
            out['responsive_common_law_upper']=str(limit)
            out['responsive_G_lower_rational']=[sum(counts),exact_mix([gmats[key]for key in keys],counts)]
        for position,kind in enumerate(labels[1:],1):
            # Every one-sided 4N atom is present on each equal-width 6N collar.
            # Equalities, rail admissibility, objective and denominator coincide.
            # Thus one pair of laws that excludes all selectors for 4N also
            # excludes all selectors on each larger donor support.
            assert collar(n,kind)[0]<=collar(n,'p2')[0] and collar(n,kind)[1]>=collar(n,'p2')[1]
            if con[0] is not None:
                con[position]=min(con[position],con[0]) if con[position]is not None else con[0]
            control=store/f'UCT{n}_{b}_{kind}.bin'
            if control.exists():
                from law_mix import rep
                u=rep(n,b,datasets[kind],gmats,control)
                con[position]=min(con[position],u) if con[position] is not None else u
        for k,uu in zip(labels,con):
            row,p=components[k];blo,bhi=[F(q,T)for q in row['budget_abs_ticks']];lower=blo/Gup
            selected='standard';gap=blo-Gup;selected_g=directed(Hlow,Gup)
            selected_finite=g['finite_ticks'];fixed_ratio_hi=bhi/Hlow
            if candidates:
                opt_row=candidates['b'] if k=='p2' else project_dual(n,b,k,(4,8),datasets[k],v,p)
                optblo=F(opt_row['budget_abs_ticks'][0],T);optg=F(candidates['g']['full_ticks'][1],T)
                if optblo/optg>lower:
                    lower=optblo/optg;selected=D.name;gap=optblo-optg
                    selected_g=candidates['g']['full_ticks'];selected_finite=candidates['g']['finite_ticks']
                    fixed_ratio_hi=F(opt_row['budget_abs_ticks'][1],max(1,selected_g[0])) if selected_g[0]>0 else F(opt_row['budget_abs_ticks'][1],T)/floor
            if more and k=='p2':
                eg=extra_g['full_ticks'];eb=extra_b['budget_abs_ticks'];newlo=F(eb[0],eg[1])
                if newlo>lower:
                    lower=newlo;selected=second.name;gap=F(eb[0]-eg[1],T)
                    selected_g=eg;selected_finite=extra_g['finite_ticks']
                    fixed_ratio_hi=F(eb[1],max(1,eg[0])) if eg[0]>0 else F(eb[1],T)/floor
            up=min(upper,uu) if uu else upper
            if len(j.es)==1:
                # At fixed lambda_1=1 the feasible selector is unique.
                up=min(up,bhi/Hlow)
            assert lower<=up
            track[k]=dict(sel=selected,fixed_G_ticks=selected_g,fixed_finite_G_ticks=selected_finite,fixed_ratio=directed(lower,fixed_ratio_hi),global_ratio=directed(lower,up),common_law_upper=str(uu)if uu is not None else None,
                integer_prime_floor=max(0,ceildiv(gap.numerator*S,gap.denominator*ln(n*n)[1])),
                verdict='CERTIFIED_ABOVE' if lower>1 else 'CERTIFIED_BELOW' if up<1 else 'OPEN')
    out['tracks']=track
    if n<=512 and b in (6,30):out['uniform_minorant']=uniform_test(n,b,datasets['p2'],False)
    f4=None
    if (n,b)in OPEN:
        f4=dict(N=n,base=b,global_physical_ratio_ticks=[track['p2']['global_ratio'][0],-ticks(-upper)],
          lower_source='one-sided B minimization on a support superset',upper_source='constant head floor plus the strictly supported standard-square bound on target count',sealed_before_truth=True)
    return out,f4
def gtables(n,folder,discover=False):
    # Only proof inputs are read. Separate post software reads physical samples.
    datasets={k:design(n,k,(4,8))for k in ['p2']+(['b1','p3']if n<=4096 else [])}
    rows=[];opening=[]
    for b in BASE:
        row,f=tables_one(n,b,datasets,None,discover);rows.append(row)
        if f:opening.append(f)
    return rows,opening
