"""One independent fit per arm and target. CPU time includes the radius search."""
import csv
from time import process_time
from sampler import HERE, np, build, generated, mnist, model


def cases():
    for seed in range(71401,71409):
        yield 'iid32',seed,generated(32,seed),None,2048
    for name in ('leverage','strong'):
        yield name,71500,generated(32,71500,name),6 if name=='leverage' else None,2048
    yield 'iid48',71600,generated(48,71600),None,1024
    yield 'iid64',71700,generated(64,71700),None,1024
    yield 'wells',71800,model('wells'),None,8192
    for label in ('parity','zero'):
        yield label,71900,mnist(32,label),None,512


def run():
    names = ('dense','shift','sign','cheap','rows','imh')
    with (HERE/'trials.csv').open('w') as stream:
        writer = csv.writer(stream,lineterminator='\n')
        writer.writerow('case seed d n arm budget setup_s production_s returned full tail floor R moves mean0 above0 status'.split())
        for case,seed,(X,y),trim,N in cases():
            for ix in np.random.default_rng([8391,seed]).permutation(len(names)):
                arm = names[ix]
                pre = [case,seed,X.shape[1],len(y),arm,N]
                rng = np.random.default_rng([328940,seed,ix])
                start = process_time()
                try:
                    sampler = build(X,y,arm,trim)
                except (ValueError,np.linalg.LinAlgError,ArithmeticError) as err:
                    result = [process_time()-start,0.,0,0,0,0.,'','','','',str(err)]
                else:
                    setup = process_time()-start
                    start = process_time()
                    x,full,tail = sampler.sample(N,rng)
                    duration = process_time()-start
                    src = getattr(sampler,'src',sampler)
                    w = (x[:,0]-src.center[0])/src.B[0,0]
                    result = [setup,duration,len(w),full,tail,sampler.floor,sampler.R,
                              getattr(sampler,'moves',''),w.mean() if len(w) else '',
                              (w>0).mean() if len(w) else '','ok']
                    del sampler,src
                writer.writerow(pre+result)
                stream.flush()
                print(case,seed,arm,round(result[0],3),round(result[1],3),result[2],result[-1],flush=True)


if __name__ == '__main__':
    run()
