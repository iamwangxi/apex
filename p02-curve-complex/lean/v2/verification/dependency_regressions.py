"""Reject constructor-hidden S using the actual audit scanners and memory environments."""
import json,os,subprocess
from pathlib import Path

NEGATIVES = ['structure-gate','structure-final','nested-structure-final',
             'inductive-sibling-gate','parameter-final',
             'work-structure-local','work-nested','work-parameter','side-subspec-structure-local',
             'derived-alexander-parameter','derived-lifting-parameter','derived-annulus-parameter','derived-schoenflies-parameter','derived-boundary-parameter']
CONTROLS = ['benign-gate','benign-parameter','benign-local']


def run(root):
    results=root/'verification/results';results.mkdir(parents=True,exist_ok=True)
    records=[];controls=[]
    for case in NEGATIVES+CONTROLS:
        env=os.environ.copy();env['CCREL_DEPENDENCY_CASE']=case
        proc=subprocess.run(['lake','env','lean','verification/DependencyRegression.lean'],
                            cwd=root,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        output=proc.stdout.replace(str(root),'<repo>')
        (results/('dependency-'+case+'.log')).write_text(output)
        if case in NEGATIVES:
            derived_targets={"derived-alexander-parameter":"Topo.PLBigonSurgery.DiskAlexander","derived-lifting-parameter":"Topo.GenusTwoCoverInputs.UnbranchedHomotopyLifting","derived-annulus-parameter":"Topo.GenusTwoInputs.AnnulusIsotopy","derived-schoenflies-parameter":"Topo.StandardSubsurfaceCurves.DiskSchoenflies","derived-boundary-parameter":"Topo.StandardSubsurfaceCurves.BoundaryPreservation"}
            expected='DEPENDENCY_FIXTURE FAIL: '+(derived_targets[case] if case in derived_targets else 'Topo.MarkedSphere.ArcSurgerySideSplit.WholeIntervalMatching' if case.startswith('side-subspec') else 'Topo.MarkedSphere.SurgerySpecifications.NonloopDiskSide' if case.startswith('work') else 'Topo.GenusTwoInputs.TorusSlopes')
            if proc.returncode==0 or expected not in output:
                raise RuntimeError('Dependency regression was not rejected by the scanner: '+case)
            records.append({'case':case,'lean_exit_code':proc.returncode,'lean_status':'FAIL',
                            'expected_rejection':expected,'memory_environment_only':True})
        else:
            if proc.returncode!=0 or 'DEPENDENCY_FIXTURE CONTROL PASS; source environment unchanged' not in output:
                raise RuntimeError('Benign dependency regression failed: '+case)
            controls.append({'case':case,'lean_exit_code':proc.returncode,'lean_status':'PASS'})
    record={'status':'PASS','negative_cases':records,'benign_controls':controls,
            'actual_gate_and_final_scanners':True,'recursive_constructor_fields':True,
            'mutual_inductive_members_and_sibling_constructors':True,'parameter_domains_expanded':True,'local_scanner_work_specs_and_subspecs_in_constructor_fields':True,
            'kernel_checked_fixtures_in_environment_copy':True,'source_environment_unchanged':True}
    (results/'dependency-regressions.json').write_text(json.dumps(record,indent=2)+'\n')
    print('PASS: '+str(len(records))+' memory dependency negatives rejected; '+str(len(controls))+' controls passed.')
    return record

if __name__=='__main__':
    run(Path(__file__).resolve().parents[1])
