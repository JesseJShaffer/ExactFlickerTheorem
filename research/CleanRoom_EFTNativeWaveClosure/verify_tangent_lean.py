#!/usr/bin/env python3
"""Rebuild in a temporary tree. --incremental requires the prior checked objects."""
import argparse
import hashlib
import os
import re
import tempfile
from verify_kurama_v3_lean import (HERE,ROOT,MODULES,run,ALLOWED,FORBIDDEN,REAL_IMPORT,
    DECLARATION,NAMESPACE,AUDIT_ROOT)

PRIOR=('InsideTripleFold','InsideRankProjection','InsidePrimeFrame',
       'InsideQuintetStar','InsideFreeTerminal','InsideQuotientGrid','InsideColumnFold',
       'InsidePivotColumns')

MODULES=MODULES+PRIOR
PIVOTS=('PivotCommonBand', 'PivotEdgeExchange', 'PivotEdgeFloor', 'PivotShortExpense', 'PivotEarnedFaces', 'PivotClippedFrame', 'PivotPortGeometry', 'PivotPortIdentity', 'PivotPortFrame', 'PivotCubePartner', 'PivotPortMatching', 'PivotPrefixReflection', 'PivotPrefixSlot')

MODULES=MODULES+PIVOTS
ADDED=('OccurrenceCubicShadow', 'OccurrenceRungBudget', 'OccurrenceExtremalPair', 'OccurrenceFrameFloor', 'OccurrenceFlickerSignature', 'OccurrenceRetainedPivot', 'FoldedPortHorizon', 'FoldedPortCollar', 'FoldedPortFloor', 'FoldedCollarRanks', 'FoldedDisjointPairs', 'FoldedRetainedFloor', 'CollarOctaveMass', 'CollarMaskCarry', 'CollarCofactorMask', 'CollarPairProjection', 'CollarDyadicBudget', 'CollarUniformScale', 'CollarUniformFloor')

MODULES=MODULES+ADDED
ADDED=('TaperedPhasePulse', 'TaperedDivisorMass', 'TaperedRayBalance', 'TaperedSupply', 'TaperedSourceExchange', 'TaperedLeastPair', 'TaperedWaveFloor', 'TaperedLanePulse', 'TaperedLaneBalance', 'TaperedLaneSupply', 'TaperedLaneDebit', 'TaperedCosetFloor')

MODULES=MODULES+ADDED
ADDED=('HarmonicFlickerLabel', 'HarmonicBowError', 'HarmonicPivotStep', 'HarmonicMirror', 'HarmonicOddFold', 'HarmonicMaskFamily', 'HarmonicMaskCount', 'HarmonicMaskSplit', 'HarmonicMaskAverage', 'HarmonicPhysicalFold', 'HarmonicUniformCharge', 'HarmonicCenterProduct', 'HarmonicPrefixMass', 'HarmonicPrimeTerminal', 'HarmonicTerminalBudget', 'HarmonicResidualFloor')

MODULES=MODULES+ADDED
ADDED=('CubeMaskPartner', 'CubeMaskCarry', 'CubeNewtonPrefix', 'CubeNewtonMass', 'CubeBandMass', 'CubeBandWindow', 'CubeBandCarry', 'CubeBandTotal', 'CubeResidualFloor', 'CubeCutChoice')

MODULES=MODULES+ADDED
ADDED=('RotationReturn', 'RotationCycle', 'RotationBend', 'RotationCover', 'RotationPacking', 'RotationScale', 'RotationCarry', 'RotationEndpoints', 'RotationCell', 'RotationMasks', 'RotationDoubleMask', 'RotationTerminal', 'RotationBinary', 'RotationBudget', 'RotationPromotion', 'RotationFloor')

MODULES=MODULES+ADDED
ADDED=('RepeatSquareBands', 'RepeatSquareFibers', 'RepeatSquareCut', 'RepeatHeightStep', 'RepeatDyadicCharge', 'RepeatPivotCharge', 'RepeatRankPartition', 'RepeatOctavePrice', 'RepeatSignedClip', 'RepeatBirthHorizon', 'RepeatGeometricPrice', 'RepeatAdaptiveClass', 'ConductorCubicSum', 'ConductorSquarePulse', 'ConductorScaleBudget', 'ConductorExchange', 'ConductorTriangle', 'ConductorPrimeSupply', 'ConductorJoinedFloor', 'ConductorResidual', 'ConductorChoice')

MODULES=MODULES+ADDED
ADDED=('PackedPulseCounts', 'PackedSquareUnion', 'PackedSquarePotential', 'PackedSquareTotal', 'PackedLabelCut', 'PackedCenteredRead', 'PackedSmallLabels', 'PackedOuterPrime', 'PackedOuterRead', 'PackedOuterBudget', 'PackedScope', 'PackedClip', 'PackedTerminal', 'PackedInterior', 'PackedResidual', 'PackedFloor',)

MODULES=MODULES+ADDED
ADDED=('DualPivot', 'DualRange', 'DualCrossing', 'DualLabels', 'DualSigned', 'DualWitness', 'DualShared', 'DualOuter', 'DualClip', 'DualFloor', 'DualIndex', 'DualPair', 'DualRuler', 'DualRecurrence', 'DualChain', 'DualLayer', 'DualSplit', 'DualEvenProducts', 'DualSkipped', 'DualTight', 'DualPhysical', 'DualFrontier',)

MODULES=MODULES+ADDED
ADDED=('LiftedRay', 'LiftedCenter', 'LiftedTriangle', 'LiftedScale', 'LiftedTerminal', 'LiftedCell', 'LiftedBand', 'LiftedCube', 'LiftedProduct', 'LiftedSigns', 'LiftedDepth', 'LiftedWide', 'LiftedHalf', 'LiftedLabels', 'LiftedDenominator', 'LiftedOuterCell', 'LiftedOuterBank', 'LiftedAllocation', 'LiftedShape', 'LiftedFloor',)

MODULES=MODULES+ADDED
ADDED=('MatchedBond', 'MatchedSlope', 'MatchedTriple', 'MatchedCredit', 'MatchedRead', 'MatchedBank', 'MatchedThree', 'MatchedFour', 'MatchedDivisors', 'MatchedBand', 'MatchedWindow', 'MatchedOuter', 'MatchedMask', 'MatchedPower', 'MatchedClear', 'MatchedRepeat', 'MatchedInteriorRepeat', 'MatchedInThree', 'MatchedInside', 'MatchedOne', 'MatchedDue', 'MatchedShape', 'MatchedFloor',)

MODULES=MODULES+ADDED
ADDED=('QuadFace', 'QuadStar', 'QuadHeight', 'QuadFour', 'QuadShort', 'QuadDepth', 'QuadProjection', 'QuadPulse', 'QuadTriangle', 'QuadTranspose', 'QuadNewton', 'QuadCount', 'QuadSigma', 'QuadMean', 'QuadCell', 'QuadFaceGain', 'QuadGain', 'QuadPrimeMass', 'QuadLower', 'QuadPrimeRay', 'QuadRayBill', 'QuadVisible', 'QuadBank', 'QuadGate', 'QuadSlope', 'QuadReset', 'QuadRelay', 'QuadArity', 'QuadLocal', 'QuadDual', 'QuadComplete', 'QuadHorizon', 'QuadShape',)

MODULES=MODULES+ADDED
ADDED=('TangentBracket', 'TangentArc', 'TangentShort', 'TangentBand', 'TangentExceptions', 'TangentResidue', 'TangentCycle', 'TangentShift', 'TangentCarry', 'TangentMask', 'TangentLabel', 'TangentTensor', 'TangentPrice', 'TangentPlacement', 'TangentChain', 'TangentCount', 'TangentTerminal', 'TangentDebit', 'TangentFloor',)

def verify(build,reuse):
    env=dict(os.environ)
    env['LEAN_PATH']=str(build)+':'+env['LEAN_PATH']
    old=(HERE/'quad_lean_verification.txt').read_text().splitlines()
    logs=[run(['lean','--version'],env).strip()]
    assert '4.36.0-rc1' in logs[0] and old[0]==logs[0]
    names=[]
    for i,module in enumerate(MODULES+ADDED):
        src=HERE/(module+'.lean')
        code=src.read_text()
        lines=len(code.splitlines())
        assert 'set_option autoImplicit false' in code and lines<900
        assert not FORBIDDEN.search(code) and not REAL_IMPORT.search(code)
        assert 'open Classical' not in code and 'Classical.propDecidable' not in code
        ns=DECLARATION.findall(code)+re.findall(r'^instance\s+([\w.]+)',code,re.M)
        assert not re.search(r'^instance\s+\(',code,re.M)
        assert ns
        names.extend(f'{NAMESPACE}.{s}' for s in ns)
        obj=build/(module+'.olean')
        fresh=not reuse or module in ADDED
        if fresh:
            compile_log=run(['lean','-D','warningAsError=true','-o',str(obj),str(src.relative_to(ROOT))],env)
            kernel_log=run(['leanchecker',module],env)
            assert not compile_log.strip() and not kernel_log.strip()
        data=obj.read_bytes()
        if code.startswith('module\n'):
            assert len(data)<200*1024
        row=(f'{module} PASS | {lines} lines | {len(ns)} declarations | '
             f'{len(data)} olean bytes | SHA-256 {hashlib.sha256(data).hexdigest()}')
        if not fresh:
            assert row==old[1+i]
        logs.append(row)
    query=build/'TangentAxioms.lean'
    query.write_text(''.join(f'import {s}\n' for s in MODULES+ADDED)+'\n'+
                     ''.join(f'#print axioms {s}\n' for s in names))
    txt=run(['lean','-D','warningAsError=true',str(query)],env)
    results=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",txt)
    assert len(names)==len(results) and set(names)=={s for s,_ in results}
    assert all(set(re.findall(r'[\w.]+',s))<=ALLOWED for _,s in results)
    logs.append(f'Axiom audit PASS | {len(results)} declarations')
    (HERE/'tangent_lean_verification.txt').write_text('\n'.join(logs)+'\n\n'+txt)
    print(len(logs)-2,logs[-1])

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--incremental',action='store_true')
    args=parser.parse_args()
    AUDIT_ROOT.mkdir(exist_ok=True)
    if args.incremental:
        verify(AUDIT_ROOT/'next_checkpoint',True)
    else:
        with tempfile.TemporaryDirectory(prefix='tangent-',dir=AUDIT_ROOT) as path:
            verify(AUDIT_ROOT/path,False)
if __name__=='__main__':
    main()










