#!/usr/bin/env python3
"""Build and audit the clean-room V3 dependency chain in a temporary tree."""

import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
AUDIT_ROOT = Path('/tmp/cleanroom_eft_wave')
NAMESPACE = 'ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure'
MODULES = (
    'NativeFlickerWaveTurnover', 'NativeShadowCollisionCapacity',
    'PartialRoughCofactorBand', 'AdaptiveBankWaveShearBridge', 'ShortCofactorReflection',
    'CubicBankFourFactorExclusion', 'NearSquarePhaseCarry', 'FullSubwavePromotion',
    'AllLaneCofactorCapacity', 'WaveCofactorMeanBalance', 'MacroStripCertificateV3',
    'KuramaWaveGeometryV3', 'KuramaTail9V3Relay', 'NearSourcePhaseEnvelope',
    'PrimeSourcePhaseEnvelope', 'CoupledMiddleModulus', 'MiddleFrameAverage', 'TriangularCarryBound',
    'SmoothedShadowPairing', 'SharedPhysicalCutoff', 'LowPairUnitCredit',
    'ScreenedRotorPairCapacity', 'LeastBankShadowPairing', 'FullProperSourceFold',
    'SignedReciprocalWaveFold', 'OddFiberSinglePrimeCap', 'AdjacentWaveShellReceiver',
    'PhasePortfolioGap', 'SharpFullFrontier', 'LeastPrimePairedFrontier',
    'JointPhasePortfolio', 'ReciprocalFrontierCarry', 'OrderedPrefixMask', 'LeastSourceCutoffTransfer',
    'OrientedCofactorFrontier', 'PromotedPortfolioCapacity', 'QuintetPhysicalDebit',
    'StationaryShiftFrontier', 'WeightedPivotFrontier', 'PivotDensityBalance', 'ReciprocalPivotPairs',
    'PivotAxisExchange', 'CoupledDepthPairBound', 'TransferablePeelCapacity', 'CubicReciprocalPivot',
    'QuarticReciprocalPivot', 'ReciprocalStationaryCarry', 'MaskPrefixCarry', 'ReciprocalPairCollar',
    'HighPivotShortReciprocal', 'ReciprocalDepthMoment', 'ReciprocalSourceCrossing', 'ReciprocalDepthBalance',
    'ReciprocalShortAxisTail', 'ReciprocalPhasePairCarry', 'ReciprocalSignedCredit',
    'ReciprocalLeastPairBalance',
    'ReciprocalSelectivePivot',
    'JointReciprocalPrimePlacement',
    'VaughanTypeTwoCarry',
    'VaughanOwnerHead',
    'VaughanFactorAxes',
    'NewtonFactorialShell', 'QuintetPairReweight', 'VaughanPrefixTransfer', 'PronicSharedLabelCut',
    'OwnerIntervalLift', 'SuccessorBankWeight', 'MarkedCofactorPulse', 'IntervalLabelCredit',
    'MajorityShadowFold',
    'TriprimeWavePayment',
    'DiagonalMarkExtinction',
    'SimplexPairReuse',
    'JointTerminalProjection',
    'SplitWaveMask',
    'TieredIntervalShadow',
    'StaticPowerWave',
    'TerminalSourceTiers',
    'CoupledRungPlacement',
    'ReservedLabelMask',
    'MaskStrikeBoundary',
    'PowerBoundaryTurnover',
    'JointPowerRelease',
    'SquarefreeLaneClocks',
    'SquarefreeLaneSupply',
    'SquarefreeLanePairs',
    'AdjacentWaveSquareCap',
    'SquarefreePrefixGrowth',
    'SquarefreePairContinuance',
    'GrowingSquarefreeRuns',
    'TwoStrikeQuintet',
    'CoupledTerminalGeode',
    'TerminalStrikeBoundary',
    'ShortTerminalReflection',
    'ReciprocalDebit',
    'ReciprocalPriceRungs',
    'IntegerTerminalLedger',
    'FifthFrontierWave',
    'FifthFrontierUpperPairs',
    'CubicPairTransfer',
    'ComplementaryPairWave',
    'JointPairWave',
    'QuintetEdgeLoss',
    'TripleQuotientRecovery',
    'NearestSquareWave',
    'UnliftedPairPromotion',
    'PartialHeadGeode',
    'TransverseHeadPrice',
    'EulerHeadRecursion',
    'MediumOuterQuotient',
    'FirstOwnerPairReserve',
    'SignedHeadStep',
    'LongFutureQuotient',
    'GpfSignedTransfer',
    'GpfPrimeColumns',
    'GpfHeadProjection',
    'GpfCubeCut',
    'GpfTwoAxisSign',
    'ExteriorNewtonPrice', 'ExteriorNewtonColumns', 'ExteriorFactorialRay', 'ExteriorSixTransfer',
    'ExteriorShortProjection', 'ExteriorUnitRecovery',
    'ExteriorDyadicDiagonal', 'ExteriorDyadicWindow',
    'ExteriorHarmonicStrip', 'ExteriorHarmonicCredit',
    'ExteriorBalancedMass', 'ExteriorChargeMatch',
    'ExteriorCrossedRays', 'ExteriorMovingWindow', 'ExteriorJumpSupport', 'ExteriorMovingCredit',
    'ExteriorSixthHorizon',
    'InteriorFrontier', 'InteriorFactorialBalance', 'InteriorReciprocalEdges',
    'InteriorRankWindow', 'InteriorCentralShadow',
    'InteriorPivotBoundary', 'InteriorLayerTransfer',
    'InteriorEvenFaces', 'InteriorLongIntersection', 'InteriorPrimeFloor',
)
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
FORBIDDEN = re.compile(r'\b(?:sorry|admit|omega|decide|native_decide|bv_decide|lia|axiom|maxRecDepth|maxHeartbeats)\b')
REAL_IMPORT = re.compile(r'^(?:public )?import (?:ES_Zeros\b|FiberSpace\b|FiveUP\b|Mathlib\.Analysis\b|\S*\.(?:Complex|Real)\b)', re.M)
DECLARATION = re.compile(r'^(?:noncomputable )?(?:theorem|def|abbrev|structure)\s+([\w.]+)', re.M)


def run(args, env):
    p = subprocess.run(args, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(' '.join(str(arg) for arg in args), flush=True)
    if p.returncode:
        print(p.stdout, end='', flush=True)
        raise SystemExit(p.returncode)
    return p.stdout


def main():
    if 'LEAN_PATH' not in os.environ:
        raise SystemExit('Run under the EFT lake environment using Lean 4.36.0-rc1.')
    AUDIT_ROOT.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix='kurama-v3-', dir=AUDIT_ROOT) as path:
        build = Path(path)
        env = {**os.environ, 'LEAN_PATH': f'{build}:{os.environ["LEAN_PATH"]}'}
        logs = [run(['lean', '--version'], env).strip()]
        declarations = []
        for module in MODULES:
            source = HERE / (module + '.lean')
            code = source.read_text()
            lines = len(code.splitlines())
            assert ('set_option autoImplicit false' in code and lines < 900
                    and not FORBIDDEN.search(code) and not REAL_IMPORT.search(code)
                    and 'open Classical' not in code and 'Classical.propDecidable' not in code), source
            names = DECLARATION.findall(code)
            assert names, source
            declarations.extend(f'{NAMESPACE}.{name}' for name in names)
            olean = build / (module + '.olean')
            stdout = run(['lean', '-D', 'warningAsError=true', '-o', str(olean), str(source.relative_to(ROOT))], env)
            payload = olean.read_bytes()
            # Lean's module format separates proof data from the public export.
            if code.startswith('module\n'):
                assert len(payload) < 200 * 1024, source
            checked = run(['leanchecker', module], env)
            logs.append(f'{module} PASS | {lines} lines | {len(names)} declarations | '
                        f'{len(payload)} olean bytes | SHA-256 {hashlib.sha256(payload).hexdigest()}')
            logs.extend(s.strip() for s in (stdout, checked) if s.strip())
        audit_source = build / 'V3Axioms.lean'
        audit_source.write_text(''.join(f'import {m}\n' for m in MODULES) + '\n' +
                                ''.join(f'#print axioms {d}\n' for d in declarations))
        audit = run(['lean', '-D', 'warningAsError=true', str(audit_source)], env)
        outcomes = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", audit)
        assert {name for name, _ in outcomes} == set(declarations), audit
        assert all(set(re.findall(r'[\w.]+', text)) <= ALLOWED for _, text in outcomes), audit
        logs.append(f'Axiom audit PASS | {len(outcomes)} declarations')
        (HERE / 'kurama_v3_lean_verification.txt').write_text('\n'.join(logs) + '\n\n' + audit)
        print(logs[-1])


if __name__ == '__main__':
    main()
