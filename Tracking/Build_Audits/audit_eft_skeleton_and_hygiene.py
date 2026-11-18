#!/usr/bin/env python3
"""
audit_eft_skeleton_and_hygiene.py
Automated DAG, Quarantine, SHA-256 Baseline & Zero-Forbidden-Token Audit
for the ExactFlickerTheorem Clean-Room Kernel (v1.0).
"""
from __future__ import annotations

import argparse
from collections import deque
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Dict, List, Set, Tuple

EFT_ROOT = Path(__file__).resolve().parents[2]
TRACKING_DIR = EFT_ROOT / "Tracking"
BUILD_AUDITS_DIR = TRACKING_DIR / "Build_Audits"

# Complete 118-module DAG: (stage_num, stage_name, module_name, direct_imports, quarantined)
MODULES_118: List[Tuple[int, str, str, List[str], bool]] = [
    # Stage 1: Topologies (15)
    (1, "Topologies", "Topologies.Domains.NaturalNumbers", ["Mathlib.Topology.Order", "Mathlib.Data.Finset.Basic"], False),
    (1, "Topologies", "Topologies.Domains.PvenDomains", ["Topologies.Domains.NaturalNumbers", "Mathlib.Data.Nat.Prime.Basic"], False),
    (1, "Topologies", "Topologies.Domains.ExactExponentDomains_PrimeEx", ["Topologies.Domains.PvenDomains"], False),
    (1, "Topologies", "Topologies.Domains.RealNumbers", ["Topologies.Domains.NaturalNumbers", "Mathlib.Topology.Instances.Real"], True),
    (1, "Topologies", "Topologies.PureBaseN", ["Topologies.Domains.NaturalNumbers"], False),
    (1, "Topologies", "Topologies.AbsorbersNeutralElementsAndExclusions", ["Topologies.Domains.ExactExponentDomains_PrimeEx"], False),
    (1, "Topologies", "Topologies.ArithmeticTopologies", ["Topologies.PureBaseN", "Topologies.AbsorbersNeutralElementsAndExclusions"], False),
    (1, "Topologies", "Topologies.ModularTopologies", ["Topologies.ArithmeticTopologies"], False),
    (1, "Topologies", "Topologies.GeometricTopologies", ["Topologies.PureBaseN", "Topologies.Domains.ExactExponentDomains_PrimeEx"], False),
    (1, "Topologies", "Topologies.CoordinateGridTopology", ["Topologies.ModularTopologies", "Topologies.GeometricTopologies"], False),
    (1, "Topologies", "Topologies.ModularSignatures", ["Topologies.ModularTopologies", "Topologies.GeometricTopologies"], False),
    (1, "Topologies", "Topologies.PrimeModularSignatures", ["Topologies.ModularSignatures", "Topologies.Domains.PvenDomains"], False),
    (1, "Topologies", "Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard", ["Topologies.CoordinateGridTopology", "Topologies.ArithmeticTopologies"], False),
    (1, "Topologies", "Topologies.FiveUP_19UPSpace", ["Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard", "Topologies.PrimeModularSignatures"], False),
    (1, "Topologies", "Topologies.ComplexExtensionTopology", ["Topologies.Domains.RealNumbers", "Topologies.ModularTopologies"], True),

    # Stage 2: PrimePulseGenerator (5)
    (2, "PrimePulseGenerator", "PrimePulseGenerator.PrimePulseGeneratorSource", ["Topologies.Domains.PvenDomains", "Topologies.PureBaseN"], False),
    (2, "PrimePulseGenerator", "PrimePulseGenerator.FactorialPrimorialGeneratorSource", ["Topologies.Domains.PvenDomains", "Topologies.ModularTopologies"], False),
    (2, "PrimePulseGenerator", "PrimePulseGenerator.PrimeKnowledgeRules", ["PrimePulseGenerator.PrimePulseGeneratorSource", "Topologies.GeometricTopologies"], False),
    (2, "PrimePulseGenerator", "PrimePulseGenerator.PrimeWavePulseGeneratorSource", ["PrimePulseGenerator.PrimeKnowledgeRules", "Topologies.ModularTopologies"], False),
    (2, "PrimePulseGenerator", "PrimePulseGenerator.FTDMPrimeSourceGenerator", [
        "PrimePulseGenerator.PrimePulseGeneratorSource",
        "PrimePulseGenerator.PrimeWavePulseGeneratorSource",
        "PrimePulseGenerator.FactorialPrimorialGeneratorSource",
        "Topologies.CoordinateGridTopology",
    ], False),

    # Stage 3: ExactSpecies (13)
    (3, "ExactSpecies", "ExactSpecies.PrimeEX.PrimeExDefinitions", ["Topologies.Domains.ExactExponentDomains_PrimeEx", "PrimePulseGenerator.PrimePulseGeneratorSource"], False),
    (3, "ExactSpecies", "ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers", ["ExactSpecies.PrimeEX.PrimeExDefinitions", "Topologies.AbsorbersNeutralElementsAndExclusions"], False),
    (3, "ExactSpecies", "ExactSpecies.PrimeEX.DehydratingPrimeEx", ["ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers"], False),
    (3, "ExactSpecies", "ExactSpecies.PrimeEX.RehydratingPrimeEx", ["ExactSpecies.PrimeEX.DehydratingPrimeEx"], False),
    (3, "ExactSpecies", "ExactSpecies.PvenDefinitions", ["Topologies.Domains.PvenDomains", "Topologies.CoordinateGridTopology", "PrimePulseGenerator.FTDMPrimeSourceGenerator"], False),
    (3, "ExactSpecies", "ExactSpecies.RSC_canonicalDefinitions", ["ExactSpecies.PrimeEX.RehydratingPrimeEx", "ExactSpecies.PvenDefinitions"], False),
    (3, "ExactSpecies", "ExactSpecies.ExactSpecies_canonicalDefinitions", ["ExactSpecies.RSC_canonicalDefinitions"], False),
    (3, "ExactSpecies", "ExactSpecies.PseudoRSC_canonicalDefinitions", ["ExactSpecies.RSC_canonicalDefinitions", "Topologies.GeometricTopologies"], False),
    (3, "ExactSpecies", "ExactSpecies.PseudoExactSpeciesDefinitions", ["ExactSpecies.PseudoRSC_canonicalDefinitions", "ExactSpecies.ExactSpecies_canonicalDefinitions"], False),
    (3, "ExactSpecies", "ExactSpecies.FourRailPrimeSpecies", ["ExactSpecies.ExactSpecies_canonicalDefinitions", "Topologies.PrimeModularSignatures"], False),
    (3, "ExactSpecies", "ExactSpecies.SixRail_EvenSpecies", ["ExactSpecies.FourRailPrimeSpecies", "ExactSpecies.PrimeEX.RehydratingPrimeEx"], False),
    (3, "ExactSpecies", "ExactSpecies.Catalan.CatalanWeightingFunctions", ["ExactSpecies.ExactSpecies_canonicalDefinitions", "Topologies.ModularSignatures"], False),
    (3, "ExactSpecies", "ExactSpecies.Catalan.AdditionalCatalan", [
        "ExactSpecies.Catalan.CatalanWeightingFunctions",
        "ExactSpecies.PseudoExactSpeciesDefinitions",
        "PrimePulseGenerator.PrimeWavePulseGeneratorSource",
    ], False),

    # Stage 4: FlickerWaveform (15)
    (4, "FlickerWaveform", "FlickerWaveform.PrefixCoset_Definition", ["Topologies.ModularTopologies", "PrimePulseGenerator.PrimeWavePulseGeneratorSource"], False),
    (4, "FlickerWaveform", "FlickerWaveform.WaveSegmentDefinition", ["FlickerWaveform.PrefixCoset_Definition", "Topologies.CoordinateGridTopology"], False),
    (4, "FlickerWaveform", "FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse", ["FlickerWaveform.PrefixCoset_Definition", "PrimePulseGenerator.FactorialPrimorialGeneratorSource"], False),
    (4, "FlickerWaveform", "FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse", ["FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse", "Topologies.GeometricTopologies"], False),
    (4, "FlickerWaveform", "FlickerWaveform.VariableAnchor", ["FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse", "FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse"], False),
    (4, "FlickerWaveform", "FlickerWaveform.NumberLine_ObstructionDensity_Bisection", [
        "FlickerWaveform.WaveSegmentDefinition",
        "FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse",
        "ExactSpecies.ExactSpecies_canonicalDefinitions",
        "ExactSpecies.PseudoExactSpeciesDefinitions",
    ], False),
    (4, "FlickerWaveform", "FlickerWaveform.PrimeFlicker_Definitions", ["FlickerWaveform.NumberLine_ObstructionDensity_Bisection", "ExactSpecies.PvenDefinitions"], False),
    (4, "FlickerWaveform", "FlickerWaveform.PrimeWavePulseFlickerBridge", ["FlickerWaveform.PrimeFlicker_Definitions", "PrimePulseGenerator.FTDMPrimeSourceGenerator"], False),
    (4, "FlickerWaveform", "FlickerWaveform.ExactSpeciesBridge", [
        "FlickerWaveform.PrimeFlicker_Definitions",
        "ExactSpecies.ExactSpecies_canonicalDefinitions",
        "ExactSpecies.PseudoExactSpeciesDefinitions",
        "ExactSpecies.Catalan.AdditionalCatalan",
    ], False),
    (4, "FlickerWaveform", "FlickerWaveform.ExactFlicker", ["FlickerWaveform.PrimeWavePulseFlickerBridge", "FlickerWaveform.ExactSpeciesBridge"], False),
    (4, "FlickerWaveform", "FlickerWaveform.Evolution.FibonacciGearTransitions", ["FlickerWaveform.ExactFlicker", "ExactSpecies.Catalan.AdditionalCatalan"], False),
    (4, "FlickerWaveform", "FlickerWaveform.Evolution.LucasLimiters", ["FlickerWaveform.Evolution.FibonacciGearTransitions", "Topologies.PureBaseN"], False),
    (4, "FlickerWaveform", "FlickerWaveform.Evolution.PseudoFibonacciGearTransitions", ["FlickerWaveform.Evolution.FibonacciGearTransitions", "ExactSpecies.PseudoExactSpeciesDefinitions"], False),
    (4, "FlickerWaveform", "FlickerWaveform.Evolution.PseudoLucasLimiters", ["FlickerWaveform.Evolution.PseudoFibonacciGearTransitions", "FlickerWaveform.Evolution.LucasLimiters"], False),
    (4, "FlickerWaveform", "FlickerWaveform.Evolution.PnPlusOneFlickerEvolution", [
        "FlickerWaveform.Evolution.LucasLimiters",
        "FlickerWaveform.Evolution.PseudoLucasLimiters",
        "FlickerWaveform.VariableAnchor",
    ], False),

    # Stage 5: FTDM_Orthogonal_WaveModulator (16)
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation", [
        "FlickerWaveform.ExactFlicker",
        "FlickerWaveform.Evolution.PnPlusOneFlickerEvolution",
        "ExactSpecies.ExactSpecies_canonicalDefinitions",
        "Topologies.CoordinateGridTopology",
    ], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation", ["FTDM_Orthogonal_WaveModulator.BurauGapRepresentation", "ExactSpecies.PseudoExactSpeciesDefinitions"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.CosetTensorBridge", [
        "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation",
        "FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation",
        "FlickerWaveform.PrefixCoset_Definition",
    ], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor", [
        "FTDM_Orthogonal_WaveModulator.CosetTensorBridge",
        "FlickerWaveform.Evolution.LucasLimiters",
        "FlickerWaveform.Evolution.PseudoLucasLimiters",
    ], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor", ["FTDM_Orthogonal_WaveModulator.TimeDivisionGapMultiplexor"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge", ["FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor", "PrimePulseGenerator.FTDMPrimeSourceGenerator"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.ExactRSCBridge", ["FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor", "ExactSpecies.RSC_canonicalDefinitions"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.PseudoRSCBridge", ["FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor", "ExactSpecies.PseudoRSC_canonicalDefinitions"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform", ["FTDM_Orthogonal_WaveModulator.ExactRSCBridge", "FTDM_Orthogonal_WaveModulator.PrimeWavePulseFrequencyBridge"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform", ["FTDM_Orthogonal_WaveModulator.PseudoRSCBridge", "FlickerWaveform.Evolution.PseudoLucasLimiters"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.FTDMWaveform", ["FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform", "FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler", ["FTDM_Orthogonal_WaveModulator.FTDMWaveform", "PrimePulseGenerator.PrimePulseGeneratorSource"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope", ["FTDM_Orthogonal_WaveModulator.Experimental.PrimePulseWaveSampler", "ExactSpecies.PrimeEX.RehydratingPrimeEx"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster", ["FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope", "ExactSpecies.FourRailPrimeSpecies"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster", ["FTDM_Orthogonal_WaveModulator.Experimental.PrimeEX_oscilloscope", "FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform"], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet", [
        "FTDM_Orthogonal_WaveModulator.Experimental.PrimeLike_Raster",
        "FTDM_Orthogonal_WaveModulator.Experimental.PseudoPrimeLike_Raster",
    ], False),

    # Stage 6: LimitsAndBounds (17)
    (6, "LimitsAndBounds", "LimitsAndBounds.CompositeKnowledgeRules", ["FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet", "PrimePulseGenerator.PrimeKnowledgeRules"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.LPFownershipRules", ["LimitsAndBounds.CompositeKnowledgeRules", "ExactSpecies.PvenDefinitions"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PseudoLPFownershipRules", ["LimitsAndBounds.LPFownershipRules", "ExactSpecies.PseudoExactSpeciesDefinitions"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.GPFownershipRules", ["LimitsAndBounds.CompositeKnowledgeRules", "ExactSpecies.RSC_canonicalDefinitions"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PseudoGPFownershipRules", ["LimitsAndBounds.GPFownershipRules", "LimitsAndBounds.PseudoLPFownershipRules"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.UniversalModularRestrictions", ["LimitsAndBounds.CompositeKnowledgeRules", "Topologies.ModularSignatures"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.LocalModularRestrictions", ["LimitsAndBounds.UniversalModularRestrictions", "FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.UniversalExactSpeciesDensities", ["LimitsAndBounds.GPFownershipRules", "LimitsAndBounds.PseudoGPFownershipRules"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeProgressionPnPlusOneRules", [
        "PrimePulseGenerator.PrimeKnowledgeRules",
        "FlickerWaveform.ExactFlicker",
        "FlickerWaveform.Evolution.PnPlusOneFlickerEvolution",
    ], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimorialProgressionPnPlusOneRules", [
        "LimitsAndBounds.PrimeProgressionPnPlusOneRules",
        "LimitsAndBounds.LocalModularRestrictions",
        "FlickerWaveform.Evolution.PnPlusOneFlickerEvolution",
    ], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence", ["LimitsAndBounds.LPFownershipRules", "LimitsAndBounds.LocalModularRestrictions"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover", ["LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence", "LimitsAndBounds.GPFownershipRules"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer", ["LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence", "LimitsAndBounds.PrimeProgressionPnPlusOneRules"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.MaxNextPrimeGap", ["LimitsAndBounds.GPFownershipRules", "LimitsAndBounds.UniversalExactSpeciesDensities"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity", ["LimitsAndBounds.PrimeGaps.MaxNextPrimeGap", "LimitsAndBounds.LPFownershipRules"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator", ["LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity", "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation"], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.FibonacciGapGrowthRate_Placeholder", [], False),  # replaced immediately below
]

# Fix entry 81 cleanly with exact module path LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate
MODULES_118[-1] = (
    6,
    "LimitsAndBounds",
    "LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate",
    ["LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator", "FlickerWaveform.Evolution.LucasLimiters"],
    False,
)

MODULES_118.extend([
    # Stage 7: Operations (16)
    (7, "Operations", "Operations.ReciprocityRules.ReciprocityRules", ["Topologies.GeometricTopologies", "LimitsAndBounds.GPFownershipRules"], False),
    (7, "Operations", "Operations.ReciprocityRules.ReciprocalRules", ["Operations.ReciprocityRules.ReciprocityRules", "LimitsAndBounds.PrimeProgressionPnPlusOneRules"], False),
    (7, "Operations", "Operations.ReciprocityRules.ModularComplementRules", ["Operations.ReciprocityRules.ReciprocityRules", "Topologies.ModularTopologies"], False),
    (7, "Operations", "Operations.ReciprocityRules.ComplexReciprocalRules", ["Operations.ReciprocityRules.ReciprocityRules", "Topologies.ComplexExtensionTopology"], True),
    (7, "Operations", "Operations.OMC.OMC5iBER_Definition", ["Operations.ReciprocityRules.ModularComplementRules", "LimitsAndBounds.LPFownershipRules"], False),
    (7, "Operations", "Operations.OMC.OMCsubgroupDefinitions", ["Operations.OMC.OMC5iBER_Definition", "FlickerWaveform.PrefixCoset_Definition"], False),
    (7, "Operations", "Operations.OMC.QuotientWaveShearCRT", ["Operations.OMC.OMCsubgroupDefinitions", "Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard"], False),
    (7, "Operations", "Operations.OMC.OMCBitwiseOperations", ["Operations.OMC.QuotientWaveShearCRT"], False),
    (7, "Operations", "Operations.OMC.OMCPairwiseOperations", ["Operations.OMC.OMCBitwiseOperations", "LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence"], False),
    (7, "Operations", "Operations.OMC.O_5iBER_Topology_Extension", ["Operations.OMC.OMCPairwiseOperations", "Topologies.CoordinateGridTopology"], False),
    (7, "Operations", "Operations.MUR.MURminWindowRules", ["Operations.OMC.OMCPairwiseOperations", "LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer"], False),
    (7, "Operations", "Operations.MUR.MURmaxWindowRules", ["Operations.MUR.MURminWindowRules", "LimitsAndBounds.UniversalExactSpeciesDensities"], False),
    (7, "Operations", "Operations.MUR.MURVariableWindowRules", ["Operations.MUR.MURmaxWindowRules", "Operations.OMC.O_5iBER_Topology_Extension"], False),
    (7, "Operations", "Operations.MUR.MURWaveSymmetricSumRules", ["Operations.MUR.MURVariableWindowRules", "Topologies.PureBaseN"], False),
    (7, "Operations", "Operations.MUR.MURsummation", ["Operations.MUR.MURWaveSymmetricSumRules", "LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate"], False),
    (7, "Operations", "Operations.OvercomingSelbergParity", [
        "Operations.OMC.QuotientWaveShearCRT",
        "Operations.MUR.MURsummation",
        "LimitsAndBounds.PrimeGaps.MaxNextPrimeGap",
    ], False),

    # Stage 8: Goldbach (17)
    (8, "Goldbach", "Goldbach.limits.EvenToMidpointRelationships", ["ExactSpecies.SixRail_EvenSpecies", "Operations.MUR.MURmaxWindowRules"], False),
    (8, "Goldbach", "Goldbach.limits.EvenToPrimeComplementRelationships", ["Goldbach.limits.EvenToMidpointRelationships", "LimitsAndBounds.Shield_AntiShield.BilateralShieldCoalescence"], False),
    (8, "Goldbach", "Goldbach.limits.MidpointToPrimeComplementRelationships", ["Goldbach.limits.EvenToPrimeComplementRelationships", "Operations.MUR.MURVariableWindowRules"], False),
    (8, "Goldbach", "Goldbach.limits.PrimeToPrimeComplementRelationships", ["Goldbach.limits.MidpointToPrimeComplementRelationships", "Operations.OMC.QuotientWaveShearCRT"], False),
    (8, "Goldbach", "Goldbach.limits.PureNDyadicPrimeSupply", ["Goldbach.limits.MidpointToPrimeComplementRelationships"], False),
    (8, "Goldbach", "Goldbach.limits.FibonacciAndEulerRelationships", [
        "Goldbach.limits.PureNDyadicPrimeSupply",
        "LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate",
        "ExactSpecies.Catalan.CatalanWeightingFunctions",
    ], False),
    (8, "Goldbach", "Goldbach.GoldbachEvenSpecies", ["ExactSpecies.SixRail_EvenSpecies", "Goldbach.limits.PrimeToPrimeComplementRelationships"], False),
    (8, "Goldbach", "Goldbach.ValidGoldbachEvenRules", ["Goldbach.GoldbachEvenSpecies", "Operations.MUR.MURminWindowRules"], False),
    (8, "Goldbach", "Goldbach.CountercaseGoldbachRules", ["Goldbach.ValidGoldbachEvenRules", "LimitsAndBounds.Shield_AntiShield.AntiShieldCountercaseCover"], False),
    (8, "Goldbach", "Goldbach.SemiprimeWitness", ["Goldbach.GoldbachEvenSpecies", "Topologies.PureBaseN"], False),
    (8, "Goldbach", "Goldbach.SemiprimeWitnessLock", ["Goldbach.SemiprimeWitness", "Operations.OvercomingSelbergParity"], False),
    (8, "Goldbach", "Goldbach.SecantParabola", ["Goldbach.SemiprimeWitnessLock", "Operations.ReciprocityRules.ReciprocityRules"], False),
    (8, "Goldbach", "Goldbach.CayleyTrianglesPyelotomy", ["Goldbach.SecantParabola", "Operations.ReciprocityRules.ModularComplementRules"], False),
    (8, "Goldbach", "Goldbach.OtherLocalLawsAndLimits", ["Goldbach.CayleyTrianglesPyelotomy", "LimitsAndBounds.Shield_AntiShield.ThreePrimeHorizonPincer"], False),
    (8, "Goldbach", "Goldbach.FubiniCellTranspose6dPlacement", [
        "Goldbach.OtherLocalLawsAndLimits",
        "Goldbach.limits.FibonacciAndEulerRelationships",
        "Operations.MUR.MURsummation",
        "Operations.OvercomingSelbergParity",
    ], False),
    (8, "Goldbach", "Goldbach.ExactFlickerGeneralizedGoldbachBinary", [
        "FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet",
        "FlickerWaveform.ExactFlicker",
        "Goldbach.FubiniCellTranspose6dPlacement",
        "Goldbach.CountercaseGoldbachRules",
        "Operations.OvercomingSelbergParity",
    ], False),
    (8, "Goldbach", "Goldbach.TernaryCrossover", ["Goldbach.ExactFlickerGeneralizedGoldbachBinary"], False),

    # Parked Side Capstone: TwinPrimes (4)
    (9, "TwinPrimes", "TwinPrimes.TwinWaveFunctions", ["FTDM_Orthogonal_WaveModulator.FTDMPulseLocalSet", "Topologies.PrimeModularSignatures"], False),
    (9, "TwinPrimes", "TwinPrimes.TwinReciprocalSegmentReduction", ["TwinPrimes.TwinWaveFunctions", "Operations.ReciprocityRules.ReciprocalRules"], False),
    (9, "TwinPrimes", "TwinPrimes.TwinMod24ParityExclusion", ["TwinPrimes.TwinReciprocalSegmentReduction", "LimitsAndBounds.UniversalModularRestrictions"], False),
    (9, "TwinPrimes", "TwinPrimes.TwinSegmentRelayAndBisection", [
        "TwinPrimes.TwinMod24ParityExclusion",
        "Operations.OMC.QuotientWaveShearCRT",
        "Operations.OvercomingSelbergParity",
        "FlickerWaveform.NumberLine_ObstructionDensity_Bisection",
    ], False),
])

PINNED_BASELINE_SHA256: Dict[str, str] = {
    "lakefile.toml": "32936a2c4e2be75c49e574ae15041d5a850a9554919ab1ed393709fde73396a2",
    "lake-manifest.json": "aaa894096aa8f56d01766f66003ffa6c3c72a8983994f40741faee94be8be7bb",
    "lean-toolchain": "9387b82b68652509fde6b2b4c61210a71fcc4b68b65d02f025414e000d47b567",
    "InitialIntendedStructureNotes.txt": "7d1ecb08a307603c625967234ccf22ee9a880ee5fa750bd0079515f77265f35f",
    "ExactSpecies/PrimeEvenSubfamilies.MD": "29c25993724cec9d9c75462664d45686faedce9f4f227379f19c316120e142c2",
    "Topologies/AbsorbersNeutralElementsAndExclusions.leanholder": "68016e07613aac14396caabe51f7d93bda7749c7122da49d302e5518f4c71064",
    "ExactSpecies/ExactSpecies_canonicalDefinitions.leanholder": "2f83238ac35173f72993d91ea85c74de6648f905337f0bc7306c73eff277b61d",
    "ExactSpecies/PseudoExactSpeciesDefinitions.leanholder": "742c5750bf01e8f8364a53babe93c9e27959846b3e4301cfbcc20fbb5af03e24",
    "ExactSpecies/FourRailPrimeSpecies.leanholder": "3847a32598b620095f7c801c70e815946b1b661aa5e571d43065e8c3f7fdc557",
    "ExactSpecies/SixRail_EvenSpecies.leanholder": "9fd2c9aa6f2bcb1b7e5ebe06c3d1b20c7caa7fa643788a4ec88e7405c7e5b2c2",
    "FlickerWaveform/ExactFlicker.leanholder": "c96f4097429556abf4d65480aab994825e57caea5c415aed9a44bf58d1a6e76e",
}


def strip_lean_comments_and_strings(src: str) -> str:
    out: List[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            i += 1
        elif depth > 0:
            if src[i : i + 2] == "/-":
                depth += 1
                i += 2
            elif src[i : i + 2] == "-/":
                depth -= 1
                i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        else:
            if src[i : i + 2] == "/-":
                depth = 1
                i += 2
                out.append(" ")
            elif src[i : i + 2] == "--":
                while i < n and src[i] != "\n":
                    i += 1
            elif src[i] == '"':
                in_str = True
                i += 1
                out.append(" ")
            else:
                out.append(src[i])
                i += 1
    return "".join(out)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_audit(write_json: bool = False) -> Dict[str, object]:
    errors: List[str] = []
    warnings: List[str] = []

    if len(MODULES_118) != 118:
        errors.append(f"Expected 118 modules in crosswalk, got {len(MODULES_118)}")

    mod_map: Dict[str, Tuple[int, str, List[str], bool]] = {}
    for stg_num, stg_name, mod, imps, quar in MODULES_118:
        if mod in mod_map:
            errors.append(f"Duplicate module in crosswalk: {mod}")
        mod_map[mod] = (stg_num, stg_name, imps, quar)

    # 1. Check 1-to-1 parity against .leanholder / .lean files on disk
    bad_case = [
        str(p.relative_to(EFT_ROOT))
        for p in EFT_ROOT.rglob("*.Leanholder")
        if ".lake" not in p.parts and "_a_NOTES" not in p.parts
    ]
    if bad_case:
        errors.append(f"Uppercase .Leanholder files found: {bad_case}")

    disk_stubs: Set[str] = set()
    disk_leans: Set[str] = set()
    for p in EFT_ROOT.rglob("*"):
        if ".lake" in p.parts or "_a_NOTES" in p.parts or "Tracking" in p.parts or not p.is_file():
            continue
        rel = p.relative_to(EFT_ROOT)
        if p.suffix == ".leanholder":
            disk_stubs.add(".".join(rel.with_suffix("").parts))
        elif p.suffix == ".lean":
            disk_leans.add(".".join(rel.with_suffix("").parts))

    expected_mods = set(mod_map.keys())
    present_mods = disk_stubs | disk_leans
    missing_on_disk = sorted(expected_mods - present_mods)
    extra_on_disk = sorted(present_mods - expected_mods)
    both_stub_and_lean = sorted(disk_stubs & disk_leans)
    if missing_on_disk:
        errors.append(f"Crosswalk modules missing on disk: {missing_on_disk}")
    if extra_on_disk:
        errors.append(f"Unmapped .leanholder/.lean files on disk: {extra_on_disk}")
    if both_stub_and_lean:
        warnings.append(f"Modules with both .lean and .leanholder present: {both_stub_and_lean}")

    # 2. Check import resolution, monotonic stage DAG & Kahn topological sort
    indegree: Dict[str, int] = {m: 0 for m in mod_map}
    dependents: Dict[str, List[str]] = {m: [] for m in mod_map}
    for mod, (stg_num, _, imps, _) in mod_map.items():
        for imp in imps:
            if imp.startswith("Mathlib."):
                continue
            if imp not in mod_map:
                errors.append(f"Module {mod} imports unknown module {imp}")
                continue
            imp_stg = mod_map[imp][0]
            if imp_stg > stg_num and stg_num != 9:
                errors.append(f"Stage inversion: {mod} (Stage {stg_num}) imports {imp} (Stage {imp_stg})")
            indegree[mod] += 1
            dependents[imp].append(mod)

    q = deque(sorted(m for m, deg in indegree.items() if deg == 0))
    topo_order: List[str] = []
    while q:
        cur = q.popleft()
        topo_order.append(cur)
        for nxt in sorted(dependents[cur]):
            indegree[nxt] -= 1
            if indegree[nxt] == 0:
                q.append(nxt)
    if len(topo_order) != len(mod_map):
        cyclic = sorted(set(mod_map) - set(topo_order))
        errors.append(f"Import cycle detected among: {cyclic}")

    # 3. Verify R/C quarantine isolation
    quarantined_mods = {m for m, info in mod_map.items() if info[3]}
    for m, (_, _, _, is_q) in mod_map.items():
        if is_q:
            continue
        # BFS upstream
        seen: Set[str] = set()
        stack = list(mod_map[m][2])
        while stack:
            u = stack.pop()
            if u.startswith("Mathlib.") or u in seen:
                continue
            seen.add(u)
            if u in quarantined_mods:
                errors.append(f"Quarantine leak: discrete module {m} transitively imports {u}")
            elif u in mod_map:
                stack.extend(mod_map[u][2])

    # 4. Check lakefile.toml staging when 0 .lean files exist
    lakefile_txt = (EFT_ROOT / "lakefile.toml").read_text(encoding="utf-8")
    if len(disk_leans) == 0 and 'defaultTargets = []' not in lakefile_txt:
        errors.append("lakefile.toml must keep defaultTargets = [] while 0 .lean files are active")

    # 5. Audit any active .lean files for forbidden tokens & required headers
    for mod in sorted(disk_leans):
        lean_path = EFT_ROOT / (mod.replace(".", "/") + ".lean")
        raw = lean_path.read_text(encoding="utf-8")
        masked = strip_lean_comments_and_strings(raw)
        if not re.search(r"(?m)^\s*module\b", masked):
            errors.append(f"{mod}: missing `module` header")
        if "set_option autoImplicit false" not in masked:
            errors.append(f"{mod}: missing `set_option autoImplicit false`")
        if "@[expose] public section" not in masked:
            errors.append(f"{mod}: missing `@[expose] public section`")
        for bad_tok in ("omega", "sorry", "admit", "decide", "native_decide"):
            if re.search(rf"\b{bad_tok}\b", masked):
                errors.append(f"{mod}: forbidden token `{bad_tok}` found in executable code")
        if re.search(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", masked):
            errors.append(f"{mod}: forbidden custom `axiom` declaration found")

    # 6. Check baseline SHA-256 hashes on unactivated stubs & config files
    hash_status: Dict[str, Dict[str, object]] = {}
    for rel_str, expected_hash in PINNED_BASELINE_SHA256.items():
        fpath = EFT_ROOT / rel_str
        if not fpath.exists():
            errors.append(f"Baseline file missing: {rel_str}")
            continue
        actual_hash = sha256_file(fpath)
        ok = actual_hash == expected_hash
        hash_status[rel_str] = {"expected": expected_hash, "actual": actual_hash, "match": ok}
        if not ok:
            errors.append(f"SHA-256 mismatch on {rel_str}: expected {expected_hash}, got {actual_hash}")

    stage_counts: Dict[str, int] = {}
    for _, stg_name, _, _, _ in MODULES_118:
        stage_counts[stg_name] = stage_counts.get(stg_name, 0) + 1

    report: Dict[str, object] = {
        "version": "1.0",
        "kernel_root": str(EFT_ROOT),
        "passed": len(errors) == 0,
        "total_crosswalk_modules": len(MODULES_118),
        "main_backbone_modules": sum(1 for s, *_ in MODULES_118 if s <= 8),
        "parked_twin_primes_modules": sum(1 for s, *_ in MODULES_118 if s == 9),
        "quarantined_rc_modules": sorted(quarantined_mods),
        "active_lean_modules": len(disk_leans),
        "leanholder_stubs_on_disk": len(disk_stubs),
        "acyclic_dag_verified": len(topo_order) == len(MODULES_118),
        "rc_quarantine_verified": not any("Quarantine leak" in e for e in errors),
        "stage_counts": stage_counts,
        "errors": errors,
        "warnings": warnings,
        "baseline_sha256_checks": hash_status,
    }

    if write_json:
        crosswalk_json = {
            "version": "1.0",
            "date": "2026-11-17",
            "total_modules": len(MODULES_118),
            "main_backbone_modules": 114,
            "parked_twin_primes_modules": 4,
            "authoritative_stage3_4_spec": "ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf",
            "modules": [
                {
                    "index": idx,
                    "stage": stg_num,
                    "folder": stg_name,
                    "module": mod,
                    "stub_path": mod.replace(".", "/") + ".leanholder",
                    "direct_public_imports": imps,
                    "quarantined_rc": quar,
                }
                for idx, (stg_num, stg_name, mod, imps, quar) in enumerate(MODULES_118, start=1)
            ],
        }
        (TRACKING_DIR / "Crosswalk_Ledger_v1.json").write_text(
            json.dumps(crosswalk_json, indent=2) + "\n", encoding="utf-8"
        )
        tracker_json = {
            "version": "1.0",
            "date": "2026-11-17",
            "toolchain": (EFT_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "default_targets_staged_empty": True,
            "total_modules": 118,
            "active_lean_modules": len(disk_leans),
            "stage_counts": stage_counts,
            "enforced_laws": [
                "LAW-1: Single Prime Carrier via FTDMPrimeSourceGenerator Set.ext weld",
                "LAW-2: GUARD-44 No CRT-Alone / Mandatory Wave-Shear-Lighthouse & Residual Quotient (Q, r)",
                "LAW-3: Cardinal Location & Symmetric Gap Retention on Normal + Pseudo Species (IdeasConvoContinued.pdf)",
                "LAW-4: Strict Pure-N/Q Spine with RealNumbers & ComplexExtensionTopology Quarantined",
                "LAW-5: Zero omega, sorry, admit, decide, native_decide, or custom axiom under Lean 4.36 module",
            ],
            "pinned_baseline_sha256": PINNED_BASELINE_SHA256,
        }
        (TRACKING_DIR / "Theory_Tracker_v1.json").write_text(
            json.dumps(tracker_json, indent=2) + "\n", encoding="utf-8"
        )
        (BUILD_AUDITS_DIR / "baseline_audit_v1.json").write_text(
            json.dumps(report, indent=2) + "\n", encoding="utf-8"
        )

    return report


def main() -> None:
    parser = argparse.ArgumentParser(description="Audit ExactFlickerTheorem 118-module DAG & hygiene")
    parser.add_argument("--write-json", action="store_true", help="Write Crosswalk/Tracker/Audit v1 JSON files")
    args = parser.parse_args()
    rep = run_audit(write_json=args.write_json)
    print(
        f"ExactFlickerTheorem Audit v1.0: passed={rep['passed']} | "
        f"modules={rep['total_crosswalk_modules']} (backbone={rep['main_backbone_modules']}, "
        f"twin={rep['parked_twin_primes_modules']}) | "
        f"stubs={rep['leanholder_stubs_on_disk']} | active_lean={rep['active_lean_modules']} | "
        f"DAG_acyclic={rep['acyclic_dag_verified']} | RC_quarantine={rep['rc_quarantine_verified']}"
    )
    if rep["errors"]:
        for err in rep["errors"]:
            print(f"  ERROR: {err}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
