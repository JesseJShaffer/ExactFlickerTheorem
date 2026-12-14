#!/usr/bin/env python3
"""
audit_eft_skeleton_and_hygiene.py
Automated DAG, Quarantine, Canonical Namespace, SHA-256 Baseline, Freeze Gate,
AxiomAudit Dedup, Pure-Discrete Classical Guardrail, Research Debt Ratchet &
Zero-Forbidden-Token Audit for the ExactFlickerTheorem Clean-Room Kernel (v1.17.0).
"""
from __future__ import annotations

import argparse
from collections import deque
from datetime import datetime, timezone
import hashlib
import json
from pathlib import Path
import re
import sys
import tomllib
from typing import Dict, List, Optional, Set, Tuple

EFT_ROOT = Path(__file__).resolve().parents[2]
TRACKING_DIR = EFT_ROOT / "Tracking"
BUILD_AUDITS_DIR = TRACKING_DIR / "Build_Audits"
SPECSHEETS_DIR = TRACKING_DIR / "Specsheets"

# Complete 145-module DAG (v1.13.1): (stage_num, stage_name, module_name, direct_imports, quarantined)
MODULES_145: List[Tuple[int, str, str, List[str], bool]] = [
    # Stage 1: Topologies (15)
    (1, "Topologies", "Topologies.Domains.NaturalNumbers", [
        "Mathlib.Topology.Order",
        "Mathlib.Data.Finset.Basic",
        "Mathlib.Order.Interval.Finset.Nat",
        "Mathlib.Data.Finset.Prod",
        "Mathlib.Data.Finset.Sort",
        "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
        "Mathlib.Algebra.Order.Field.Rat",
        "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.Ring",
        "Mathlib.Tactic.NormNum",
    ], False),
    (1, "Topologies", "Topologies.Domains.PvenDomains", [
        "Topologies.Domains.NaturalNumbers",
        "Mathlib.Data.Nat.Prime.Basic",
        "Mathlib.Algebra.Squarefree.Basic",
        "Mathlib.Tactic.NormNum.Prime",
    ], False),
    (1, "Topologies", "Topologies.Domains.ExactExponentDomains_PrimeEx", ["Topologies.Domains.PvenDomains"], False),
    (1, "Topologies", "Topologies.Domains.RealNumbers", [
        "Topologies.Domains.NaturalNumbers",
        "Mathlib.Topology.Instances.Real.Lemmas",
        "Mathlib.Analysis.Real.Sqrt",
    ], True),
    (1, "Topologies", "Topologies.PureBaseN", ["Topologies.Domains.NaturalNumbers"], False),
    (1, "Topologies", "Topologies.AbsorbersNeutralElementsAndExclusions", ["Topologies.Domains.ExactExponentDomains_PrimeEx"], False),
    (1, "Topologies", "Topologies.ArithmeticTopologies", ["Topologies.PureBaseN", "Topologies.AbsorbersNeutralElementsAndExclusions"], False),
    (1, "Topologies", "Topologies.ModularTopologies", ["Topologies.ArithmeticTopologies", "Mathlib.Data.Nat.Totient"], False),
    (1, "Topologies", "Topologies.GeometricTopologies", ["Topologies.PureBaseN", "Topologies.Domains.ExactExponentDomains_PrimeEx"], False),
    (1, "Topologies", "Topologies.CoordinateGridTopology", ["Topologies.ModularTopologies", "Topologies.GeometricTopologies"], False),
    (1, "Topologies", "Topologies.ModularSignatures", ["Topologies.ModularTopologies", "Topologies.GeometricTopologies"], False),
    (1, "Topologies", "Topologies.PrimeModularSignatures", ["Topologies.ModularSignatures", "Topologies.Domains.PvenDomains"], False),
    (1, "Topologies", "Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard", ["Topologies.CoordinateGridTopology", "Topologies.ArithmeticTopologies"], False),
    (1, "Topologies", "Topologies.FiveUP_19UPSpace", ["Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard", "Topologies.PrimeModularSignatures"], False),
    (1, "Topologies", "Topologies.ComplexExtensionTopology", [
        "Topologies.Domains.RealNumbers",
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.ModularTopologies",
        "Mathlib.Basic.Complex.Basic",
    ], True),

    # Stage 2: PrimePulseGenerator (5)
    (2, "PrimePulseGenerator", "PrimePulseGenerator.PrimePulseGeneratorSource", ["Topologies.Domains.PvenDomains", "Topologies.PureBaseN"], False),
    (2, "PrimePulseGenerator", "PrimePulseGenerator.FactorialPrimorialGeneratorSource", ["Topologies.Domains.PvenDomains", "Topologies.ModularTopologies"], False),
    (2, "PrimePulseGenerator", "PrimePulseGenerator.PrimeKnowledgeRules", ["PrimePulseGenerator.PrimePulseGeneratorSource", "Topologies.GeometricTopologies"], False),
    (2, "PrimePulseGenerator", "PrimePulseGenerator.PrimeWavePulseGeneratorSource", [
        "PrimePulseGenerator.PrimeKnowledgeRules",
        "Topologies.ModularTopologies",
        "Mathlib.Algebra.Polynomial.Eval.Defs",
    ], False),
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
    (3, "ExactSpecies", "ExactSpecies.RSC_canonicalDefinitions", [
        "ExactSpecies.PrimeEX.RehydratingPrimeEx",
        "ExactSpecies.PvenDefinitions",
        "Mathlib.Algebra.MvPolynomial.Monad",
    ], False),
    (3, "ExactSpecies", "ExactSpecies.ExactSpecies_canonicalDefinitions", [
        "ExactSpecies.RSC_canonicalDefinitions",
        "Mathlib.Algebra.Polynomial.Derivative",
    ], False),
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
    (4, "FlickerWaveform", "FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse", [
        "FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse",
        "Topologies.GeometricTopologies",
        "Topologies.ModularSignatures",
        "Mathlib.FieldTheory.Finite.Basic",
        "Mathlib.Algebra.Polynomial.Roots",
    ], False),
    (4, "FlickerWaveform", "FlickerWaveform.VariableAnchor", ["FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse", "FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse"], False),
    (4, "FlickerWaveform", "FlickerWaveform.NumberLine_ObstructionDensity_Bisection", [
        "FlickerWaveform.WaveSegmentDefinition",
        "FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse",
        "ExactSpecies.ExactSpecies_canonicalDefinitions",
        "ExactSpecies.PseudoExactSpeciesDefinitions",
    ], False),
    (4, "FlickerWaveform", "FlickerWaveform.PrimeFlicker_Definitions", [
        "FlickerWaveform.NumberLine_ObstructionDensity_Bisection",
        "ExactSpecies.PvenDefinitions",
        "Mathlib.Data.Int.Interval",
        "Mathlib.Data.Int.ModEq",
    ], False),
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
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.FTDMWaveform", ["FTDM_Orthogonal_WaveModulator.ExactFTDMWaveform", "FTDM_Orthogonal_WaveModulator.PseudoFTDMWaveform", "ExactSpecies.NativeOmegaV4_QuarterTurnRotor"], False),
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
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate", ["LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator", "FlickerWaveform.Evolution.LucasLimiters"], False),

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
        "ExactSpecies.NativeOmegaV4_QuarterTurnRotor",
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

    # Stage 10: RiemannHypothesis (1 discrete core + 4 strictly quarantined ComplexBridge modules)
    (10, "RiemannHypothesis", "RiemannHypothesis.SingleSourceFlickerAndGaussBurau", [
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.ModularSignatures",
        "ExactSpecies.ExactSpecies_canonicalDefinitions",
        "FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse",
        "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation",
    ], False),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.DualChannelSQABackbone", [
        "RiemannHypothesis.SingleSourceFlickerAndGaussBurau",
        "Topologies.ComplexExtensionTopology",
        "Mathlib.Analysis.SpecialFunctions.Pow.Complex",
        "Mathlib.NumberTheory.LSeries.RiemannZeta",
        "Mathlib.NumberTheory.LSeries.Nonvanishing",
        "Mathlib.NumberTheory.EulerProduct.DirichletLSeries",
    ], True),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation", [
        "RiemannHypothesis.SingleSourceFlickerAndGaussBurau",
        "RiemannHypothesis.ComplexBridge.DualChannelSQABackbone",
        "Mathlib.Analysis.SpecialFunctions.Pow.Complex",
        "Mathlib.Analysis.PSeries",
        "Mathlib.Analysis.Calculus.MeanValue",
    ], True),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber", [
        "RiemannHypothesis.ComplexBridge.DualChannelSQABackbone",
        "Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex",
        "Mathlib.Analysis.SpecialFunctions.Trigonometric.Series",
        "Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp",
        "Mathlib.Analysis.Calculus.Deriv.Basic",
        "Mathlib.Analysis.Calculus.SmoothSeries",
        "Mathlib.Analysis.Calculus.ParametricIntegral",
        "Mathlib.MeasureTheory.Integral.Bochner.Set",
        "Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable",
        "Mathlib.NumberTheory.LSeries.RiemannZeta",
        "Mathlib.NumberTheory.LSeries.DirichletContinuation",
        "Mathlib.NumberTheory.LSeries.HardyZ",
    ], True),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate", [
        "RiemannHypothesis.SingleSourceFlickerAndGaussBurau",
        "RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation",
        "RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber",
        "RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge",
        "Operations.OvercomingSelbergParity",
        "Mathlib.NumberTheory.LSeries.ZetaZeros",
    ], True),

    # Stage 11: LegendreClosure (5/5 pure discrete N/Z/Q, opt-in library LegendreClosure)
    (11, "LegendreClosure", "LegendreClosure.Gate1WPhaseTemplates", [
        "Topologies.Domains.NaturalNumbers",
        "Topologies.ModularTopologies",
        "Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard",
        "FlickerWaveform.NumberLine_ObstructionDensity_Bisection",
        "Operations.OMC.QuotientWaveShearCRT",
        "Mathlib.Data.Rat.Defs",
        "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
    ], False),
    (11, "LegendreClosure", "LegendreClosure.KorialFTDMFilterBank", [
        "FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor",
        "RiemannHypothesis.SingleSourceFlickerAndGaussBurau",
        "LegendreClosure.Gate1WPhaseTemplates",
    ], False),
    (11, "LegendreClosure", "LegendreClosure.KRootReciprocalTower", [
        "Topologies.Domains.NaturalNumbers",
        "Topologies.Domains.PvenDomains",
        "Topologies.Domains.ExactExponentDomains_PrimeEx",
        "Topologies.GeometricTopologies",
        "ExactSpecies.RSC_canonicalDefinitions",
        "LimitsAndBounds.CompositeKnowledgeRules",
        "LimitsAndBounds.LPFownershipRules",
        "LimitsAndBounds.GPFownershipRules",
        "Operations.ReciprocityRules.ReciprocityRules",
        "Operations.ReciprocityRules.ReciprocalRules",
        "RiemannHypothesis.SingleSourceFlickerAndGaussBurau",
    ], False),
    (11, "LegendreClosure", "LegendreClosure.TwinLaneBlockageAndDualGears", [
        "ExactSpecies.FourRailPrimeSpecies",
        "FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse",
        "FlickerWaveform.Evolution.LucasLimiters",
        "FlickerWaveform.Evolution.PnPlusOneFlickerEvolution",
        "TwinPrimes.TwinWaveFunctions",
        "TwinPrimes.TwinMod24ParityExclusion",
        "LegendreClosure.Gate1WPhaseTemplates",
    ], False),
    (11, "LegendreClosure", "LegendreClosure.LegendreSingleSquareShellCapstone", [
        "PrimePulseGenerator.PrimePulseGeneratorSource",
        "PrimePulseGenerator.FTDMPrimeSourceGenerator",
        "LimitsAndBounds.LocalModularRestrictions",
        "LimitsAndBounds.PrimeGaps.MaxNextPrimeGap",
        "LimitsAndBounds.PrimeGaps.MaxNextPrimeGapInjectivity",
        "LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator",
        "LimitsAndBounds.PrimeGaps.FibonacciGapGrowthRate",
        "Operations.OvercomingSelbergParity",
        "TwinPrimes.TwinSegmentRelayAndBisection",
        "LegendreClosure.Gate1WPhaseTemplates",
        "LegendreClosure.KorialFTDMFilterBank",
        "LegendreClosure.KRootReciprocalTower",
        "LegendreClosure.TwinLaneBlockageAndDualGears",
    ], False),

    # Stage 12: Carrier-Preserving Signed Integer & Gaussian-Integer Extension (#129-#134, 6/6 pure discrete)
    (1, "Topologies", "Topologies.Domains.SignedIntegerDomains", [
        "Topologies.Domains.NaturalNumbers",
    ], False),
    (1, "Topologies", "Topologies.SignedModularSignatures", [
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.ModularSignatures",
    ], False),
    (2, "PrimePulseGenerator", "PrimePulseGenerator.SquareOnsetWaveSumBridge", [
        "PrimePulseGenerator.PrimePulseGeneratorSource",
        "PrimePulseGenerator.PrimeKnowledgeRules",
        "Topologies.PureBaseN",
    ], False),
    (3, "ExactSpecies", "ExactSpecies.SignedRSC_CarrierBridge", [
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.SignedModularSignatures",
        "ExactSpecies.ExactSpecies_canonicalDefinitions",
        "ExactSpecies.PseudoExactSpeciesDefinitions",
    ], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge", [
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.SignedModularSignatures",
        "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation",
        "FTDM_Orthogonal_WaveModulator.OrthogonalFrequencyTDMmultiplexor",
    ], False),
    (7, "Operations", "Operations.MUR.SignedMURReflection", [
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.SignedModularSignatures",
        "Operations.MUR.MURWaveSymmetricSumRules",
    ], False),
    (1, "Topologies", "Topologies.SignedCoordinateGridTopology", [
        "Topologies.CoordinateGridTopology",
        "Topologies.SignedModularSignatures",
    ], False),
    (7, "Operations", "Operations.OMC.SignedOMC5iBER_Arithmetic", [
        "Operations.OMC.OMC5iBER_Definition",
        "Topologies.SignedCoordinateGridTopology",
        "Topologies.Domains.SignedIntegerDomains",
    ], False),
    (3, "ExactSpecies", "ExactSpecies.SignedPvenDefinitions", [
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.SignedModularSignatures",
        "ExactSpecies.PvenDefinitions",
    ], False),
    (7, "Operations", "Operations.OMC.SignedPvenFTDMBridge", [
        "ExactSpecies.SignedPvenDefinitions",
        "Operations.OMC.SignedOMC5iBER_Arithmetic",
    ], False),
    # Addendum v1.3: Negative PseudoPrimes, Forced GaussInt RSC Roots & Spectral Bridge (#139-#141)
    (3, "ExactSpecies", "ExactSpecies.SignedPseudoRSC_AbsorberBridge", [
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.SignedCoordinateGridTopology",
        "ExactSpecies.PseudoRSC_canonicalDefinitions",
    ], False),
    (7, "Operations", "Operations.OMC.NegativePseudoPrimeParityBridge", [
        "ExactSpecies.SignedPseudoRSC_AbsorberBridge",
        "Operations.OMC.SignedPvenFTDMBridge",
        "Operations.OvercomingSelbergParity",
    ], False),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge", [
        "ExactSpecies.SignedPseudoRSC_AbsorberBridge",
        "Topologies.ComplexExtensionTopology",
        "RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber",
    ], True),
    # v1.13.1: Stage 9/11 Consumer Welds & Stage 10 GRH Absorber Offensive (#142-#145)
    (9, "TwinPrimes", "TwinPrimes.TwinLowerRailSquareImmunityWeld", [
        "Operations.OMC.NegativePseudoPrimeParityBridge",
        "Operations.OMC.SignedPvenFTDMBridge",
        "TwinPrimes.TwinMod24ParityExclusion",
    ], False),
    (11, "LegendreClosure", "LegendreClosure.LegendreWaveSumAndPvenFreeWindow", [
        "PrimePulseGenerator.SquareOnsetWaveSumBridge",
        "ExactSpecies.SignedPvenDefinitions",
        "Operations.OMC.SignedPvenFTDMBridge",
        "LegendreClosure.LegendreSingleSquareShellCapstone",
    ], False),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber", [
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.ComplexExtensionTopology",
        "RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber",
        "RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge",
    ], True),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge", [
        "RiemannHypothesis.ComplexBridge.GeneralizedDirichletThetaAbsorber",
    ], True),
    # v1.14.0: 5UP Native Omega SpecSheet 4.0 — Quarter-Turn Rotor, OSP-v4 & Euler Bridge (#146-#148)
    (3, "ExactSpecies", "ExactSpecies.NativeOmegaV4_QuarterTurnRotor", [
        "Topologies.Domains.SignedIntegerDomains",
        "Topologies.SignedModularSignatures",
        "ExactSpecies.RSC_canonicalDefinitions",
        "ExactSpecies.PseudoExactSpeciesDefinitions",
        "ExactSpecies.SixRail_EvenSpecies",
        "ExactSpecies.SignedPseudoRSC_AbsorberBridge",
        "ExactSpecies.SignedPvenDefinitions",
    ], False),
    (7, "Operations", "Operations.OMC.NativeOmegaV4_OSPBridge", [
        "ExactSpecies.NativeOmegaV4_QuarterTurnRotor",
        "Operations.OMC.NegativePseudoPrimeParityBridge",
        "Operations.OvercomingSelbergParity",
    ], False),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge", [
        "ExactSpecies.NativeOmegaV4_QuarterTurnRotor",
        "Topologies.ComplexExtensionTopology",
        "RiemannHypothesis.ComplexBridge.GRHSiegelZeroAndQuadrupoleBridge",
    ], True),
    # v1.14.1: Stage 9 Post-`!0` Signed Polignac & Twin-Prime Bridge (#149)
    (9, "TwinPrimes", "TwinPrimes.SignedPolignacTwinBridge", [
        "Topologies.SignedModularSignatures",
        "ExactSpecies.SignedPvenDefinitions",
        "Operations.OMC.SignedPvenFTDMBridge",
        "Operations.OMC.NegativePseudoPrimeParityBridge",
        "TwinPrimes.TwinLowerRailSquareImmunityWeld",
    ], False),
    # v1.15.0: Stage 1 Euclidean & Mixed-Radix Fraction Signatures (#150)
    (1, "Topologies", "Topologies.EuclideanFractionSignatures", [
        "Topologies.Domains.NaturalNumbers",
        "Topologies.ModularSignatures",
        "Topologies.SignedModularSignatures",
        "Mathlib.Data.Rat.Defs",
    ], False),
    # v1.15.1: Stage 4 Euclidean Primorial / K-orial / Squareorial / Cuborial / LCM Anchor Bridge (#151)
    (4, "FlickerWaveform", "FlickerWaveform.EuclideanAnchorBridge", [
        "Topologies.EuclideanFractionSignatures",
        "FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse",
        "FlickerWaveform.SquariorialCuborial_Anchor_Lighthouse",
        "FlickerWaveform.NumberLine_ObstructionDensity_Bisection",
    ], False),
    # v1.15.2: Stage 10 Quarantined Dirichlet Hurwitz-Mellin Absorber Bridge (#152, split from #123 so 152/152 < 900L)
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.DirichletMellinAbsorberBridge", [
        "RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber",
    ], True),
    # v1.16.0: Canonical Kernel Repair (#153-#159) — Signed ExactFlicker, Full FTDM/Burau/ShadowBomb/FibGear,
    #          Primorial Little-Omega & LPF/GPF History, & 11-Pillar ComplexBridge GRH Wiring
    (4, "FlickerWaveform", "FlickerWaveform.SignedExactFlicker", [
        "Topologies.SignedCoordinateGridTopology",
        "ExactSpecies.SignedRSC_CarrierBridge",
        "FlickerWaveform.ExactFlicker",
    ], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge", [
        "Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard",
        "ExactSpecies.SignedPseudoRSC_AbsorberBridge",
        "FlickerWaveform.SignedExactFlicker",
        "FTDM_Orthogonal_WaveModulator.FTDMWaveform",
        "FTDM_Orthogonal_WaveModulator.SignedFTDMGaussBurauBridge",
        "FTDM_Orthogonal_WaveModulator.BurauPseudoGapRepresentation",
    ], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds", [
        "FlickerWaveform.EuclideanAnchorBridge",
        "LimitsAndBounds.LPFownershipRules",
        "LimitsAndBounds.PseudoLPFownershipRules",
        "LimitsAndBounds.GPFownershipRules",
        "LimitsAndBounds.PseudoGPFownershipRules",
    ], False),
    (5, "FTDM_Orthogonal_WaveModulator", "FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge", [
        "ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers",
        "FlickerWaveform.Evolution.PseudoLucasLimiters",
        "FTDM_Orthogonal_WaveModulator.SignedFullFTDMAndPseudoWaveformBridge",
    ], False),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge", [
        "Topologies.ComplexExtensionTopology",
        "PrimePulseGenerator.FTDMPrimeSourceGenerator",
        "FlickerWaveform.SignedExactFlicker",
        "LimitsAndBounds.LPFownershipRules",
        "LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds",
        "RiemannHypothesis.ComplexBridge.ClockToThetaMellinAbsorber",
        "Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable",
    ], True),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge", [
        "Topologies.EuclideanFractionSignatures",
        "PrimePulseGenerator.FTDMPrimeSourceGenerator",
        "PrimePulseGenerator.SquareOnsetWaveSumBridge",
        "FlickerWaveform.EuclideanAnchorBridge",
        "FlickerWaveform.Evolution.PnPlusOneFlickerEvolution",
        "FTDM_Orthogonal_WaveModulator.NewtonShadowBombEnergyAndFibGearBridge",
        "RiemannHypothesis.ComplexBridge.LighthouseQuadrupoleContinuation",
        "RiemannHypothesis.ComplexBridge.NegativePseudoPrimeSpectralBridge",
        "Mathlib.NumberTheory.EulerProduct.DirichletLSeries",
    ], True),
    (10, "RiemannHypothesis", "RiemannHypothesis.ComplexBridge.FullCarrierWaveShearGRHBridge", [
        "Operations.ReciprocityRules.ComplexReciprocalRules",
        "RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate",
        "RiemannHypothesis.ComplexBridge.NativeOmegaV4_QuarterTurnEulerBridge",
        "RiemannHypothesis.ComplexBridge.ComplexExactFlickerAndSmoothBridge",
        "RiemannHypothesis.ComplexBridge.ComplexFullFTDMAndAllPseudoSpeciesBridge",
    ], True),
    # Canonical Spine Promotion (#160-#163) — Stage 6 LimitsAndBounds/PrimeGaps Universal Pure-N/Z/Z[i]/Q Theorems
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.QuotientRayJointBlockFloor", [
        "LimitsAndBounds.PrimeGaps.MaxPrimeGapGenerator",
        "Mathlib.Data.ZMod.Basic",
        "Mathlib.FieldTheory.Finite.Basic",
        "Mathlib.Data.Nat.Factorization.Basic",
    ], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves", [
        "FlickerWaveform.WaveSegmentDefinition",
        "LimitsAndBounds.LPFownershipRules",
    ], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.Klein4PrimeSubfamilyQuadraticImmunity", [
        "Topologies.ModularSignatures",
        "ExactSpecies.FourRailPrimeSpecies",
        "ExactSpecies.PrimeEX.ExSquareExCubeAbsorbers",
        "ExactSpecies.PrimeEX.RehydratingPrimeEx",
        "LimitsAndBounds.UniversalModularRestrictions",
        "Mathlib.FieldTheory.Finite.Basic",
    ], False),
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence", [
        "Topologies.Domains.SignedIntegerDomains",
        "LimitsAndBounds.PrimeGaps.MaxNextPrimeGap",
        "Mathlib.Data.Nat.Choose.Basic",
        "Mathlib.Data.Nat.Factorization.Basic",
    ], False),
    # v3.13.0 (Pillar 30) Canonical Stage-6 Promotion (#164) — Targeted Wave-Segment Geometry & Cubic Semiprime Collapse
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.TargetedWaveSegmentGeometry", [
        "LimitsAndBounds.PrimeGaps.QuotientRayJointBlockFloor",
        "Mathlib.Data.Finset.Card",
        "Mathlib.Data.Nat.Prime.Basic",
    ], False),
    # v3.14.0 (Pillar 31) + v3.15.0 (Pillar 32 additive FAPA native carrier hardening) Canonical Stage-6 (#165)
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker", [
        "LimitsAndBounds.PrimeGaps.TargetedWaveSegmentGeometry",
        "FlickerWaveform.ExactFlicker",
        "FlickerWaveform.ExactSpeciesBridge",
        "Topologies.FiveUP_WaveShear_Quotient_CRT_BridgeGuard",
        "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
        "Mathlib.Algebra.Order.BigOperators.Group.Finset",
        "Mathlib.Data.Finset.Card",
        "Mathlib.Data.Nat.Prime.Basic",
        "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.NormNum",
        "Mathlib.Tactic.Ring",
    ], False),
    # v3.15.0 (Pillar 32) + v3.16.0 (Pillar 33 additive certificate hardening) Canonical Stage-6 (#166)
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge", [
        "LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker",
        "LimitsAndBounds.PrimorialProgressionPnPlusOneRules",
        "FlickerWaveform.PrimeWavePulseFlickerBridge",
        "FlickerWaveform.VariableAnchor",
        "PrimePulseGenerator.PrimeWavePulseGeneratorSource",
        "Topologies.SignedCoordinateGridTopology",
        "Topologies.ModularSignatures",
        "Mathlib.Data.Nat.Totient",
        "Mathlib.Tactic.Ring",
    ], False),
    # v3.16.0 (Pillar 33) Canonical Stage-6 Promotion (#167) — Minimal Valuation-Lock Anchor, Mirrored Bilateral Gram & Telescoping Tail
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge", [
        "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation",
        "FlickerWaveform.EuclideanAnchorBridge",
        "LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge",
        "Mathlib.Data.Nat.Choose.Basic",
        "Mathlib.Algebra.Order.Field.Rat",
        "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
        "Mathlib.Algebra.Order.BigOperators.Group.Finset",
        "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.NormNum",
        "Mathlib.Tactic.Ring",
    ], False),
    # v3.17.0 (Pillar 34) Canonical Stage-6 Promotion (#168) — Promoted Conditional Residual, All-Degree Bonferroni & Bank-Relative vs. Physical Completeness
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge", [
        "FlickerWaveform.EuclideanAnchorBridge",
        "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation",
        "LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker",
        "LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge",
        "LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge",
        "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
        "Mathlib.Algebra.Order.BigOperators.Group.Finset",
        "Mathlib.Data.Finset.Card",
        "Mathlib.Data.Nat.Choose.Basic",
        "Mathlib.Data.Nat.Prime.Basic",
        "Mathlib.Tactic.NormNum",
        "Mathlib.Tactic.Ring",
    ], False),
    # v3.18.0 (Pillar 35) Canonical Stage-6 Promotion (#169) — Mirrored Gram Rank Collapse, Cofactor Horizon & Prefix Surface
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge", [
        "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation",
        "FlickerWaveform.EuclideanAnchorBridge",
        "LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker",
        "LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge",
        "LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge",
        "LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge",
        "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
        "Mathlib.Algebra.Order.BigOperators.Group.Finset",
        "Mathlib.Data.Finset.Card",
        "Mathlib.Data.Nat.Prime.Basic",
        "Mathlib.Data.Nat.Sqrt",
        "Mathlib.Tactic.NormNum",
        "Mathlib.Tactic.Ring",
    ], False),
    # v3.19.0 (Pillar 36) Canonical Stage-6 Promotion (#170) — Sharp 4W Maximal Square Invariance, Marked-Owner Acyclicity & O(D) Linear Gram
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge", [
        "FTDM_Orthogonal_WaveModulator.BurauGapRepresentation",
        "PrimePulseGenerator.FactorialPrimorialGeneratorSource",
        "FlickerWaveform.PrefixCoset_Definition",
        "LimitsAndBounds.PrimeGaps.PhysicalSupportAndPointwiseFlicker",
        "LimitsAndBounds.PrimeGaps.FAPAPrimorialContinuationAndValuationBridge",
        "LimitsAndBounds.PrimeGaps.MinimalAnchorValuationLockAndMirroredGramBridge",
        "LimitsAndBounds.PrimeGaps.MirroredGramRankCollapseCofactorHorizonAndPrefixSurfaceBridge",
        "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
        "Mathlib.Algebra.Order.BigOperators.Group.Finset",
        "Mathlib.Data.Finset.Card",
        "Mathlib.Data.Int.GCD",
        "Mathlib.Data.Nat.Factorial.Basic",
        "Mathlib.Data.Nat.GCD.Basic",
        "Mathlib.Data.Nat.ModEq",
        "Mathlib.Data.Nat.Prime.Basic",
        "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.NormNum",
        "Mathlib.Tactic.Ring",
    ], False),
    # v3.20.0 (Pillar 37) Canonical Stage-2 Promotion (#171) — Constructive Recursive Prime Wave Bank Generator
    (2, "PrimePulseGenerator", "PrimePulseGenerator.RecursivePrimeWaveBankPromotion", [
        "Topologies.Domains.PvenDomains",
        "Topologies.ModularTopologies",
        "PrimePulseGenerator.FactorialPrimorialGeneratorSource",
        "PrimePulseGenerator.PrimeWavePulseGeneratorSource",
        "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
        "Mathlib.Algebra.Order.BigOperators.Group.Finset",
        "Mathlib.Data.Finset.Card",
        "Mathlib.Data.Nat.Factorial.Basic",
        "Mathlib.Data.Nat.GCD.Basic",
        "Mathlib.Data.Nat.Prime.Basic",
        "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.NormNum",
        "Mathlib.Tactic.Ring",
    ], False),
    # v3.20.0 (Pillar 37) Canonical Stage-6 Promotion (#172) — 2D Quadratic Strip, Capacitated Fiber Cut & 5UP Wave Handoff Core
    (6, "LimitsAndBounds", "LimitsAndBounds.PrimeGaps.QuadraticStripCapacitatedCutAndWaveHandoffCore", [
        "PrimePulseGenerator.RecursivePrimeWaveBankPromotion",
        "FlickerWaveform.EuclideanAnchorBridge",
        "LimitsAndBounds.PrimeGaps.WavePrefixCausalConesAndNestedSubwaves",
        "LimitsAndBounds.PrimeGaps.Sharp4WMaximalSquareInvariantMarkedOwnerAndLinearGramBridge",
        "Mathlib.Algebra.BigOperators.Group.Finset.Basic",
        "Mathlib.Algebra.Order.BigOperators.Group.Finset",
        "Mathlib.Data.Finset.Card",
        "Mathlib.Data.Int.GCD",
        "Mathlib.Data.Nat.Prime.Basic",
        "Mathlib.Tactic.Linarith",
        "Mathlib.Tactic.NormNum",
        "Mathlib.Tactic.Ring",
    ], False),
]

# Backward-compatibility aliases
MODULES_172 = MODULES_145
MODULES_170 = MODULES_145
MODULES_169 = MODULES_145
MODULES_168 = MODULES_145
MODULES_167 = MODULES_145
MODULES_166 = MODULES_145
MODULES_165 = MODULES_145
MODULES_164 = MODULES_145
MODULES_163 = MODULES_145
MODULES_159 = MODULES_145
MODULES_152 = MODULES_145
MODULES_151 = MODULES_145
MODULES_150 = MODULES_145
MODULES_149 = MODULES_145
MODULES_148 = MODULES_145
MODULES_141 = MODULES_145
MODULES_138 = MODULES_145
MODULES_136 = MODULES_145
MODULES_134 = MODULES_145
MODULES_128 = MODULES_145
MODULES_123 = MODULES_145

PINNED_BASELINE_SHA256: Dict[str, str] = {
    "lakefile.toml": "8fdac33e2f7ba14742ecf533df301d083d25705485ad7717b48abb04b0340672",
    "lake-manifest.json": "aaa894096aa8f56d01766f66003ffa6c3c72a8983994f40741faee94be8be7bb",
    "lean-toolchain": "9387b82b68652509fde6b2b4c61210a71fcc4b68b65d02f025414e000d47b567",
    "Four-Rail Prime Transition Infographic.png": "ecc7aad3fe5de707578027fabe72e8aeb33a7302e2b9100108366d03f21ddc60",
    "ExactSpecies/PrimeEvenSubfamilies.MD": "36bfd1b122082a8826862eab9ca5d555696060425c806603d09dd2f2d92bd28b",
    "Topologies/AbsorbersNeutralElementsAndExclusions.leanholder": "68016e07613aac14396caabe51f7d93bda7749c7122da49d302e5518f4c71064",
    "ExactSpecies/ExactSpecies_canonicalDefinitions.leanholder": "2f83238ac35173f72993d91ea85c74de6648f905337f0bc7306c73eff277b61d",
    "ExactSpecies/PseudoExactSpeciesDefinitions.leanholder": "742c5750bf01e8f8364a53babe93c9e27959846b3e4301cfbcc20fbb5af03e24",
    "ExactSpecies/FourRailPrimeSpecies.leanholder": "3847a32598b620095f7c801c70e815946b1b661aa5e571d43065e8c3f7fdc557",
    "ExactSpecies/SixRail_EvenSpecies.leanholder": "9fd2c9aa6f2bcb1b7e5ebe06c3d1b20c7caa7fa643788a4ec88e7405c7e5b2c2",
    "FlickerWaveform/ExactFlicker.leanholder": "c96f4097429556abf4d65480aab994825e57caea5c415aed9a44bf58d1a6e76e",
}

CANONICAL_DEFAULT_DOMAIN_LIBS: List[str] = [
    "Topologies",
    "PrimePulseGenerator",
    "ExactSpecies",
    "FlickerWaveform",
    "FTDM_Orthogonal_WaveModulator",
    "LimitsAndBounds",
    "Operations",
    "Goldbach",
    "TwinPrimes",
]

CANONICAL_DOMAIN_LIBS: List[str] = CANONICAL_DEFAULT_DOMAIN_LIBS + [
    "RiemannHypothesis",
    "LegendreClosure",
]

OPT_IN_RESEARCH_LIBS: Dict[str, Tuple[List[str], List[str]]] = {
    "GoldbachResearch": (["Goldbach.Research"], ["Goldbach.Research.+"]),
    "TwinPrimesResearch": (["TwinPrimes.Research"], ["TwinPrimes.Research.+"]),
    "GoldbachAnalyticLegacy": (["Goldbach.AnalyticLegacy"], ["Goldbach.AnalyticLegacy.+"]),
    "RiemannHypothesisResearch": (["RiemannHypothesis.Research"], ["RiemannHypothesis.Research.+"]),
}

RESEARCH_SUBTREE_PREFIXES: Set[Tuple[str, str]] = {
    ("Goldbach", "Research"),
    ("Goldbach", "AnalyticLegacy"),
    ("TwinPrimes", "Research"),
    ("RiemannHypothesis", "Research"),
}

FORBIDDEN_TOKENS: Tuple[str, ...] = (
    "omega",
    "sorry",
    "admit",
    "decide",
    "native_decide",
    "bv_decide",
    "sorryAx",
    "ofReduceBool",
    "trustCompiler",
    "lia",
    "grind",
    "maxHeartbeats",
    "maxRecDepth",
    "ES_Zeros",
    "FiberSpace",
    "FiveUP",
)

LEGACY_NS_RE = re.compile(r"(?m)^\s*namespace\s+(?:ESZeros|ES_Zeros|FiveUP|FiberSpace)\b")
LEGACY_IMPORT_RE = re.compile(
    r"(?m)^\s*(?:public\s+|meta\s+)?import\s+(?:ExactFlickerTheorem\.)?(?:ESZeros|ES_Zeros|FiveUP|FiberSpace)\b"
)
MATHLIB_RC_RE = re.compile(
    r"(?:^Mathlib\.(?:Analysis|MeasureTheory)\.|^Mathlib\.NumberTheory\.(?:LSeries|EulerProduct|ModularForms\.JacobiTheta)\b|\.(?:Real|Complex)(?:\.|$))"
)
EXTRA_DISCRETE_FORBIDDEN_MATHLIB: Tuple[str, ...] = (
    "Mathlib.NumberTheory.Bertrand",
    "Mathlib.NumberTheory.Chebyshev",
    "Mathlib.NumberTheory.SumPrimeReciprocals",
    "Mathlib.NumberTheory.LegendreSymbol.JacobiSum",
)
CARRIER_DATA_HEADS: Set[str] = {
    "ℕ", "Nat", "ℤ", "Int", "ℚ", "Rat", "ℝ", "Real", "ℂ", "Complex", "Bool", "String", "ExactSpecies14",
}
CARRIER_UNDERSCORE_ALLOWLIST: Set[Tuple[str, str]] = {
    ("LimitsAndBounds.GPFownershipRules", "_q2"),
}
RESEARCH_ZERO_TOLERANCE_TOKENS: Tuple[str, ...] = (
    "sorry",
    "admit",
    "native_decide",
    "bv_decide",
    "grind",
    "sorryAx",
    "ofReduceBool",
    "trustCompiler",
)
RESEARCH_RATCHET_TOKENS: Tuple[str, ...] = (
    "lia",
    "omega",
    "decide",
    "maxHeartbeats",
    "maxRecDepth",
)
RESEARCH_BASELINE_PATH = BUILD_AUDITS_DIR / "research_legacy_baseline_v1_17_0.json"
LEGACY_RESEARCH_BASELINE_V1_15_3_PATH = BUILD_AUDITS_DIR / "research_legacy_baseline_v1_15_3.json"
FROZEN_STAGE10_BRIDGE_REL = "RiemannHypothesis/Research/ExternalMathStage10CrossWiringBridge.lean"
FROZEN_STAGE10_BRIDGE_LINES = 841
FROZEN_STAGE10_BRIDGE_SHA256 = "97ae6d636b1e85a2b31f43fd5b6c5fb3264b71d9d6845c6e38ed6752e9a24346"
PRE_RUN2_PURE_DISCRETE_CLASSICAL_ALLOWLIST: Set[str] = {
    "Goldbach/Research/MirroredMUR/AllStrikeProfile.lean",
    "Goldbach/Research/PairedContinuation/Batch11FullWaveObstructionAndCRTTransfers.lean",
    "Goldbach/Research/PairedContinuation/PrimorialPkLimitsAndAllKReciprocityTower.lean",
    "TwinPrimes/Research/Gate4JacobsthalCharacterConservation.lean",
}
V1153_NEW_HARDENED_STEMS: Tuple[str, ...] = (
    "Batch23LegendreConstructiveCofactorAndParityFloor",
    "Batch23GoldbachGeneralGcdF37AndTwoBankRatchet",
    "Batch24LegendreTriprimeCeilingAndZeroLossRigidity",
    "ProjRatCayleyEscapeBridge",
    "WheelOrthogonalSplitEngine",
    "MultiplicativeChebyshevLogFreeEngine",
    "OMCPairedPeriodicMaskAndSparseSweepEngine",
    "OMCReciprocalCutlineAndRamanujanFoldEngine",
    "PureNatBertrand",
    "ExternalMathDiscreteCrossWiringBridge",
    "Batch23TwinSharpPhaseFloorBilateralChannelsAndStridePerm",
    "Batch24TwinRamificationSpikeAndBilinearSignFlip",
    "DistinctCharDeuringHeilbronnTightEngine",
    "PvenDipoleAbelGainAndHybridCollarEngine",
    "ProjRatHemisphereBridge",
    "OffsetAwareLaguerreIBPAndGuard40Bridge",
    "MultiplicativeChebyshevRealBridge",
    "ExternalMathStage10CrossWiringBridge",
)


def build_canonical_namespace_entry(
    idx: int, stg_num: int, stg_name: str, mod: str, quar: bool
) -> Dict[str, object]:
    parts = mod.split(".")
    domain_lib = parts[0]
    subpackage: Optional[str] = ".".join(parts[1:-1]) if len(parts) > 2 else None
    module_stem = parts[-1]
    return {
        "moduleIndex": idx,
        "stageNumber": stg_num,
        "kernelRoot": "ExactFlickerTheorem",
        "domainLib": domain_lib,
        "subpackage": subpackage,
        "moduleStem": module_stem,
        "importPath": mod,
        "canonicalNamespace": f"ExactFlickerTheorem.{mod}",
        "relDiskPath": mod.replace(".", "/") + ".lean",
        "quarantinedRC": quar,
    }


def strip_lean_comments_and_strings(src: str) -> str:
    out: List[str] = []
    i, n, depth = 0, len(src), 0
    in_str = False
    while i < n:
        if in_str:
            if src[i] == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if src[i] == '"':
                in_str = False
            elif src[i] == "\n":
                out.append("\n")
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


def utc_today_iso() -> str:
    return datetime.now(timezone.utc).date().isoformat()


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_frozen_stage10_bridge(errors: List[str]) -> Dict[str, object]:
    fpath = EFT_ROOT / FROZEN_STAGE10_BRIDGE_REL
    if not fpath.is_file():
        errors.append(f"Frozen Stage-10 bridge missing: {FROZEN_STAGE10_BRIDGE_REL}")
        return {
            "path": FROZEN_STAGE10_BRIDGE_REL,
            "exists": False,
            "expected_lines": FROZEN_STAGE10_BRIDGE_LINES,
            "actual_lines": None,
            "expected_sha256": FROZEN_STAGE10_BRIDGE_SHA256,
            "actual_sha256": None,
            "match": False,
        }
    raw = fpath.read_text(encoding="utf-8")
    actual_lines = len(raw.splitlines())
    actual_sha256 = sha256_file(fpath)
    lines_ok = actual_lines == FROZEN_STAGE10_BRIDGE_LINES
    sha_ok = actual_sha256 == FROZEN_STAGE10_BRIDGE_SHA256
    if not lines_ok:
        errors.append(
            f"Frozen Stage-10 bridge line-count mismatch on {FROZEN_STAGE10_BRIDGE_REL}: "
            f"expected {FROZEN_STAGE10_BRIDGE_LINES}, got {actual_lines}"
        )
    if not sha_ok:
        errors.append(
            f"Frozen Stage-10 bridge SHA-256 mismatch on {FROZEN_STAGE10_BRIDGE_REL}: "
            f"expected {FROZEN_STAGE10_BRIDGE_SHA256}, got {actual_sha256}"
        )
    return {
        "path": FROZEN_STAGE10_BRIDGE_REL,
        "exists": True,
        "expected_lines": FROZEN_STAGE10_BRIDGE_LINES,
        "actual_lines": actual_lines,
        "expected_sha256": FROZEN_STAGE10_BRIDGE_SHA256,
        "actual_sha256": actual_sha256,
        "match": lines_ok and sha_ok,
    }


def check_axiom_audit_duplicates(errors: List[str]) -> Dict[str, object]:
    axiom_audit_path = BUILD_AUDITS_DIR / "AxiomAudit.lean"
    rel_path = "Tracking/Build_Audits/AxiomAudit.lean"
    if not axiom_audit_path.is_file():
        errors.append(f"Missing central axiom audit file: {rel_path}")
        return {
            "path": rel_path,
            "exists": False,
            "total_print_axioms": 0,
            "unique_print_axioms": 0,
            "duplicates": {},
            "passed": False,
        }
    raw = axiom_audit_path.read_text(encoding="utf-8")
    masked = strip_lean_comments_and_strings(raw)
    seen: Dict[str, List[int]] = {}
    total = 0
    for m in re.finditer(r"(?m)^\s*#print\s+axioms\s+(.+?)\s*$", masked):
        ident = re.sub(r"\s+", " ", m.group(1).strip())
        lineno = masked[: m.start()].count("\n") + 1
        seen.setdefault(ident, []).append(lineno)
        total += 1
    duplicates = {ident: lines for ident, lines in seen.items() if len(lines) > 1}
    for ident, lines in sorted(duplicates.items()):
        errors.append(f"AxiomAudit.lean duplicate #print axioms `{ident}` at lines {lines}")
    return {
        "path": rel_path,
        "exists": True,
        "total_print_axioms": total,
        "unique_print_axioms": len(seen),
        "duplicates": duplicates,
        "passed": len(duplicates) == 0,
    }


def check_markdown_fences(md_text: str, label: str, errors: List[str]) -> None:
    in_fence = False
    open_line = 0
    for lineno, line in enumerate(md_text.splitlines(), start=1):
        m = re.match(r"^(\s*)```(.*)$", line)
        if not m:
            continue
        tag = m.group(2).strip()
        if not in_fence:
            if tag == "":
                errors.append(
                    f"{label}:{lineno}: unlabelled opening ``` fence (or stray prior closing fence)"
                )
            in_fence = True
            open_line = lineno
        else:
            if tag != "":
                errors.append(
                    f"{label}:{lineno}: closing ``` fence has unexpected tag `{tag}` (opened at L{open_line})"
                )
            in_fence = False
    if in_fence:
        errors.append(f"{label}: unclosed ``` code fence opened at L{open_line}")


def _is_forbidden_mathlib_for_discrete(mod: str) -> bool:
    if MATHLIB_RC_RE.search(mod):
        return True
    return any(mod == pref or mod.startswith(pref + ".") for pref in EXTRA_DISCRETE_FORBIDDEN_MATHLIB)


def _mathlib_first_leak(
    start_mod: str,
    mathlib_dir: Optional[Path],
    ml_memo: Dict[str, Optional[str]],
) -> Optional[str]:
    if start_mod in ml_memo:
        return ml_memo[start_mod]
    if _is_forbidden_mathlib_for_discrete(start_mod):
        ml_memo[start_mod] = start_mod
        return start_mod
    if mathlib_dir is None or not start_mod.startswith("Mathlib."):
        ml_memo[start_mod] = None
        return None
    q = deque([start_mod])
    seen = {start_mod}
    found_leak: Optional[str] = None
    while q:
        m = q.popleft()
        if m in ml_memo:
            if ml_memo[m] is not None:
                found_leak = ml_memo[m]
                break
            continue
        if _is_forbidden_mathlib_for_discrete(m):
            found_leak = m
            break
        p = mathlib_dir / (m.replace(".", "/") + ".lean")
        if not p.is_file():
            continue
        txt = strip_lean_comments_and_strings(p.read_text(encoding="utf-8", errors="ignore"))
        for sub_imp in re.findall(r"(?m)^\s*(?:public\s+|meta\s+)?import\s+(Mathlib\.\S+)\s*$", txt):
            if sub_imp not in seen:
                seen.add(sub_imp)
                q.append(sub_imp)
    if found_leak is None:
        for s in seen:
            if s not in ml_memo:
                ml_memo[s] = None
    else:
        ml_memo[start_mod] = found_leak
    return found_leak


def _local_research_first_leak(
    start_rel: str,
    quarantined_mods: Set[str],
    mathlib_dir: Optional[Path],
    ml_memo: Dict[str, Optional[str]],
    local_memo: Dict[str, Optional[str]],
) -> Optional[str]:
    if start_rel in local_memo:
        return local_memo[start_rel]
    q = deque([start_rel])
    seen_rel = {start_rel}
    leak: Optional[str] = None
    while q:
        rel = q.popleft()
        if rel in local_memo and local_memo[rel] is not None:
            leak = local_memo[rel]
            break
        p = EFT_ROOT / rel
        if not p.is_file():
            continue
        txt = strip_lean_comments_and_strings(p.read_text(encoding="utf-8", errors="ignore"))
        for imp in re.findall(r"(?m)^\s*(?:public\s+|meta\s+)?import\s+(\S+)\s*$", txt):
            if imp.startswith("Mathlib."):
                ml_hit = _mathlib_first_leak(imp, mathlib_dir, ml_memo)
                if ml_hit is not None:
                    leak = ml_hit
                    break
            elif imp == "Goldbach.AnalyticLegacy" or imp.startswith("Goldbach.AnalyticLegacy.") or imp in quarantined_mods:
                leak = imp
                break
            elif LEGACY_NS_RE.match(f"namespace {imp}") or imp in ("ESZeros", "ES_Zeros", "FiveUP", "FiberSpace"):
                leak = imp
                break
            else:
                imp_rel = imp.replace(".", "/") + ".lean"
                if imp_rel not in seen_rel and (EFT_ROOT / imp_rel).is_file():
                    seen_rel.add(imp_rel)
                    q.append(imp_rel)
        if leak is not None:
            break
    if leak is None:
        for r in seen_rel:
            if r not in local_memo:
                local_memo[r] = None
    else:
        local_memo[start_rel] = leak
    return leak


def run_research_audit(
    mathlib_dir: Optional[Path],
    quarantined_mods: Set[str],
    write_baseline: bool,
    errors: List[str],
) -> Dict[str, object]:
    research_roots = (
        "Goldbach/Research",
        "TwinPrimes/Research",
        "RiemannHypothesis/Research",
        "Goldbach/AnalyticLegacy",
    )
    res_paths = sorted(p for d in research_roots for p in (EFT_ROOT / d).rglob("*.lean"))
    ml_memo: Dict[str, Optional[str]] = {}
    local_memo: Dict[str, Optional[str]] = {}

    baseline_files: Dict[str, Dict[str, int]] = {}
    if not write_baseline:
        if not RESEARCH_BASELINE_PATH.is_file():
            errors.append(
                f"Research audit baseline missing: {RESEARCH_BASELINE_PATH} "
                f"(preserving {LEGACY_RESEARCH_BASELINE_V1_15_3_PATH.name}; "
                f"run --write-research-baseline after H1/H2 completion)"
            )
        else:
            raw_base = json.loads(RESEARCH_BASELINE_PATH.read_text(encoding="utf-8"))
            baseline_files = raw_base.get("files", {})
            for b_rel, b_metrics in baseline_files.items():
                if Path(b_rel).stem in V1153_NEW_HARDENED_STEMS:
                    errors.append(f"Baseline violation: v1.15.3 hardened module `{b_rel}` must never appear in legacy baseline")
                if isinstance(b_metrics, dict) and int(b_metrics.get("lines_gt_900", 0)) > 0:
                    errors.append(
                        f"Baseline violation: v1.17.0 baseline `{b_rel}` must have lines_gt_900 == 0 "
                        f"(got {b_metrics.get('lines_gt_900')})"
                    )

    current_nonzero: Dict[str, Dict[str, int]] = {}
    research_lines_gt_900: List[str] = []
    classical_research_violations: List[Dict[str, object]] = []
    zero_debt_count = 0
    baselined_count = 0

    for p in res_paths:
        rel = p.relative_to(EFT_ROOT).as_posix()
        raw = p.read_text(encoding="utf-8")
        line_count = len(raw.splitlines())
        masked = strip_lean_comments_and_strings(raw)

        # Zero-tolerance hard blocks
        if line_count > 900:
            research_lines_gt_900.append(rel)
            errors.append(
                f"Research hard block ({rel}): file length {line_count} lines exceeds LAW-5 hard cap 900"
            )
        if re.search(r"(?m)^\s*#print\s+axioms\b", masked):
            errors.append(f"Research hard block ({rel}): bare `#print axioms` must be centralized in AxiomAudit.lean")
        for tok in RESEARCH_ZERO_TOLERANCE_TOKENS:
            if re.search(rf"\b{tok}\b", masked):
                errors.append(f"Research hard block ({rel}): forbidden token `{tok}` in executable code")
        if re.search(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", masked):
            errors.append(f"Research hard block ({rel}): custom `axiom` declaration forbidden")
        if LEGACY_NS_RE.search(masked) or LEGACY_IMPORT_RE.search(masked):
            errors.append(f"Research hard block ({rel}): legacy ESZeros/ES_Zeros/FiveUP/FiberSpace namespace or import forbidden")

        # Pure-discrete LAW-4 transitive import gate for Goldbach/Research & TwinPrimes/Research
        if rel.startswith(("Goldbach/Research/", "TwinPrimes/Research/")):
            leak = _local_research_first_leak(rel, quarantined_mods, mathlib_dir, ml_memo, local_memo)
            if leak is not None:
                errors.append(f"Research LAW-4 leak ({rel}): transitively imports `{leak}`")

        # Deterministic pure-discrete Classical guardrail on Run 2-8+ modules
        if rel.startswith(("Goldbach/Research/", "TwinPrimes/Research/", "RiemannHypothesis/Research/")):
            if rel not in PRE_RUN2_PURE_DISCRETE_CLASSICAL_ALLOWLIST:
                hit_patterns: List[str] = []
                if re.search(r"(?m)\bopen\s+scoped\s+[^\n]*\bClassical\b", masked):
                    hit_patterns.append("open scoped Classical")
                if re.search(r"(?m)\bopen\s+(?!scoped\b)[^\n]*\bClassical\b", masked):
                    hit_patterns.append("open Classical")
                if re.search(r"\bClassical\.choose\b", masked):
                    hit_patterns.append("Classical.choose")
                if hit_patterns:
                    leak = _local_research_first_leak(rel, quarantined_mods, mathlib_dir, ml_memo, local_memo)
                    if leak is None:
                        classical_research_violations.append({"file": rel, "patterns": hit_patterns})
                        errors.append(
                            f"Pure-discrete Run 2-8+ Classical violation ({rel}): "
                            f"forbidden {', '.join(hit_patterns)}"
                        )

        # Legacy debt metrics
        metrics: Dict[str, int] = {
            tok: len(re.findall(rf"\b{tok}\b", masked))
            for tok in RESEARCH_RATCHET_TOKENS
        }
        metrics["lines_gt_900"] = 1 if line_count > 900 else 0
        tactic_debt = {k: v for k, v in metrics.items() if k != "lines_gt_900" and v > 0}
        has_debt = any(v > 0 for v in metrics.values())
        if has_debt:
            current_nonzero[rel] = metrics

        if write_baseline:
            if has_debt and Path(rel).stem in V1153_NEW_HARDENED_STEMS:
                errors.append(f"Cannot baseline v1.15.3 hardened module `{rel}` with nonzero debt: {metrics}")
        elif RESEARCH_BASELINE_PATH.is_file():
            base = baseline_files.get(rel)
            if base is None:
                if tactic_debt:
                    errors.append(f"Research ratchet failure ({rel}): unbaselined file has nonzero debt {tactic_debt}")
                elif not has_debt:
                    zero_debt_count += 1
            else:
                baselined_count += 1
                for k, cur_v in metrics.items():
                    if k == "lines_gt_900":
                        continue
                    base_v = int(base.get(k, 0))
                    if cur_v > base_v:
                        errors.append(
                            f"Research ratchet regression ({rel}): `{k}` increased {base_v} -> {cur_v}"
                        )

    if write_baseline and not errors:
        payload = {
            "version": "1.17.0",
            "date": utc_today_iso(),
            "total_research_files": len(res_paths),
            "baselined_files_with_debt": len(current_nonzero),
            "zero_debt_files": len(res_paths) - len(current_nonzero),
            "files": current_nonzero,
        }
        RESEARCH_BASELINE_PATH.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")
        zero_debt_count = len(res_paths) - len(current_nonzero)
        baselined_count = len(current_nonzero)

    return {
        "files_scanned": len(res_paths),
        "zero_debt_files": zero_debt_count,
        "baselined_legacy_files": baselined_count,
        "baseline_path": str(RESEARCH_BASELINE_PATH.relative_to(EFT_ROOT)),
        "lines_gt_900": len(research_lines_gt_900),
        "lines_gt_900_files": research_lines_gt_900,
        "pure_discrete_classical_violations": classical_research_violations,
    }


def run_audit(
    write_json: bool = False,
    audit_research: bool = False,
    write_research_baseline: bool = False,
) -> Dict[str, object]:
    errors: List[str] = []
    warnings: List[str] = []

    if len(MODULES_145) != 172:
        errors.append(f"Expected 172 modules in crosswalk, got {len(MODULES_145)}")

    mod_map: Dict[str, Tuple[int, str, List[str], bool]] = {}
    namespace_entries: List[Dict[str, object]] = []
    for idx, (stg_num, stg_name, mod, imps, quar) in enumerate(MODULES_172, start=1):
        if mod in mod_map:
            errors.append(f"Duplicate module in crosswalk: {mod}")
        mod_map[mod] = (stg_num, stg_name, imps, quar)
        ns_entry = build_canonical_namespace_entry(idx, stg_num, stg_name, mod, quar)
        if ns_entry["domainLib"] != stg_name:
            errors.append(f"Module {mod}: domainLib {ns_entry['domainLib']} != stage folder {stg_name}")
        if len(mod.split(".")) not in (2, 3):
            errors.append(f"Module {mod}: expected 2 or 3 dot-separated segments")
        namespace_entries.append(ns_entry)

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
        if ".lake" in p.parts or "_a_NOTES" in p.parts or "Tracking" in p.parts or "research" in p.parts or not p.is_file():
            continue
        rel = p.relative_to(EFT_ROOT)
        # The published 128-module manifest excludes opt-in side Research workspaces.
        if rel.parts[:2] in RESEARCH_SUBTREE_PREFIXES:
            continue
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
            if imp.startswith("ExactFlickerTheorem."):
                errors.append(f"NS-1 violation: {mod} import `{imp}` must omit `ExactFlickerTheorem.`")
                continue
            if imp.startswith("Mathlib."):
                continue
            if imp not in mod_map:
                errors.append(f"Module {mod} imports unknown module {imp}")
                continue
            imp_stg = mod_map[imp][0]
            if imp_stg == 11 and stg_num < 11:
                errors.append(f"Stage 11 isolation leak: {mod} (Stage {stg_num}) cannot import Stage 11 module {imp}")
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

    # 3. Verify 4-Wall R/C & ComplexBridge quarantine isolation (internal DAG + direct & transitive Mathlib imports)
    quarantined_mods = {m for m, info in mod_map.items() if info[3]}
    for m, (stg_num, _, _, is_q) in mod_map.items():
        if stg_num == 10 and is_q and not m.startswith("RiemannHypothesis.ComplexBridge."):
            errors.append(f"Quarantine leak (Wall 2): Stage 10 quarantined module {m} must live under RiemannHypothesis.ComplexBridge.*")
        if stg_num == 10 and not is_q and m.startswith("RiemannHypothesis.ComplexBridge."):
            errors.append(f"Quarantine leak (Wall 2): discrete module {m} cannot live under RiemannHypothesis.ComplexBridge.*")
    discrete_mathlib_roots: Set[str] = set()
    for m, (_, _, imps, is_q) in mod_map.items():
        if is_q:
            continue
        for imp in imps:
            if imp.startswith("Mathlib."):
                discrete_mathlib_roots.add(imp)
                if MATHLIB_RC_RE.search(imp):
                    errors.append(
                        f"Quarantine leak: discrete module {m} directly imports continuous Mathlib module {imp}"
                    )
        # BFS upstream
        seen: Set[str] = set()
        stack = list(imps)
        while stack:
            u = stack.pop()
            if u.startswith("Mathlib.") or u in seen:
                continue
            seen.add(u)
            if u in quarantined_mods:
                errors.append(f"Quarantine leak: discrete module {m} transitively imports {u}")
            elif u in mod_map:
                stack.extend(mod_map[u][2])

    # 4. Check lakefile.toml configuration (Wall 1 opt-in isolation) & Mathlib transitive closure
    lakefile_txt = (EFT_ROOT / "lakefile.toml").read_text(encoding="utf-8")
    lake_cfg = tomllib.loads(lakefile_txt)
    active_default_libs = [
        lib for lib in CANONICAL_DEFAULT_DOMAIN_LIBS if any(m.startswith(f"{lib}.") for m in disk_leans)
    ]
    active_domain_libs = [
        lib for lib in CANONICAL_DOMAIN_LIBS if any(m.startswith(f"{lib}.") for m in disk_leans)
    ]
    opt_in_stage10_libs: List[str] = []
    opt_in_stage11_libs: List[str] = []
    opt_in_research_libs: List[str] = []
    if len(disk_leans) == 0:
        if lake_cfg.get("defaultTargets") != []:
            errors.append("lakefile.toml must keep defaultTargets = [] while 0 .lean files are active")
    else:
        if lake_cfg.get("leanOptions", {}).get("autoImplicit") is not False:
            errors.append("lakefile.toml must set `[leanOptions] autoImplicit = false`")
        default_targets = lake_cfg.get("defaultTargets", [])
        if default_targets != active_default_libs:
            errors.append(
                f"lakefile.toml defaultTargets {default_targets} != active Stages 1-9 default libs {active_default_libs}"
            )
        for forbidden_def in (
            "RiemannHypothesis", "RiemannHypothesisDiscrete", "RiemannHypothesisComplexBridge",
            "RiemannHypothesisResearch", "GoldbachResearch", "TwinPrimesResearch", "GoldbachAnalyticLegacy",
        ):
            if forbidden_def in default_targets:
                errors.append(
                    f"Quarantine leak (Wall 1): `{forbidden_def}` MUST NEVER appear in lakefile.toml defaultTargets"
                )
        declared_default_libs: List[str] = []
        for lib_entry in lake_cfg.get("lean_lib", []):
            lname = lib_entry.get("name", "")
            if lname in OPT_IN_RESEARCH_LIBS:
                exp_roots, exp_globs = OPT_IN_RESEARCH_LIBS[lname]
                if lib_entry.get("roots") != exp_roots or lib_entry.get("globs") != exp_globs:
                    errors.append(f"{lname} must be scoped to {exp_roots[0]}")
                opt_in_research_libs.append(lname)
                continue
            if lname == "RiemannHypothesisDiscrete":
                if (
                    lib_entry.get("roots") != ["RiemannHypothesis.SingleSourceFlickerAndGaussBurau"]
                    or lib_entry.get("globs") != ["RiemannHypothesis.SingleSourceFlickerAndGaussBurau"]
                ):
                    errors.append("RiemannHypothesisDiscrete must be scoped strictly to #119 SingleSourceFlickerAndGaussBurau")
                opt_in_stage10_libs.append(lname)
                continue
            if lname == "RiemannHypothesisComplexBridge":
                if (
                    lib_entry.get("roots") != ["RiemannHypothesis.ComplexBridge"]
                    or lib_entry.get("globs") != ["RiemannHypothesis.ComplexBridge.+"]
                ):
                    errors.append("RiemannHypothesisComplexBridge must be scoped strictly to RiemannHypothesis.ComplexBridge.+")
                opt_in_stage10_libs.append(lname)
                continue
            if lname == "LegendreClosure":
                if (
                    lib_entry.get("roots") != ["LegendreClosure"]
                    or lib_entry.get("globs") != ["LegendreClosure.+"]
                ):
                    errors.append("LegendreClosure must be scoped strictly to LegendreClosure.+")
                opt_in_stage11_libs.append(lname)
                continue
            if lname not in CANONICAL_DEFAULT_DOMAIN_LIBS:
                errors.append(f"lakefile.toml declares non-canonical [[lean_lib]] `{lname}`")
            declared_default_libs.append(lname)
        if declared_default_libs != active_default_libs:
            errors.append(
                f"lakefile.toml default [[lean_lib]] list {declared_default_libs} != active Stages 1-9 libs {active_default_libs}"
            )
        if "RiemannHypothesis" in active_domain_libs and opt_in_stage10_libs != [
            "RiemannHypothesisDiscrete", "RiemannHypothesisComplexBridge"
        ]:
            errors.append(
                f"lakefile.toml Stage 10 opt-in libs {opt_in_stage10_libs} != ['RiemannHypothesisDiscrete', 'RiemannHypothesisComplexBridge']"
            )
        if "LegendreClosure" in active_domain_libs and opt_in_stage11_libs != ["LegendreClosure"]:
            errors.append(
                f"lakefile.toml Stage 11 opt-in libs {opt_in_stage11_libs} != ['LegendreClosure']"
            )

    # Check transitive Mathlib .lean import closure against .lake/packages/mathlib, packagesDir/mathlib, or sibling kernels
    mathlib_candidates: List[Path] = [EFT_ROOT / ".lake" / "packages" / "mathlib"]
    if "packagesDir" in lake_cfg:
        pkg_raw = Path(str(lake_cfg["packagesDir"]))
        pkg_resolved = pkg_raw if pkg_raw.is_absolute() else (EFT_ROOT / pkg_raw)
        mathlib_candidates.append(pkg_resolved / "mathlib")
    mathlib_candidates.extend([
        EFT_ROOT.parent / "ES_Zeros" / ".lake" / "packages" / "mathlib",
        EFT_ROOT.parent / "FiberSpace" / ".lake" / "packages" / "mathlib",
    ])
    mathlib_dir: Optional[Path] = None
    for cand in mathlib_candidates:
        try:
            if (
                cand.is_dir()
                and (cand / "Mathlib.lean").is_file()
                and (cand / "Mathlib" / "Topology" / "Order.lean").is_file()
            ):
                mathlib_dir = cand
                break
        except OSError:
            continue
    mathlib_closure_checked = 0
    if mathlib_dir is not None:
        ml_seen: Set[str] = set()
        ml_stack = sorted(discrete_mathlib_roots)
        while ml_stack:
            ml_mod = ml_stack.pop()
            if ml_mod in ml_seen or not ml_mod.startswith("Mathlib."):
                continue
            ml_seen.add(ml_mod)
            if MATHLIB_RC_RE.search(ml_mod):
                errors.append(
                    f"Quarantine leak: discrete Mathlib closure transitively imports `{ml_mod}`"
                )
                continue
            ml_file = mathlib_dir / (ml_mod.replace(".", "/") + ".lean")
            try:
                if not ml_file.is_file():
                    continue
                ml_txt = strip_lean_comments_and_strings(ml_file.read_text(encoding="utf-8", errors="ignore"))
            except OSError:
                continue
            mathlib_closure_checked += 1
            for sub_imp in re.findall(r"(?m)^\s*(?:public\s+)?import\s+(Mathlib\.\S+)\s*$", ml_txt):
                if sub_imp not in ml_seen:
                    ml_stack.append(sub_imp)
    if mathlib_closure_checked == 0 and len(discrete_mathlib_roots) > 0:
        warnings.append(
            "Mathlib .lean source tree not located; transitive R/C Mathlib closure checked 0 files"
        )

    # 5. Audit any active .lean files for forbidden tokens (code + comments), bare #print axioms,
    #    unused non-proof underscore carrier binders, Classical usage, namespaces, imports & line caps
    carrier_group_re = re.compile(r"\(([^():]+?)\s*:\s*([^()]+?)\)")
    classical_discrete_mods: List[str] = []
    for mod in sorted(disk_leans):
        lean_path = EFT_ROOT / (mod.replace(".", "/") + ".lean")
        raw = lean_path.read_text(encoding="utf-8")
        line_count = len(raw.splitlines())
        if line_count > 900:
            errors.append(f"{mod}: file length {line_count} lines exceeds LAW-5 hard cap 900")
        masked = strip_lean_comments_and_strings(raw)
        if not re.search(r"(?m)^\s*module\b", masked):
            errors.append(f"{mod}: missing `module` header")
        if "set_option autoImplicit false" not in masked:
            errors.append(f"{mod}: missing `set_option autoImplicit false`")
        if "@[expose] public section" not in masked:
            errors.append(f"{mod}: missing `@[expose] public section`")
        if mod in mod_map:
            lean_imps = re.findall(r"(?m)^\s*public import\s+(\S+)\s*$", masked)
            if lean_imps != mod_map[mod][2]:
                errors.append(
                    f"{mod}: active .lean public imports {lean_imps} != expected {mod_map[mod][2]}"
                )
        priv_imps = re.findall(r"(?m)^\s*import\s+(\S+)\s*$", masked)
        if priv_imps:
            errors.append(
                f"{mod}: undeclared private `import` lines forbidden: {priv_imps} "
                f"(all imports must be declared `public import`s in MODULES_167)"
            )
        if re.search(r"(?m)^\s*(?:public\s+)?import\s+ExactFlickerTheorem\.", masked):
            errors.append(f"{mod}: NS-1 violation (`import ExactFlickerTheorem.*` forbidden)")
        if f"namespace ExactFlickerTheorem.{mod}" not in masked:
            errors.append(f"{mod}: missing canonical `namespace ExactFlickerTheorem.{mod}`")
        if f"end ExactFlickerTheorem.{mod}" not in masked:
            errors.append(f"{mod}: missing canonical `end ExactFlickerTheorem.{mod}`")
        if LEGACY_NS_RE.search(masked) or LEGACY_IMPORT_RE.search(masked):
            errors.append(f"{mod}: NS-3 violation (legacy ESZeros/FiveUP/FiberSpace namespace/import found)")
        if re.search(r"(?m)^\s*#print\s+axioms\b", masked):
            errors.append(f"{mod}: bare `#print axioms` forbidden in library module (centralize in Tracking/Build_Audits/AxiomAudit.lean)")
        for bad_tok in FORBIDDEN_TOKENS:
            if re.search(rf"\b{bad_tok}\b", masked):
                errors.append(f"{mod}: forbidden token `{bad_tok}` found in executable code")
            elif re.search(rf"\b{bad_tok}\b", raw):
                errors.append(f"{mod}: forbidden token `{bad_tok}` found in comments/strings")
        if re.search(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", masked):
            errors.append(f"{mod}: forbidden custom `axiom` declaration found")
        for vars_str, btype in carrier_group_re.findall(masked):
            bt = btype.strip().split()[0] if btype.strip() else ""
            if bt in CARRIER_DATA_HEADS or bt.startswith(("Finset", "List", "Array", "ZMod")):
                for tok in vars_str.split():
                    if tok.startswith("_") and len(tok) > 1:
                        if (mod, tok) not in CARRIER_UNDERSCORE_ALLOWLIST:
                            errors.append(
                                f"{mod}: unused non-proof underscore carrier arg `({tok} : {btype.strip()})`"
                            )
        if mod not in quarantined_mods:
            if "Classical.propDecidable" in masked or re.search(r"(?m)^\s*open\s+Classical\b", masked):
                classical_discrete_mods.append(mod)
    if len(classical_discrete_mods) > 25:
        errors.append(
            f"Canonical non-quarantined Classical usage count {len(classical_discrete_mods)} exceeds v1.15.3 ratchet cap 25: {classical_discrete_mods}"
        )

    # 6. Audit Declaration-Level Specsheets (legacy #001..#152; #153+ decoupled per v1.16.0 maintenance policy)
    LEGACY_SPECSHEET_CAP = 152
    spec_mods_seen: Dict[str, int] = {}
    master_index = SPECSHEETS_DIR / "00_Master_Specsheet_Index.md"
    if not master_index.exists():
        errors.append("Missing Specsheets/00_Master_Specsheet_Index.md")
    else:
        idx_txt = master_index.read_text(encoding="utf-8")
        check_markdown_fences(idx_txt, master_index.name, errors)
        if ".gemini/" in idx_txt:
            errors.append(f"{master_index.name}: ephemeral `.gemini/` path found")

    stage_spec_files = sorted(SPECSHEETS_DIR.glob("Stage*_Specsheet.md"))
    if len(stage_spec_files) != 12:
        errors.append(f"Expected 12 Stage*_Specsheet.md files, found {len(stage_spec_files)}")
    sec_re = re.compile(r"(?m)^## `#(\d{3})` — `([^`]+)`(.*)$")
    lean_block_re = re.compile(r"```lean\n(.*?)```", re.DOTALL)
    expected_by_idx = {
        idx: (mod, imps, quar)
        for idx, (_, _, mod, imps, quar) in enumerate(MODULES_138, start=1)
        if idx <= LEGACY_SPECSHEET_CAP
    }
    legacy_expected_mods = {
        mod
        for idx, (_, _, mod, _, _) in enumerate(MODULES_138, start=1)
        if idx <= LEGACY_SPECSHEET_CAP
    }
    for sp_path in stage_spec_files:
        sp_txt = sp_path.read_text(encoding="utf-8")
        check_markdown_fences(sp_txt, sp_path.name, errors)
        if re.search(r"[\x80-\x9f]", sp_txt):
            errors.append(f"{sp_path.name}: C1 control characters (mojibake) found")
        if ".gemini/" in sp_txt:
            errors.append(f"{sp_path.name}: ephemeral `.gemini/` path found")
        matches = list(sec_re.finditer(sp_txt))
        for m_i, match in enumerate(matches):
            idx_num = int(match.group(1))
            mod_name = match.group(2)
            tail = match.group(3)
            sec_start = match.end()
            sec_end = matches[m_i + 1].start() if m_i + 1 < len(matches) else len(sp_txt)
            sec_body = sp_txt[sec_start:sec_end]
            if mod_name in spec_mods_seen:
                errors.append(f"Duplicate module in specsheets: {mod_name}")
            spec_mods_seen[mod_name] = idx_num
            if idx_num not in expected_by_idx:
                errors.append(f"{sp_path.name}: invalid module index #{idx_num:03d}")
                continue
            exp_mod, exp_imps, exp_quar = expected_by_idx[idx_num]
            if mod_name != exp_mod:
                errors.append(
                    f"{sp_path.name}: index #{idx_num:03d} expected {exp_mod}, got {mod_name}"
                )
            if exp_quar and "QUARANTINED" not in tail and "quarantined_rc: true" not in sec_body:
                errors.append(f"{sp_path.name}: quarantined module {mod_name} not marked QUARANTINED")
            if not exp_quar and "quarantined_rc: false" not in sec_body:
                errors.append(f"{sp_path.name}: non-quarantined module {mod_name} missing quarantined_rc: false")
            blocks = lean_block_re.findall(sec_body)
            if len(blocks) < 2:
                errors.append(f"{sp_path.name}: {mod_name} has fewer than 2 lean code blocks (header + decls)")
                continue
            hdr_masked = strip_lean_comments_and_strings(blocks[0])
            hdr_imps = re.findall(r"(?m)^\s*public import\s+(\S+)\s*$", hdr_masked)
            if hdr_imps != exp_imps:
                errors.append(
                    f"{sp_path.name}: {mod_name} public imports {hdr_imps} != expected {exp_imps}"
                )
            if f"namespace ExactFlickerTheorem.{mod_name}" not in hdr_masked:
                errors.append(f"{sp_path.name}: {mod_name} missing canonical namespace")
            for b_idx, blk in enumerate(blocks):
                blk_masked = strip_lean_comments_and_strings(blk)
                if re.search(r"[\U0001D400-\U0001D7FF]", blk_masked):
                    errors.append(
                        f"{sp_path.name}: {mod_name} block {b_idx} contains astral Mathematical Script char"
                    )
                if LEGACY_NS_RE.search(blk_masked):
                    errors.append(
                        f"{sp_path.name}: {mod_name} block {b_idx} contains legacy namespace (NS-3)"
                    )
                for bad_tok in FORBIDDEN_TOKENS:
                    if re.search(rf"\b{bad_tok}\b", blk_masked):
                        errors.append(
                            f"{sp_path.name}: {mod_name} block {b_idx} contains forbidden token `{bad_tok}`"
                        )
                if re.search(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b", blk_masked):
                    errors.append(f"{sp_path.name}: {mod_name} block {b_idx} contains custom `axiom`")

    missing_specs = sorted(legacy_expected_mods - set(spec_mods_seen.keys()))
    if missing_specs:
        errors.append(f"Modules missing from Specsheets/: {missing_specs}")

    # 7. Check baseline SHA-256 hashes on unactivated stubs & config files
    hash_status: Dict[str, Dict[str, object]] = {}
    for rel_str, expected_hash in PINNED_BASELINE_SHA256.items():
        if rel_str == "lakefile.toml" and len(disk_leans) > 0:
            hash_status[rel_str] = {"skipped_reason": "active_lean_modules_present", "match": True}
            continue
        if rel_str.endswith(".leanholder"):
            stub_mod = ".".join(Path(rel_str).with_suffix("").parts)
            if stub_mod in disk_leans and not (EFT_ROOT / rel_str).exists():
                hash_status[rel_str] = {"skipped_reason": "promoted_to_lean", "match": True}
                continue
        fpath = EFT_ROOT / rel_str
        if not fpath.exists():
            errors.append(f"Baseline file missing: {rel_str}")
            continue
        actual_hash = sha256_file(fpath)
        ok = actual_hash == expected_hash
        hash_status[rel_str] = {"expected": expected_hash, "actual": actual_hash, "match": ok}
        if not ok:
            errors.append(f"SHA-256 mismatch on {rel_str}: expected {expected_hash}, got {actual_hash}")

    for root_child in sorted(EFT_ROOT.iterdir()):
        if root_child.is_file() and root_child.name not in {".gitignore", "CurrentInstructions-FromJesse.txt", "README.MD", "README.md"}:
            if root_child.name not in PINNED_BASELINE_SHA256:
                errors.append(f"Unpinned root file in ExactFlickerTheorem/: {root_child.name}")

    # 8. Verify Canonical_Namespace_Tracker.md parity across all 138 modules
    ns_tracker_md = TRACKING_DIR / "Canonical_Namespace_Tracker.md"
    ns_tracker_verified = False
    if not ns_tracker_md.exists():
        errors.append("Missing Tracking/Canonical_Namespace_Tracker.md")
    else:
        ns_txt = ns_tracker_md.read_text(encoding="utf-8")
        check_markdown_fences(ns_txt, ns_tracker_md.name, errors)
        if ".gemini/" in ns_txt:
            errors.append("Canonical_Namespace_Tracker.md: ephemeral `.gemini/` path found")
        if "structure CanonicalNamespaceStructure" not in ns_txt:
            errors.append("Canonical_Namespace_Tracker.md: missing `structure CanonicalNamespaceStructure`")
        missing_ns_rows: List[str] = []
        for entry in namespace_entries:
            idx_tag = f"`#{entry['moduleIndex']:03d}`"
            imp_tag = f"`{entry['importPath']}`"
            ns_tag = f"`{entry['canonicalNamespace']}`"
            if idx_tag not in ns_txt or imp_tag not in ns_txt or ns_tag not in ns_txt:
                missing_ns_rows.append(str(entry["importPath"]))
        if missing_ns_rows:
            errors.append(f"Canonical_Namespace_Tracker.md missing entries: {missing_ns_rows}")
        else:
            ns_tracker_verified = True

    frozen_stage10_bridge_check = check_frozen_stage10_bridge(errors)
    axiom_audit_check = check_axiom_audit_duplicates(errors)

    # Repo-wide domain library LAW-5 <= 900L sweep across all 11 domain libraries
    # (excludes .lake/, _a_NOTES/, archived research/ snapshots, and Tracking/Build_Audits/AxiomAudit.lean)
    repo_lines_gt_900: List[str] = []
    research_roots_slash = (
        "Goldbach/Research/",
        "TwinPrimes/Research/",
        "RiemannHypothesis/Research/",
        "Goldbach/AnalyticLegacy/",
    )
    for lib in CANONICAL_DOMAIN_LIBS:
        lib_dir = EFT_ROOT / lib
        if not lib_dir.is_dir():
            continue
        for p in sorted(lib_dir.rglob("*.lean")):
            rel_path = p.relative_to(EFT_ROOT)
            if ".lake" in rel_path.parts or "_a_NOTES" in rel_path.parts or "research" in rel_path.parts:
                continue
            rel = rel_path.as_posix()
            if rel == "Tracking/Build_Audits/AxiomAudit.lean":
                continue
            lc = len(p.read_text(encoding="utf-8").splitlines())
            if lc > 900:
                repo_lines_gt_900.append(rel)
                mod_name = ".".join(rel_path.with_suffix("").parts)
                is_canonical = mod_name in disk_leans
                is_research = rel.startswith(research_roots_slash) and (
                    audit_research or write_research_baseline
                )
                if not is_canonical and not is_research:
                    errors.append(f"Repo-wide LAW-5 hard cap ({rel}): file length {lc} lines exceeds 900")

    research_audit_summary: Optional[Dict[str, object]] = None
    if audit_research or write_research_baseline:
        research_audit_summary = run_research_audit(
            mathlib_dir=mathlib_dir,
            quarantined_mods=quarantined_mods,
            write_baseline=write_research_baseline,
            errors=errors,
        )

    stage_counts: Dict[str, int] = {}
    for _, stg_name, _, _, _ in MODULES_172:
        stage_counts[stg_name] = stage_counts.get(stg_name, 0) + 1

    rh_discrete_count = sum(1 for s, _, _, _, q in MODULES_172 if s == 10 and not q)
    rh_complex_count = sum(1 for s, _, _, _, q in MODULES_172 if s == 10 and q)
    legendre_discrete_count = sum(1 for s, _, _, _, q in MODULES_172 if s == 11 and not q)
    main_backbone_count = sum(1 for s, *_ in MODULES_172 if s <= 8)
    today_iso = utc_today_iso()

    report: Dict[str, object] = {
        "version": "1.22.0",
        "date": today_iso,
        "kernel_root": str(EFT_ROOT),
        "passed": len(errors) == 0,
        "total_crosswalk_modules": len(MODULES_145),
        "main_backbone_modules": main_backbone_count,
        "parked_twin_primes_modules": sum(1 for s, *_ in MODULES_145 if s == 9),
        "rh_discrete_modules": rh_discrete_count,
        "rh_complex_quarantined_modules": rh_complex_count,
        "legendre_discrete_modules": legendre_discrete_count,
        "quarantined_rc_modules": sorted(quarantined_mods),
        "active_lean_modules": len(disk_leans),
        "active_domain_libs": active_domain_libs,
        "opt_in_stage10_libs": opt_in_stage10_libs,
        "opt_in_stage11_libs": opt_in_stage11_libs,
        "opt_in_research_libs": opt_in_research_libs,
        "leanholder_stubs_on_disk": len(disk_stubs),
        "acyclic_dag_verified": len(topo_order) == len(MODULES_145),
        "rc_quarantine_verified": not any("Quarantine leak" in e for e in errors),
        "mathlib_closure_files_checked": mathlib_closure_checked,
        "canonical_classical_discrete_files": len(classical_discrete_mods),
        "canonical_namespace_tracker_verified": ns_tracker_verified,
        "specsheets_verified_modules": len(spec_mods_seen),
        "stage_counts": stage_counts,
        "frozen_stage10_bridge_check": frozen_stage10_bridge_check,
        "axiom_audit_check": axiom_audit_check,
        "repo_lines_gt_900": len(repo_lines_gt_900),
        "repo_lines_gt_900_files": repo_lines_gt_900,
        "lines_gt_900": len(repo_lines_gt_900),
        "pure_discrete_classical_violations": (
            research_audit_summary["pure_discrete_classical_violations"]
            if isinstance(research_audit_summary, dict)
            else None
        ),
        "research_audit": research_audit_summary,
        "errors": errors,
        "warnings": warnings,
        "baseline_sha256_checks": hash_status,
    }

    if write_json:
        crosswalk_json = {
            "version": "1.17.0",
            "date": today_iso,
            "total_modules": len(MODULES_145),
            "main_backbone_modules": main_backbone_count,
            "parked_twin_primes_modules": sum(1 for s, *_ in MODULES_145 if s == 9),
            "rh_discrete_modules": rh_discrete_count,
            "rh_complex_quarantined_modules": rh_complex_count,
            "legendre_discrete_modules": legendre_discrete_count,
            "authoritative_stage3_4_spec": "ExactFlickerTheorem/_a_NOTES/Conversations/IdeasConvoContinued.pdf",
            "canonical_namespace_tracker": "ExactFlickerTheorem/Tracking/Canonical_Namespace_Tracker.md",
            "modules": [
                {
                    "index": idx,
                    "stage": stg_num,
                    "folder": stg_name,
                    "module": mod,
                    "canonical_namespace": f"ExactFlickerTheorem.{mod}",
                    "stub_path": mod.replace(".", "/") + ".leanholder",
                    "direct_public_imports": imps,
                    "quarantined_rc": quar,
                }
                for idx, (stg_num, stg_name, mod, imps, quar) in enumerate(MODULES_145, start=1)
            ],
        }
        (TRACKING_DIR / "Crosswalk_Ledger_v1.json").write_text(
            json.dumps(crosswalk_json, indent=2) + "\n", encoding="utf-8"
        )
        namespace_json = {
            "version": "1.17.0",
            "date": today_iso,
            "schema": "CanonicalNamespaceStructure",
            "kernel_root": "ExactFlickerTheorem",
            "total_modules": len(namespace_entries),
            "rules": [
                "NS-1: public import omits `ExactFlickerTheorem.`; namespace/end always prefix `ExactFlickerTheorem.`",
                "NS-2: Cross-domain resolves via `<DomainLib>.*`; sibling subpackage requires `<Subpackage>.<Stem>.*`",
                "NS-3: Legacy root namespaces (`ESZeros`, `ES_Zeros`, `FiveUP`, `FiberSpace`) are hard-blocked",
                "NS-4: UpperCamelCase types; lowerCamelCase defs (`Exec`/`Q`/`Int`/`Z` suffixes); lower_snake_case theorems",
                "NS-5: GUARD-24 reserves `p_1, p_2` exclusively for prime target pairs (`d, u` for composite divisors)",
                "NS-6: Exact character-for-character directory/stem preservation across all 11 domain folders and 12 subpackages",
            ],
            "modules": namespace_entries,
        }
        (TRACKING_DIR / "Canonical_Namespace_Tracker.json").write_text(
            json.dumps(namespace_json, indent=2) + "\n", encoding="utf-8"
        )
        tracker_json = {
            "version": "1.17.0",
            "date": today_iso,
            "toolchain": (EFT_ROOT / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "default_targets_staged_empty": len(disk_leans) == 0,
            "total_modules": len(MODULES_145),
            "active_lean_modules": len(disk_leans),
            "canonical_classical_discrete_files": len(classical_discrete_mods),
            "opt_in_stage10_libs": opt_in_stage10_libs,
            "opt_in_stage11_libs": opt_in_stage11_libs,
            "opt_in_research_libs": opt_in_research_libs,
            "stage_counts": stage_counts,
            "enforced_laws": [
                "LAW-1: Single Prime Carrier via FTDMPrimeSourceGenerator Set.ext weld",
                "LAW-2: GUARD-44 / PREF-1 No CRT-Alone — Mandatory Wave-Shear-Lighthouse & Residual Quotient (Q, r)",
                "LAW-3: PREF-2 / PREF-4 Untrimmed NativeOmega OMC/MUR Ledgers & Modulated RSC Continuity Through Capstones",
                "LAW-4: Strict 4-Wall Pure-N/Z/Z[i]/Q Spine with RealNumbers, ComplexExtensionTopology, ComplexReciprocalRules & opt-in RiemannHypothesis.ComplexBridge.* Quarantined (150 discrete / 15 quarantined)",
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
    parser = argparse.ArgumentParser(description="Audit ExactFlickerTheorem 172-module DAG, 4-wall quarantine & research debt ratchet (v1.22.0)")
    parser.add_argument(
        "--write-json",
        action="store_true",
        help="Write Crosswalk, Canonical Namespace, Theory Tracker, and Baseline Audit JSON files",
    )
    parser.add_argument(
        "--strict-mathlib",
        action="store_true",
        help="Fail if Mathlib .lean source tree is unavailable (`mathlib_closure_files_checked == 0`)",
    )
    parser.add_argument(
        "--audit-research",
        action="store_true",
        help="Audit all Research & AnalyticLegacy files against zero-tolerance hard blocks, LAW-4 closure, pure-discrete Classical guardrail, and research_legacy_baseline_v1_17_0.json",
    )
    parser.add_argument(
        "--write-research-baseline",
        action="store_true",
        help="Freeze current pre-existing legacy research debt into research_legacy_baseline_v1_17_0.json (preserving v1.15.3; rejects lines_gt_900 > 0, Classical violations, or v1.15.3 module debt)",
    )
    args = parser.parse_args()
    rep = run_audit(
        write_json=args.write_json,
        audit_research=args.audit_research,
        write_research_baseline=args.write_research_baseline,
    )
    if args.strict_mathlib and rep["mathlib_closure_files_checked"] == 0:
        rep["errors"].append("Strict Mathlib mode: mathlib_closure_files_checked == 0")
        rep["passed"] = False
    ra = rep.get("research_audit")
    ra_str = (
        f" | research_files={ra['files_scanned']} (zero_debt={ra['zero_debt_files']}, "
        f"baselined={ra['baselined_legacy_files']}, gt900={ra['lines_gt_900']}, "
        f"classical_violations={len(ra['pure_discrete_classical_violations'])})"
        if isinstance(ra, dict)
        else ""
    )
    print(
        f"ExactFlickerTheorem Audit v1.17.0: passed={rep['passed']} | "
        f"modules={rep['total_crosswalk_modules']} (backbone={rep['main_backbone_modules']}, "
        f"twin={rep['parked_twin_primes_modules']}, rh_discrete={rep['rh_discrete_modules']}, "
        f"rh_complex_quarantined={rep['rh_complex_quarantined_modules']}, "
        f"legendre_discrete={rep['legendre_discrete_modules']}) | "
        f"stubs={rep['leanholder_stubs_on_disk']} | active_lean={rep['active_lean_modules']} | "
        f"classical_discrete={rep['canonical_classical_discrete_files']} | "
        f"specsheets={rep['specsheets_verified_modules']}/152 | "
        f"namespaces={rep['canonical_namespace_tracker_verified']} | "
        f"DAG_acyclic={rep['acyclic_dag_verified']} | "
        f"RC_quarantine={rep['rc_quarantine_verified']} (mathlib_files={rep['mathlib_closure_files_checked']}) | "
        f"repo_gt900={rep['repo_lines_gt_900']} | "
        f"frozen_bridge={rep['frozen_stage10_bridge_check']['match']} | "
        f"axiom_audit_ok={rep['axiom_audit_check']['passed']}"
        f"{ra_str}"
    )
    if rep["warnings"]:
        for warn in rep["warnings"]:
            print(f"  WARN: {warn}", file=sys.stderr)
    if rep["errors"]:
        for err in rep["errors"]:
            print(f"  ERROR: {err}", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
