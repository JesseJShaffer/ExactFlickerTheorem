"""Engine 4: Newtonian Transformations (`#156`, `25-M3b`), `n = D * T^2` Absorber Channels,
`shadowBombQuad` (`Delta^3 f = 0`), `PlacedShadowWitness` (`RW-2` carrier welding Exact Flicker
placement to Shadow Step + `#146` `NativeOmegaV4`), and active `P37-D` Newtonian Jet.

Note: Narrow Skill G8 remains permanently sealed (`R48A-GUARD-G8-01`).
Pulls strictly from Precomputed Spaces #1 & #2. Zero re-sieving, zero floats.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Dict, List, Sequence, Tuple

from ..ref.space_access import (
    EFTSpace,
    lifted_quotient_shear,
    omc_defect,
    wave_shear_quotient_witness,
)
from ..ref.spec_contracts import lean_spec

NEWTON_CH3_NAMES: Tuple[str, ...] = ("Unit", "PA", "CombK", "NewtonN")


@dataclass(frozen=True)
class PlacedShadowWitness:
    """`RW-2` Unified Native Carrier uniting Exact Flicker placement, `#146` Rotor,
    OMC Defect/Depth, and `#156` Newtonian Shadow Step (Zero Scalar Information Drop)."""

    x: int
    anchor_A: int
    divisor_d: int
    t_wave: int
    r_slot: int
    u_cof: int
    rem: int
    q_lifted: int
    r_lifted: int
    y_owner: int
    z_owner_cof: int
    gpf: int
    rsc_R: int
    rsc_S: int
    rsc_C: int
    abs_D: int
    abs_T: int
    small_omega: int
    big_omega: int
    active_sqrt_owners: int
    newton_ch3: int
    species14_id: int
    quarter_phase: int
    rotor_re: int
    rotor_im: int
    chi4: int
    neg_defect30: int
    lemn_sq_norm_sq: int
    is_prime: bool


class NewtonianTransformEngine:
    """Newtonian Shadow Step, `D*T^2` channel engine, and `PlacedShadowWitness` constructor."""

    def __init__(self, space: EFTSpace) -> None:
        self.space = space

    @lean_spec("#156", "ExactSpecies.PseudoPrimeAbsorber_DT2", "Nat -> Dict")
    def decompose_absorber(self, x: int) -> Dict[str, Any]:
        rec = self.space.cardinal(x)
        return {
            "x": x,
            "D": rec.abs_D,
            "T": rec.abs_T,
            "identity_exact": (rec.abs_D * rec.abs_T * rec.abs_T == x),
            "channel_id": rec.newton_ch3,
            "channel_name": NEWTON_CH3_NAMES[rec.newton_ch3],
            "pseudo9_id": rec.pseudo9_id,
        }

    @lean_spec("#156", "NewtonShadowStep.shadowBombQuad", "Int -> Int -> Int -> Int -> Dict")
    def shadow_bomb_quad_step(self, a: int, b: int, c: int, t0: int) -> Dict[str, Any]:
        """Verify discrete Newtonian quadratic law `f(t) = a*t^2 + b*t + c` (`Delta^3 f == 0`)
        plus `source_step`, `profile_step`, and `crest_jump` transitions."""
        vals = [a * (t0 + k) ** 2 + b * (t0 + k) + c for k in range(5)]
        d1 = [vals[i + 1] - vals[i] for i in range(4)]
        d2 = [d1[i + 1] - d1[i] for i in range(3)]
        d3 = [d2[i + 1] - d2[i] for i in range(2)]
        return {
            "vals": vals,
            "first_diffs_source_step": d1,
            "second_diffs_profile_step": d2,
            "third_diffs_crest_jump": d3,
            "delta2_const_2a": all(v == 2 * a for v in d2),
            "delta3_zero_exact": all(v == 0 for v in d3),
        }

    @lean_spec("RW-2", "PlacedShadowWitness_UnifiedCarrier", "Nat -> Nat -> Nat -> Nat -> PlacedShadowWitness")
    def build_placed_shadow_witness(
        self, anchor_A: int, divisor_d: int, lift_p: int, x: int
    ) -> PlacedShadowWitness:
        """Construct lossless `RW-2` `PlacedShadowWitness` directly from Spaces #1 & #2."""
        cr = self.space.cardinal(x)
        lr = self.space.complex_rec(x)
        ws = wave_shear_quotient_witness(anchor_A, divisor_d, x)
        q_pd, r_pd = lifted_quotient_shear(x, divisor_d, lift_p)
        re_v, im_v = lr.rotor
        return PlacedShadowWitness(
            x=x,
            anchor_A=anchor_A,
            divisor_d=divisor_d,
            t_wave=ws["t_wave"],
            r_slot=ws["r_slot"],
            u_cof=ws["u_cof"],
            rem=ws["rem"],
            q_lifted=q_pd,
            r_lifted=r_pd,
            y_owner=cr.y_owner,
            z_owner_cof=cr.z_owner_cof,
            gpf=cr.gpf,
            rsc_R=cr.rsc_R,
            rsc_S=cr.rsc_S,
            rsc_C=cr.rsc_C,
            abs_D=cr.abs_D,
            abs_T=cr.abs_T,
            small_omega=cr.small_omega,
            big_omega=cr.big_omega,
            active_sqrt_owners=cr.active_sqrt_owners,
            newton_ch3=cr.newton_ch3,
            species14_id=cr.species14_id,
            quarter_phase=lr.quarter_phase,
            rotor_re=re_v,
            rotor_im=im_v,
            chi4=cr.chi4,
            neg_defect30=lr.neg_defect30,
            lemn_sq_norm_sq=lr.lemn_sq_norm_sq,
            is_prime=cr.is_prime,
        )

    @lean_spec("P37-D", "KuramaTail9PeelToCutMultiplicityAndG8SealBridge.live_pole_newtonian_factor", "Sequence Int -> Dict")
    def live_pole_newtonian_jet(self, eval_points: Sequence[int]) -> Dict[str, Any]:
        """Exact Lean `P37-D` identity `h - ((-1)*(1 + h)^2 + (1 + h)^3) == -(h^2)*(h + 2)`
        at rational perturbations `h = 1/k`, with non-vanishing leading jet `-2 != 0`
        (strictly separate from permanently sealed `Skill G8`)."""
        rows: List[Dict[str, Any]] = []
        for k in eval_points:
            if k == 0:
                continue
            h = Fraction(1, k)
            lhs = h - ((-1) * (1 + h) ** 2 + (1 + h) ** 3)
            rhs = -(h * h) * (h + 2)
            rows.append(
                {
                    "k": k,
                    "h": str(h),
                    "lhs": str(lhs),
                    "rhs": str(rhs),
                    "leading_jet_coeff": -2,
                    "identity_exact": (lhs == rhs),
                }
            )
        return {
            "leading_jet_coeff": -2,
            "g8_sealed": True,
            "all_exact": all(r["identity_exact"] for r in rows),
            "evaluations": rows,
        }

    @lean_spec("#156", "NewtonianChannelPartition", "Nat -> Nat -> Dict")
    def window_newtonian_channel_profile(self, lo: int, hi: int) -> Dict[str, Any]:
        """Exact `PA | CombK | NewtonN` + `x²`-absorber `T` profile across `[lo, hi]` from Space #1."""
        ch_counts = [0, 0, 0, 0]
        absorber_T_gt1 = 0
        sq_immune_newton = 0
        for x in range(max(1, lo), min(self.space.limit_N, hi) + 1):
            cr = self.space.cardinal(x)
            ch_counts[cr.newton_ch3] += 1
            if cr.abs_T > 1:
                absorber_T_gt1 += 1
            if cr.newton_ch3 == 3 and (cr.mod30 in (7, 11, 13, 17, 23, 29)):
                sq_immune_newton += 1
        _ = omc_defect
        return {
            "lo": lo,
            "hi": hi,
            "channel_counts": {NEWTON_CH3_NAMES[i]: ch_counts[i] for i in range(4)},
            "absorber_T_gt1_count": absorber_T_gt1,
            "newton_in_non_sq_mod30_lanes": sq_immune_newton,
            "total_exact": (sum(ch_counts) == (min(self.space.limit_N, hi) - max(1, lo) + 1)),
        }
