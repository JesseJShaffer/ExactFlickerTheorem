"""Compile and kernel-replay the local transfer against a compatible built EFT project."""
import argparse
from pathlib import Path
import os
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
EFT = HERE.parents[1]
PREREQUISITE = Path("RiemannHypothesis/Research/AllDegreeLaguerreKernelSplitAndReciprocalJensenBridge")
TRANSFER = Path("research/PrefixGoal/RealZeroJensenTransfer")
MODULES = {
    TRANSFER.with_name("SquareDiskZeroProducts"): {
        "exists_disk_zero_polynomial", "exists_real_polynomial_limit"},
    TRANSFER: {
        "schur_binomial_eq_jensen", "all_jensen_of_polynomial_limits",
        "all_jensen_of_local_polynomial_limit", "all_jensen_of_real_factor_products",
        "square_zero_location", "family_square_nonzero_right", "family_zero_locations"},
    TRANSFER.with_name("PhysicalThetaJensen"): {
        "family_envelope", "family_integral_and_summability", "family_small_exponential_type",
        "all_jensen_iff_real_zeros", "all_jensen_of_arithmetic_zero_theorems",
        "finite_radial_exclusion", "finite_height_exclusion", "all_jensen_iff_radial_credit",
        "all_jensen_of_unbounded_log_saving", "finite_angular_exclusion",
        "cluster_radial_credit", "all_jensen_of_angular_savings",
        "finite_annular_exclusion", "all_jensen_of_annular_credits",
        "finite_annular_angular_exclusion", "all_jensen_of_annular_angular_credits",
        "finite_annular_support", "all_jensen_of_transverse_credits"},
    TRANSFER.with_name("FrequencyDiskBisection"): {
        "frequency_zero_strip", "all_jensen_iff_frequency_real", "unit_disk_children",
        "all_jensen_iff_unit_bisections", "all_jensen_iff_dense_bisections",
        "mesh_transverse_bound", "missed_split_measure", "swept_unit_loss",
        "all_jensen_iff_unit_count_bound", "all_jensen_iff_interval_counts",
        "transverse_square_coordinate", "outside_strip_first_moment", "frequency_analytic"},
    TRANSFER.with_name("PrimeRailPrefix"): {
        "combinedFrequency_zero", "all_families_iff_combined_real", "all_families_of_dirichlet_right",
        "chord_tent", "chord_tent_le", "quartic_anchor_width", "combinedFrequency_order",
        "residue_denominator", "reciprocal_three_moments", "finite_chord_debit", "inside_cell_floor",
        "quartic_gap_width", "principal_chord_excess"},
}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def run(command, **kwargs):
    result = subprocess.run(command, cwd=EFT, text=True, **kwargs)
    if result.returncode and result.stdout:
        print(result.stdout, flush=True)
    result.check_returncode()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lake-project", type=Path, default=EFT,
                        help="Lean 4.36 EFT project with prebuilt imports")
    project = parser.parse_args().lake_project.resolve()
    lake = ["lake", "-d", str(project), "env"]
    library = project / ".lake/build/lib/lean"
    original = library / "RiemannHypothesis"
    search = run(lake + ["printenv", "LEAN_PATH"], stdout=subprocess.PIPE).stdout.strip()
    with tempfile.TemporaryDirectory(prefix=".transfer-", dir=HERE) as directory:
        overlay = Path(directory)
        for source in [original, original/"Research"]:
            target = overlay/source.relative_to(library)
            target.mkdir(parents=True, exist_ok=True)
            for child in source.iterdir():
                if child == original/"Research" or child.name.startswith(PREREQUISITE.name + "."):
                    continue
                (target/child.name).symlink_to(child.resolve(), target_is_directory=child.is_dir())
        (overlay/TRANSFER.parent).mkdir(parents=True)
        env = lake + ["env", "LEAN_PATH=" + str(overlay) + os.pathsep + search]
        for module in [PREREQUISITE, *MODULES]:
            output = run(env + ["lean", "-DwarningAsError=true", "-o",
                                str((overlay/module).with_suffix(".olean")),
                                str(module.with_suffix(".lean"))], stdout=subprocess.PIPE).stdout
            if module == PREREQUISITE:
                continue
            audits = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]+)\]", output)
            names = {name.rsplit(".", 1)[-1] for name, _ in audits}
            if names != MODULES[module] or len(audits) != len(names):
                raise RuntimeError("Missing or unexpected theorem audit:\n" + output)
            for name, axioms in audits:
                if not {axiom.strip() for axiom in axioms.split(",")} <= ALLOWED_AXIOMS:
                    raise RuntimeError("Unexpected axioms for " + name + ": " + axioms)
                print(name, " ".join(axioms.split()), flush=True)
        for module in MODULES:
            run(env + ["leanchecker", "--verbose", ".".join(module.parts)])


if __name__ == "__main__":
    main()
