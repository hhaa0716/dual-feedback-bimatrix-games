"""Replay the finite mathematical checks and archived experimental certificates."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import subprocess
import sys
import time


QUICK = (
    ("short-horizon/verify.py",),
    ("verification/project-kernel-audit/check.py",),
    ("verification/second-native-evaluation/verify.py",),
    ('verification/target-19835/check_frozen.py',),
    ('verification/target-19835/occupancy/ledger.py',),
    ('verification/target-19835/occupancy/check_faces.py',),
    ('verification/target-19835/official35.py',),
    ('verification/target-19836/time_ledger.py',),
    ("verification/check_two_moment_constants.py",),
    ("verification/cert-19874/verify_transfer.py", "transfer_19874.json"),
    ("verification/br-update/tuned/check_tuned.py",),
    ("verification/br-update/tuned/verify_03A_rational_witness.py",),
    ("experiments/ts-postprocessing/audit_paired.py",),
    ("verification/trajectory/proof198520/ledger.py",),
    ("verification/trajectory/proof198520/check_ablation.py",),
    ("verification/trajectory/check_static.py",),
    ("verification/trajectory/check_boundary_schedule.py",),
    ("verification/cross-round/check_burn.py",),
    ("verification/trajectory/proof_cross/replay_cross.py", "--mode", "ledger"),
    ("verification/br-update/obstruction/check_exact_gate_minimax.py",),
)

FULL = (
    ("short-horizon/verify.py",),
    ("verification/project-kernel-audit/check.py",),
    ("verification/second-native-evaluation/verify.py",),
    ('verification/target-19835/check_frozen.py',),
    ('verification/target-19835/occupancy/ledger.py',),
    ('verification/target-19835/occupancy/check_faces.py',),
    ('verification/target-19835/official35.py',),
    ('verification/target-19836/time_ledger.py',),
    ('verification/target-19835/cross29_tune/cover.py', '../candidate.json', '--vmin', '53/200', '--cut', '.1591', '--mode', 'binary'),
    ('verification/target-19835/cross29_tune/cover.py', '../candidate.json', '--vmin', '53/200', '--cut', '.1591', '--mode', 'cube', '--shards', '12'),
    ('verification/target-19836/replay_frozen.py', 'integer', '--jobs', '4'),
    ('verification/target-19836/replay_frozen.py', 'binary', '--jobs', '4'),
    ("verification/check_two_moment_constants.py",),
    ("verification/check_explicit_kernel.py",),
    ("verification/check_feedback_oscillation.py",),
    ("verification/check_mesh_rate.py",),
    ("verification/check_realized_barrier.py",),
    ("verification/verify_gate_class.py",),
    ("verification/verify_joint_gate_barrier.py",),
    ("verification/verify_kernel_cone.py",),
    ("verification/verify_kernel_growth.py",),
    ("verification/verify_tail.py",),
    ("verification/check_certificate_binding.py",),
    ("verification/check_bridge.py",),
    ("verification/check_certificate_points.py",),
    ("verification/run_primary_certificate.py",),
    ("verification/cert-198724/verify.py",),
    ("verification/br-update/native/verify.py",),
    ("verification/br-update/tuned/replay.py",),
    ("verification/br-update/tuned/check_tuned.py",),
    ("verification/br-update/obstruction/check_arbitrary_gate.py",),
    ("verification/br-update/tuned/check_published_points.py",),
    ("verification/trajectory/check_static.py",),
    ("verification/trajectory/check_exposed_family.py",),
    ("verification/trajectory/check_native_switch.py",),
    ("verification/trajectory/check_selector_overlap.py",),
    ("verification/trajectory/check_uniform.py",),
    ("verification/trajectory/check_causal.py",),
    ("verification/trajectory/check_collision.py",),
    ("verification/trajectory/check_old_envelope.py",),
    ("verification/trajectory/check_constant.py", "--full"),
    ("verification/trajectory/proof198520/replay.py",),
    ("verification/trajectory/proof198520/check_ablation.py",),
    ("verification/trajectory/check_boundary_schedule.py",),
    ("verification/cross-round/check_burn.py",),
    ("verification/trajectory/proof_cross/replay_cross.py",),
    ("verification/trajectory/proof_cross/check_cap_witness.py",),
    ("verification/cross-round/check_variable_groups.py",),
    ("verification/cross-round/verify_sharp.py",),
    ("verification/cross-round/check_translation.py",),
    ("verification/cross-round/check_unique.py",),
    ("verification/cross-round/check_window_score.py",),
    ("verification/br-update/tuned/verify_03A_rational_witness.py",),
    ("experiments/ts-postprocessing/audit_paired.py",),
    ("verification/br-update/obstruction/check_exact_gate_minimax.py",),
)



def run_check(command, root, environment):
    relative, *arguments = command
    path = root / relative
    process = subprocess.run(
        [sys.executable, "-B", "-X", "utf8", path.name, *arguments],
        cwd=path.parent, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
    )
    return process.returncode, process.stdout.decode("utf8", errors="replace")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include the full cubic-domain certificates (GCC required)")
    parser.add_argument("--list", action="store_true", help="list the selected checks without running them")
    parser.add_argument("--jobs", type=int, default=1, help="number of independent top-level checks to run concurrently")
    options = parser.parse_args()
    if options.jobs < 1:
        parser.error("--jobs must be positive")
    suite = FULL if options.full else QUICK
    root = Path(__file__).resolve().parent
    for command in suite:
        if not (root / command[0]).is_file():
            parser.error(f"missing check: {command[0]}")
        if options.list:
            print(" ".join(command))
    if options.list:
        return 0

    # The arithmetic checkers use Python assertions. Keep those active in all
    # child processes even when the caller's environment sets PYTHONOPTIMIZE.
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", PYTHONUTF8="1")
    env.pop("PYTHONOPTIMIZE", None)
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=options.jobs) as executor:
        futures = [executor.submit(run_check, cmd, root, env) for cmd in suite]
        for index, (cmd, future) in enumerate(zip(suite, futures), 1):
            print(f"[{index}/{len(suite)}] {' '.join(cmd)}", flush=True)
            code, output = future.result()
            print(output, end="", flush=True)
            if code:
                print(f"FAILED (exit {code}): {' '.join(cmd)}", file=sys.stderr)
                return code
    print(f"PASS: {len(suite)} top-level commands in {time.monotonic() - start:.1f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
