# Formal verification (Tamarin)

Symbolic Tamarin models of the proposed scheme and a driver that exports the
paper's goals.

## Files

| Path | Content |
|---|---|
| `models/Proposed_AKA.spthy` | Registration and initial authentication. |
| `models/Proposed_HO.spthy` | Handover. |
| `models/Proposed_AKA_HO.spthy` | Joint AKA+HO model. |
| `models/oracle` | Tamarin heuristic oracle used by the driver. |
| `tools/verify_v5.py` | Runs `tamarin-prover`, checkpoints proofs, exports results. |
| `tools/core.py` | Process, hash, and report helpers. |
| `paper_goals.json` | Model files and the 12 paper goals. |
| `verify.sh` | Entry point: `bash verify.sh <paper\|aka\|ho\|joint> [goal]`. |
| `tests/` | Model-structure and reporting tests. |

## Requirements

- `tamarin-prover` 1.8.0
- `maude` 3.2.2
- Graphviz `dot`
- Python 3
- POSIX shell

## Run

```bash
bash verify.sh paper          # both local models, 12 goals
bash verify.sh aka            # AKA only
bash verify.sh ho             # HO only
bash verify.sh joint          # joint AKA+HO model
bash verify.sh ho executable_ho_local   # a single goal
bash verify.sh paper --fresh  # ignore existing checkpoints
```

`TIMEOUT_SECONDS` (default 900) bounds each Tamarin invocation.

## Outputs

```text
results/formal_verification.txt
results/formal_verification.tsv
results/formal_verification.json
results/<model>/<hash>/<timestamp>-<goal>/
    input.spthy
    analyzed.spthy
    command.json
    parse.log
    tamarin.log
    native_summary.txt
    run_result.json
```

Each goal is reported as `VERIFIED`, `NOT_RUN`, `TIMEOUT`, `ERROR`,
`FALSIFIED`, or `DEPENDENCY_INCOMPLETE`. A goal is considered verified only when
Tamarin's output for that exact input, oracle, binary, and configuration is
present and consistent.

## Model construction

- Builtins: `diffie-hellman`, `hashing`, `signing`, `symmetric-encryption`.
- Registration creates long-term UE, gNB, CN, and issuer keys; certificates are
  signatures over the gNB identity, public key, and sanitizer key.
- Network rules model AKA M1-M4 and HO M1-M3, with an explicit adversary who can
  reveal long-term keys, credentials, and session material according to the
  `Reveal_*` rules.
- The UE response rules are partitioned by signature origin. `CNResponse` is
  private provenance state rather than a network channel.
- Restrictions encode equality, a single CN instance, an ideal persistent replay
  cache for accepted values, and inequality where a term must differ.
- `sources` lemmas are proof obligations, not restrictions. `reuse` lemmas are
  proof-organisation dependencies and are expanded before the goal that needs
  them.

The models are symbolic: they do not encode the concrete SBS or Groth16
arithmetic, and they do not model clock-based expiry (the replay cache is
idealised).

## Tests

```bash
python3 tests/test_reporting.py
python3 tests/ground_checks.py joint focused
python3 tests/ground_checks.py aka focused
python3 tests/ground_checks.py ho focused
```

`test_reporting.py` checks dependency order, timeout/error rejection, artifact
integrity, and the oracle output. `ground_checks.py` verifies concrete ground
traces for the selected model.