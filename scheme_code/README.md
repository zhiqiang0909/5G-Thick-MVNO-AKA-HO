# Scheme code

Two independent Rust crates:

| Crate | Role |
|---|---|
| `pgus/` | PGUS baseline: SBS certificate + Groth16 membership proof, AKA and HO. |
| `proposed/` | Proposed scheme: BG18-style message-bound SoK, five proof relations. |

Both crates expose the same benchmark entry point, `bench-online`, so their
timings can be compared under identical conditions.

## Requirements

Rust 1.85+ with Cargo (tested with 1.100.1). All dependencies are pinned in `Cargo.lock`; build with
`--locked` to reproduce the released dependency set.

## Build and test

```bash
cd pgus
cargo test --release --locked

cd ../proposed
cargo test --release --locked
```

## Run the online benchmark

```bash
# usage: bench-online <samples> <registry_size> <ho_credentials> <warmup>
cargo run --release --locked -- bench-online 30 128 128 1 \
  > protocol_raw.csv 2> protocol.stderr
```

- `samples`: measured AKA+HO trials (warm-up excluded from the CSV).
- `registry_size`: number of registered UEs (N).
- `ho_credentials`: valid credential leaves at HO (H).
- `warmup`: discarded warm-up trials.

One UE executes the protocol; the remaining N-1 UEs are trusted directory
fixtures and do not run AKA/HO.

## Output

`stdout` is a CSV with one row per operation per measured sample:

```text
sample,operation,elapsed_ms,encoded_bytes,list_size,blocks,ho_credentials,active_users,merkle_depth,slots_per_gnb
```

`stderr` carries the detailed event stream, one line per timed event:

```text
detail_v1,<trial>,<msg_id>,<scope>,<kind>,<target>,<ns>
```

The detailed stream includes offline preparation (`offline_actor`,
`witness_build`, `prove_offline`), online completion (`prove_online`),
verification (`verify`), and the primitive calls (`SBS.Sanit`, `SBS.Verify`).
Timing uses `std::time::Instant` and is buffered in memory; it is flushed only
after a trial succeeds.

## Implementation

### Timing harness

`src/telemetry.rs` provides scoped timers and a capture buffer. `bench-online`
runs each sample as an isolated state transition:

1. Offline preparation for the actors, timed separately and never counted as an
   online message.
2. AKA messages M1-M4, then the UE finish / relay / key-confirmation steps.
3. HO messages M1-M3, then the UE finish.
4. The next sample restores the initial directory and session state.

Nested timers are honest about boundaries: a parent timer includes its children,
and the detailed CSV keeps both so they can be checked for containment.

### `pgus/` (baseline)

- SBS over Ristretto255; certificates have two blocks and one block is updated
  by `SBS.Sanit`.
- Groth16 over BLS12-381 for PID and UID membership; Poseidon Merkle tree;
  192-byte compressed proof.
- AKA: gNB M1 sanitizes the certificate; UE M2 verifies the SBS, consumes an
  offline-prepared membership proof, and signs the core; gNB M3 forwards the
  signed core; CN M4 verifies the proof, issues a UID, signs the credential, and
  HPKE-encrypts it; UE finish decrypts and verifies.
- HO: target gNB M1 sends a sanitized certificate; UE M2 verifies the SBS,
  consumes the HO membership proof, and signs; target gNB M3 verifies the UID
  membership proof and encrypts the ACK echo; UE finish verifies the echo.
- Offline work: UE precomputes the two Groth16 membership proofs; gNB and CN
  precompute Schnorr nonces.

### `proposed/` (proposed scheme)

- BG18-style message-bound SoK over BLS12-381: a Groth16 proof plus a randomized
  delta, 336-byte compressed payload. All five relations use the same encoding.
- Five relations: `R` registration, `I` initial authentication, `F` forward,
  `H` handover, `ACK` acknowledgement.
- Offline `prepare_proof` builds the statement/witness, runs Groth16, and applies
  the BG18 randomization. Online `finish_proof` binds the actual message context
  and completes the proof.
- AKA: gNB M1 sends the sanitized certificate and challenge; UE M2 verifies the
  SBS, finishes `I`, and signs; gNB M3 verifies `I` and finishes `F`; CN M4
  verifies `F`, issues the credential, and signs the response; relay, UE finish,
  and key confirmation close the phase.
- HO: target gNB M1 sends the challenge and certificate; UE M2 finishes `H`;
  target gNB M3 verifies `H` and finishes `ACK`; UE finish verifies `ACK`.
- Circuit optimizations: fixed-base scalar multiplication for Jubjub keys and
  Poseidon-based Merkle paths for both registry trees.

`Proof::parse` rejects identity components, so a canonical encoding of the point
at infinity cannot be accepted as a proof. This validation is outside the timed
prover/verifier path.

## Other benchmark commands

```bash
cargo run --release -- --help
cargo run --release -- demo            # small protocol demo
cargo run --release -- bench-sbs 20 3  # SBS microbenchmark
```

`bench-protocol-batch` is a legacy multi-UE diagnostic and is not the main
experiment.