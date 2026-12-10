# PGUS+ — scheme code and Tamarin models

This repository contains two independent folders:

| Folder | Content |
|---|---|
| `scheme_code/` | Rust implementation of the PGUS baseline and the proposed scheme, with the offline/online timing harness. |
| `formal_verification/` | Tamarin models and the proof driver for the proposed scheme (AKA, HO, joint AKA+HO). |

## Requirements

- Rust 1.85 or newer with Cargo (tested with rustc/cargo 1.100.1).
- Python 3 for the formal-verification driver (tested with Python 3.12 and 3.13).
- For `formal_verification/`: `tamarin-prover` 1.8.0, `maude` 3.2.2, Graphviz `dot`, and a POSIX shell.

No network access is required at runtime. Rust dependencies are pinned in each
`Cargo.lock`.

## Quick check

```bash
# Rust schemes
cd scheme_code
bash run_demo.sh
(cd pgus && cargo test --release --locked)
(cd proposed && cargo test --release --locked)

# Tamarin models
cd ../formal_verification
python3 tests/test_reporting.py
python3 tests/ground_checks.py joint focused
bash verify.sh ho
```

`scheme_code/README.md` and `formal_verification/README.md` describe the
implementation and the full command set.