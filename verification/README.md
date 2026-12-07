# Verification on 7 December 2026

The authors built the proof from an empty project build directory on Ubuntu 24.04.5 LTS, x86-64, using the pinned cache of the nine dependencies. The source fingerprint checked by `lean/verify.sh` is `6a91e80b9c610ec4f9b5d6b062f204c0807b6604c583380050a4fd3605ff3819`. The proof inputs were taken from revision `ea54cab31423c34c00d284a5b99d781bf393101c` of the preceding development.

| Measurement | Recorded value |
| --- | --- |
| Machine | Azure Standard_D64as_v6, 64 vCPUs, 256 GiB nominal RAM |
| Toolchain | Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Build workers | 64 in both build phases, one in the final audit |
| Elapsed time, including audit | 3 h 55 min 51 s |
| CPU time | 606,673.34 s user, 15,862.57 s system |
| Sampled peak memory use | Approximately 114.3 GiB across the guest |
| Largest individual process | 14.06 GiB maximum RSS |
| Compiled project modules | 14,706 |

The [run log](build.log) records the four final declarations. Their transitive axioms are `propext`, `Classical.choice` and `Quot.sound`. The run comprised the project build and its [statement and axiom audit](../lean/Audit.lean). External Comparator verification and independent registry confirmation are separate.

## Inspect the compiled modules

Download all 22 numbered `build.tar.zst.part-*` files from the [GitHub release](https://github.com/rodziewiczk/berry-esseen-iid-proof/releases/tag/v2026.12.07) into one directory. On x86-64 Linux set `assets` to its absolute path and install GNU tar and zstd. From a fresh repository checkout run

```sh
assets=/absolute/path/to/downloads
(cd "$assets" && if [ ! -f build.tar.zst ]; then cat build.tar.zst.part-* > build.tar.zst; fi)
(cd "$assets" && sha256sum -c -) < verification/build.sha256
cd lean
lake exe cache get
tar --zstd -xf "$assets/build.tar.zst"
lake env lean -j1 Audit.lean
```

The joined archive is 5,872,089,753 bytes. This path reads compiled project modules. The source rebuild in the [main README](../README.md) checks the project from an empty build directory.

