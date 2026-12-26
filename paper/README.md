# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-arithmetic verifier for the classical 3x+1 Collatz two-window preprint. | Sections 1, 3, 6 | 59 s |
| `paper/figures/make_frontier_and_scales.py` | Generate Figure 4: Proposition 7 5-Slack Uniform vs Minimax Trade-Off & Scale Anatomy (Draft 4). | not named in the text | 3 s |
| `paper/figures/make_hero_collatz_two_window.py` | Generate Page-1 Wide-Banner Hero Graphic (hero_collatz_two_window.png). | not named in the text | 1 s |
| `paper/figures/make_lattice_and_coupling.py` | Generate Figure 3: Congruence Lattice Geometry and Finite-Shell Picture (Draft 4). | not named in the text | 2 s |
| `paper/figures/make_slice_tiling_and_bounds.py` | Generate Figure 2: Lean 4 401-Leaf Tight BSP Tiling & Saddle Sharpness (Draft 4). | not named in the text | 3 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-12-v7 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `inputs/lean/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `926ed9e9c860c5722390f8a9c0be228f5d48b4f2d63cd6fcd6c974381a0d45eb`; of this copy: `8bb32c9500d6940f45eab5150100c607a184fbf494d28fa7778cf6ba85e00cba`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `3661768399f5cf9e3fd76ecadacf33f0201fd2535d520c8321eae6ece7e9cda1`; of this copy: `57b08ccec05f02cc8c8a63f5d9293cd86e0832c6e8d79f06dbee662e6573a750`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `7d41b82d80161ccecc14631da90dedce6f69e63739d59e063f8fad67cdc18c09`; of this copy: `8bb32c9500d6940f45eab5150100c607a184fbf494d28fa7778cf6ba85e00cba`.
