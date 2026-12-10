# refs/lean-sphincs

Verbatim copies of the files of `ethereum/lean-sphincs` at `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67`, vendored so that the known-answer
tests and the Python cross-check of this repository are reproducible without network access.

* Upstream: https://github.com/ethereum/lean-sphincs
* Pin: `86b9b9b59cb34ffb167fa28fb883d322c7a8bb67`
* License: MIT or Apache-2.0, both texts are copied here
* Hashes: [`SHA256SUMS`](SHA256SUMS)

Nothing here is part of the Lean build. `scripts/gen_scheme_kat.py` reads `formal/Tests/Spec.lean` to
generate `Tests/SchemeVectors.lean`, and `scripts/scheme_kat.py` imports `evm/sphincs.py` as an
independent implementation of the same scheme. `scripts/pin_upstream.py` rewrites this directory from
a checkout at the pin.
