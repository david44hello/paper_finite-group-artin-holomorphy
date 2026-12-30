# Cryptographic Timestamp Proof — paper_finite-group-artin-holomorphy (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_finite-group-artin-holomorphy (v3)`
- **Proof Package Generated:** `2026-12-30 22:20:12 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `5353e33c896e7836d62128f142a8553c8a635157b15fb4e9f4e9697c079c3b59`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-30 22:20:06 UTC** (signed by DigiCert, serial `0x3F17D2EED4983BB70745CF4F483F8C0D`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-30 22:20 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `solvable_artin_holomorphy_v3.pdf` | 1,003,082 | `2c48dbaee34fb9ba3d21d9c770877494bb4cb90f4b72d8fd87355ee1514f7480` |
| `solvable_artin_holomorphy_v3.tex` | 189,281 | `516eb751056676a9e11aff5ac3e023bc385f8c485aff721387d95ea23e79d4d2` |
| `solvable_artin_holomorphy_v3_source.zip` | 225,561 | `dae4eae0714df736fb87c79daddb016970c8c65d81b501ec722d2f446377fdf7` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `5353e33c896e7836d62128f142a8553c8a635157b15fb4e9f4e9697c079c3b59`) at **`2026-12-30 22:20:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `solvable_artin_holomorphy_v3.pdf.tsr` certifies `solvable_artin_holomorphy_v3.pdf` (SHA-256 `2c48dbaee34fb9ba3d21d9c770877494bb4cb90f4b72d8fd87355ee1514f7480`) at **`2026-12-30 22:20:06 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `5353e33c896e7836d62128f142a8553c8a635157b15fb4e9f4e9697c079c3b59`) — **Pending Bitcoin confirmation — submitted 2026-12-30 22:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `solvable_artin_holomorphy_v3.pdf.ots` certifies `solvable_artin_holomorphy_v3.pdf` (SHA-256 `2c48dbaee34fb9ba3d21d9c770877494bb4cb90f4b72d8fd87355ee1514f7480`) — **Pending Bitcoin confirmation — submitted 2026-12-30 22:20 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25811458
- **GitHub:** https://github.com/david44hello/paper_finite-group-artin-holomorphy/tree/v3
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25811458`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_finite-group-artin-holomorphy/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_finite-group-artin-holomorphy`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_finite-group-artin-holomorphy (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `solvable_artin_holomorphy_v3.pdf` and `solvable_artin_holomorphy_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
