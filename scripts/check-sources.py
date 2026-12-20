#!/usr/bin/env python3
"""Verify the SHA-256 hashes of the packaged files."""

import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / "PACKAGE_SHA256.json").read_text())
for relative, expected in manifest.items():
    path = root / relative
    if path.is_symlink() or not path.is_file():
        raise SystemExit(f"Missing regular file: {relative}")
    actual = hashlib.sha256(path.read_bytes()).hexdigest()
    if actual != expected:
        raise SystemExit(f"Checksum mismatch: {relative}")
print(f"Verified {len(manifest)} packaged files.")
