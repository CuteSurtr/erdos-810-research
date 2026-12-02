#!/usr/bin/env python3
"""Convert ext code files (16-byte little-endian codes, bit j*(j-1)/2+i = edge ij)
to graph6 lines.  Usage: codes2g6.py n in.bin > out.g6"""
import sys
n = int(sys.argv[1]); data = open(sys.argv[2], "rb").read()
nb = n * (n - 1) // 2
for k in range(len(data) // 16):
    c = int.from_bytes(data[16 * k:16 * k + 16], "little")
    bits = [(c >> b) & 1 for b in range(nb)]
    bits += [0] * ((6 - len(bits) % 6) % 6)
    s = chr(n + 63) + "".join(chr(63 + int("".join(map(str, bits[i:i + 6])), 2)) for i in range(0, len(bits), 6))
    print(s)
