"""Check the cached source list against a fresh segmented construction."""
import hashlib
import subprocess
from common22 import SOURCE_SHA256, SOURCE_SIZE, build, receipt, sources


def main():
    source = sources()
    with subprocess.Popen([str(build('sources22')), '100000000000'], stdout=subprocess.PIPE) as proc:
        digest = hashlib.file_digest(proc.stdout, 'sha256').hexdigest()
        if proc.wait() or digest != SOURCE_SHA256:
            raise ArithmeticError('Independent source regeneration failed')
    receipt('source22', dict(limit=10**11, encoded_bytes=source.stat().st_size,
                             sha256=digest, encoding='half-gaps from 1; 255 escapes two little-endian bytes'))
    assert source.stat().st_size == SOURCE_SIZE


if __name__ == '__main__':
    main()
