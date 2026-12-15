# TLS 1.3 CertificateVerify fixtures

These OpenSSL 3.6.1 certificates provide RSA-2048 (`rsaEncryption` SPKI),
P-256, and Ed25519 leaf keys for the hermetic sans-I/O TLS tests. The
corresponding private keys are not committed or retained. The repository
contains only public certificates and the captured signatures
in `Test/TlsTest.lean`.

The signed input follows RFC 8446 §4.4.3.

```text
64 * 0x20 || "TLS 1.3, server CertificateVerify" || 0x00 ||
Hash(helloTranscript || ServerHello || EncryptedExtensions || Certificate)
```

The first ClientHello offers all three suites and five groups. X25519,
P-256 and X25519MLKEM768 use that exact ClientHello for `helloTranscript`.
For P-384 and P-521 the peer sends a HelloRetryRequest with a cookie.
The transcript then starts with `message_hash(ClientHello1) || HRR || ClientHello2`.

The X25519 cases use ChaCha20-Poly1305/SHA-256. P-256 and P-521
use AES-128-GCM/SHA-256. X25519MLKEM768 and P-384 use AES-256-GCM/SHA-384.

## Captured transcript hashes

```text
RSA-PSS-RSAE               6ee4d5f61128c3da17fdd619782ba70b7a05f2a49d0fc46811403ba8ae2c887a
ECDSA-P256                 f07991b1205b6d59c5ca0c248c53878fe5564c06f8d14f9a1ca1c1d60c5177d9
Ed25519                    f30c2911864c90ffe2bb975220e680b1d9766df35c85a76329b72eca132d5e29
Ed25519-empty-session-id   bbf0bac149953adcbcf59f979e52fd6e0e089c6f05446b722932a39fbbb69556
Ed25519-P256-key-exchange  88549441b4ba1b34d724449bc5eb153aa0856a6a1bcedf416bbe95db46fd2771
Ed25519-X25519MLKEM768     3ad35a3dfcee1576e2ef72d74e4f3aa67213dd0d4dadcf2b7a7f3ec2526ee05a4a6e5266072e65eaf953248ce5d7e745
Ed25519-P384-HRR           2c2b827fd07d1d81c7bc44fecf5bc492fd6e42b526f8fca986c55228d75c92121a3f1d63a17c2bdcc51d42e54a0c2478
Ed25519-P521-HRR           6753b9bae8afe1731027fea0b208bbf5f93331dd169dce1cda9359ec7b3927f6
```

## Generating the signatures

Fixture construction uses `openssl genpkey` followed by
`openssl req -new -x509`, fixed serials `0x4001` through `0x4003`, and critical
`CA:FALSE` BasicConstraints plus `digitalSignature` KeyUsage. With each
130-byte (SHA-256) or 146-byte (SHA-384) signed input in `content.bin`,
the following commands capture the signatures.

```sh
openssl dgst -sha256 -sign rsa.key \
  -sigopt rsa_padding_mode:pss \
  -sigopt rsa_pss_saltlen:32 \
  -sigopt rsa_mgf1_md:sha256 \
  -out signature.bin content.bin

openssl dgst -sha256 -sign p256.key \
  -out signature.bin content.bin

openssl pkeyutl -sign -rawin -inkey ed25519.key \
  -in content.bin -out signature.bin
```

All eight captures verify with their matching OpenSSL public keys.
