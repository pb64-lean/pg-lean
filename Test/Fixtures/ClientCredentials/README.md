These self-signed client certificates match disposable public test keys from
`tls13-lean/Test/Fixtures`. The tests read those keys directly from the pinned
dependency. To generate each certificate with OpenSSL, set `key` to the path
of `Certs/p256-sec1.key` or `RSA/rsa2048-pkcs1.key` and `out` to `p256.pem` or
`rsa2048.pem`, respectively.

```sh
openssl req -new -x509 -key "$key" -subj /CN=postgres \
  -not_before 20250101000000Z -not_after 20350101000000Z \
  -addext basicConstraints=critical,CA:FALSE -addext keyUsage=critical,digitalSignature \
  -addext extendedKeyUsage=critical,clientAuth -out "$out"
```
