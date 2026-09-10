# TLS certificate verification

`Pg.Error` reports certificate-purpose failures as
`TLS certificate verification failed (certificate purpose not permitted)`.
The diagnostic omits certificate serial numbers. Server identity verification
follows the connection's configured SSL policy.

Bazel and Lake pin the TLS implementation to an immutable revision. Validate
the build and tests with:

```sh
bazel build //... --lockfile_mode=error
bazel test //... --lockfile_mode=error
```

To test a local TLS checkout, add
`--override_module=tls13-lean=../tls13-lean` to either command.
