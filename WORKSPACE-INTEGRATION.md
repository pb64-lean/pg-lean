# Local workload-identity integration

The service-components branch recognizes the new TLS certificate-purpose policy
failure with a stable, serial-free diagnostic category. Validate against the
matching local `tls13-lean` workload-identity commit:

```sh
bazel build //... --override_module=tls13-lean=../tls13-lean --lockfile_mode=error
bazel test //... --override_module=tls13-lean=../tls13-lean --lockfile_mode=error
```

The existing immutable release dependency remains unchanged until publication
is authorized. It predates this constructor, so it is not a compatible source
for this feature branch's default build. After publishing TLS, update both Bazel
and Lake pins and their lockfiles before claiming standalone remote CI passes.
No nonexistent remote archive is pinned here.

The PostgreSQL client still verifies server identity according to its configured
SSL policy. This compatibility change does not add PostgreSQL client-certificate
authentication or change its connection policy.
