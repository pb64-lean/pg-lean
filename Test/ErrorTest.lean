import Pg.Error

def main : IO Unit := do
  let rendered := toString (Pg.Error.tlsChainVerification
    (.purposeNotPermitted 987654321 .serverAuth))
  unless rendered.contains "certificate purpose not permitted" do
    throw (IO.userError "certificate purpose policy failure lost its stable category")
  if rendered.contains "987654321" then
    throw (IO.userError "certificate serial leaked into policy diagnostic")
  let constrained := toString (Pg.Error.tlsChainVerification
    (.nameConstraints 7 "excluded DNS name"))
  unless constrained == "TLS certificate verification failed (name constraints violated): \
      issuer certificate 7 name constraints failed: excluded DNS name" do
    throw (IO.userError s!"unexpected name constraints diagnostic: {constrained}")
  let invalid := toString (Pg.Error.tlsChainVerification .invalidPolicies)
  unless invalid == "TLS certificate verification failed (certificate policies invalid): \
      certificate path has invalid certificate policies" do
    throw (IO.userError s!"unexpected certificate policies diagnostic: {invalid}")
