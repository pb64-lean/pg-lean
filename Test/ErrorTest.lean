import Pg.Error

def main : IO Unit := do
  let rendered := toString (Pg.Error.tlsChainVerification
    (.purposeNotPermitted 987654321 .serverAuth))
  unless rendered.contains "certificate purpose not permitted" do
    throw (IO.userError "certificate purpose policy failure lost its stable category")
  if rendered.contains "987654321" then
    throw (IO.userError "certificate serial leaked into policy diagnostic")
