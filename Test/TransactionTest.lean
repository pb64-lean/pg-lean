import Pg.Transaction

open Pg
open Pg.Transaction

def expect (condition : Bool) (message : String) : IO Unit := do
  unless condition do throw (IO.userError message)

def main : IO Unit := do
  expect (beginSql {} ==
    "BEGIN ISOLATION LEVEL READ COMMITTED READ WRITE NOT DEFERRABLE")
    "default BEGIN rendering"
  expect (beginSql {
      isolation := .serializable, readOnly := true, deferrable := true } ==
    "BEGIN ISOLATION LEVEL SERIALIZABLE READ ONLY DEFERRABLE")
    "serializable BEGIN rendering"
  for state in #["40001", "40P01", "08006", "57P01", "57P02", "57P03",
      "55P03", "53000"] do
    expect (defaultRetryableSqlState state) s!"{state} should retry"
  for state in #["23505", "22000", "42601"] do
    expect (!defaultRetryableSqlState state) s!"{state} must not retry"
  IO.println "transaction tests passed"
