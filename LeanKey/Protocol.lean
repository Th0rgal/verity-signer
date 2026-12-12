import LeanKey.Framing
import LeanKey.Scheme

namespace LeanKey.Protocol

inductive Event where
  | host (packet : Bytes)
  | confirm (displayed : Bytes)
  | cancel
  | reset
  | execute
  deriving DecidableEq

inductive Phase where
  | idle
  | shown (message : Bytes)
  | reserved (message : Bytes)
  deriving DecidableEq

structure State where
  charged : Nat
  phase : Phase
  deriving DecidableEq

structure Call where
  ticket : Nat
  message : Bytes
  deriving DecidableEq

def advance (state : State) (event : Event) : State × Option Call :=
  let clear : State := ⟨state.charged, .idle⟩
  match event, state.phase with
  | .host packet, _ =>
    match parseRequest packet with
    | none => (clear, none)
    | some message => (⟨state.charged, .shown message⟩, none)
  | .confirm displayed, .shown message =>
    if displayed = message ∧ state.charged < Profile.standard.limit then
      (⟨state.charged + 1, .reserved message⟩, none)
    else (clear, none)
  | .execute, .reserved message => (clear, some ⟨state.charged, message⟩)
  | _, _ => (clear, none)

def run (state : State) : List Event → State × List Call
  | [] => (state, [])
  | event :: rest =>
    let (next, call) := advance state event
    let (last, calls) := run next rest
    (last, call.toList ++ calls)

abbrev Seed := { bytes : Bytes // bytes.length = 32 }

def answer (seed : Seed) (call : Call) : Option Bytes :=
  (sign (keygen seed.val Profile.standard.b).2 call.message).bind frameSignature

def wire (seed : Seed) (state : State) : List Event → List (Option Bytes)
  | [] => []
  | event :: rest =>
    let (next, call) := advance state event
    call.bind (answer seed) :: wire seed next rest

end LeanKey.Protocol
