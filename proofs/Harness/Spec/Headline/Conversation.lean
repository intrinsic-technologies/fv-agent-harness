import Harness.Spec.Headline.Run
import Harness.Spec.Service.Main

variable [deployment : Harness.Spec.Deployment]
set_option autoImplicit false
namespace Harness.Spec.Headline

open JobChannel (Bytes)
open JobChannel.Controller (Edition owner)
open JobChannel.Harness JobChannel.HTTPS JobChannel.HTTPS.Agent

/-- The byte limit counts the five-byte pipe headers and any partial final frame. -/
def CoreRequests (r : KernelRun) (k n : Nat) (ed : Edition) : Prop :=
  let sent := Pipes.sent r k n .request
  let replies := Pipes.sent r k n .reply
  let results := Pipes.sent r k n .result
  Pipes.taken r k n .request <+: sent ∧
  sent <+: planned (owner ed) replies results .request ∧
  sent.length ≤ 32 * 1024 * 1024

def askedFor (ed : Edition) (raw : Bytes) : List Call :=
  match JobChannel.HTTPS.decode (owner ed).model raw with
  | none => []
  | some answer => commands answer.items

def OfferedByProvider (r : KernelRun) (k n : Nat) (ed : Edition) (server : ProviderLog)
    (exchanges : List (Bytes × Bytes)) (i : Nat) (c : Call) : Prop :=
  let input := Pipes.taken r k n .request
  let requests := drain .request input.length input
  let output := (agent (owner ed) (Pipes.sent r k n .reply) (Pipes.sent r k n .result)).writes
  ∃ turn offset body raw query answer fields,
    exchanges[turn]? = some (body, raw) ∧
    requests[turn]? = some (Frame.request query) ∧
    (expected .request output)[turn]? = some (Frame.request query) ∧
    server responses (label r k) turn body raw ∧
    JobChannel.HTTPS.decode (owner ed).model raw = some answer ∧
    JobChannel.Provider.Value.obj fields ∈ answer.output ∧
    JobChannel.Provider.Names fields c ∧
    (commands answer.items)[offset]? = some c ∧
    i = ((exchanges.take turn).flatMap fun p => askedFor ed p.2).length + offset

def OrderedCommands (r : KernelRun) (k n : Nat) (ed : Edition) (server : ProviderLog)
    (exchanges : List (Bytes × Bytes)) : Prop :=
  let taken := Pipes.taken r k n .command
  let sent := Pipes.sent r k n .command
  let offered := exchanges.flatMap fun p => askedFor ed p.2
  taken <+: sent ∧
  sent <+: stream (offered.map Call.frame) ∧
  ∃ calls : List Call,
    drain .command taken.length taken = calls.map Call.frame ∧
    (calls.map Call.id).Nodup ∧
    ∀ i c, calls[i]? = some c → OfferedByProvider r k n ed server exchanges i c

def NoUnansweredCommands (r : KernelRun) (k n : Nat) (server : ProviderLog) : Prop :=
  (∀ turn body raw, ¬ server responses (label r k) turn body raw) →
    Pipes.sent r k n .command = [] ∧ Pipes.taken r k n .command = []

/-- Vary only the contents of the protected API token file. Its inode, size,
all other files, any boot metadata, devices and schedule are shared. -/
def SameExceptLoginKey (r s : KernelRun) : Prop :=
  { r.world with payload := fun i => if i = 3 then s.world.payload i else r.world.payload i } = s.world ∧
  r.env = s.env ∧ r.signals = s.signals

end Harness.Spec.Headline
