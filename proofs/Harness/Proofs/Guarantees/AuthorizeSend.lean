import Harness.Spec.Service.Observable
import Harness.Proofs.FamilyChoice

set_option autoImplicit false
namespace Harness.Proofs.ServiceObservable

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Kernel.Spec.Machine JobChannel.HTTPS.Agent
open JobChannel (Bytes)
open scoped JobChannel.Startup.Virtual

structure Offered (r : KernelRun) (start : Nat) (xs : Bytes) (w : TlsWrite) : Prop where
  args : WriteArgs (slotCpu r w.tick) (xs.take 16384)
  verified : memByte (slotCpu r w.tick).external verifiedAddr = 1
  setup : tlsSetupBefore r w.tick start (setupOrder ++ confirmation)

inductive PaidWrites (r : KernelRun) (start : Nat) (input : Bytes) :
    List TlsWrite → Bytes → Prop where
  | nil : PaidWrites r start input [] input
  | step {ws rest w count}
      (prior : PaidWrites r start input ws rest)
      (entry : Offered r start rest w)
      (result : w.result = some count)
      (positive : 0 < count)
      (bounded : count.toNat ≤ (rest.take 16384).length) :
      PaidWrites r start input (ws ++ [w]) (rest.drop count.toNat)

inductive SendCut (r : KernelRun) (start : Nat) (input : Bytes) : List TlsWrite → Prop where
  | between {ws rest} (prior : PaidWrites r start input ws rest) :
      SendCut r start input ws
  | last {ws rest w} (prior : PaidWrites r start input ws rest)
      (entry : Offered r start rest w) :
      SendCut r start input (ws ++ [w])

inductive SendOrder (r : KernelRun) (key : Bytes) (x : TlsExchange) : Prop where
  | header (trace : SendCut r x.tick (ServiceElf.Http.header key x.body.length)
        x.writes.reverse) (silent : x.reads = []) : SendOrder r key x
  | body {hs bs} (split : x.writes.reverse = hs ++ bs)
      (headers : PaidWrites r x.tick (ServiceElf.Http.header key x.body.length) hs [])
      (trace : SendCut r x.tick x.body bs) (silent : x.reads = []) : SendOrder r key x
  | sent {hs bs} (split : x.writes.reverse = hs ++ bs)
      (headers : PaidWrites r x.tick (ServiceElf.Http.header key x.body.length) hs [])
      (bodies : PaidWrites r x.tick x.body bs []) : SendOrder r key x

end Harness.Proofs.ServiceObservable
