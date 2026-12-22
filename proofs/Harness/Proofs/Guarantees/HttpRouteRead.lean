import Harness.Proofs.Guarantees.AuthorizeQuiet

set_option autoImplicit false
namespace Harness.Proofs.ServiceObservable.HttpRoute

open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open Kernel.Spec.Machine JobChannel.HTTPS.Agent
open JobChannel (Bytes)
open scoped JobChannel.Startup.Virtual

inductive ReadSpan (r : KernelRun) : Nat → Nat → List Bytes → Prop where
  | quiet {i j} (le : i ≤ j) (silent : JournalQuiet r i j) : ReadSpan r i j []
  | failed {i} (entry : serviceArrival r i ServiceSite.readResume = true)
      (bad : ¬ 0 < (dword (r.state (i+1)).cpu 0).toInt) : ReadSpan r i (i+1) []
  | positive {i} (entry : serviceArrival r i ServiceSite.readResume = true)
      (ok : 0 < (dword (r.state (i+1)).cpu 0).toInt) :
      ReadSpan r i (i+1) [serviceBytes r (i+1) inBuf (dword (r.state (i+1)).cpu 0).toInt.toNat]
  | join {i j l xs ys} (left : ReadSpan r i j xs) (right : ReadSpan r j l ys) :
      ReadSpan r i l (xs ++ ys)

end Harness.Proofs.ServiceObservable.HttpRoute
