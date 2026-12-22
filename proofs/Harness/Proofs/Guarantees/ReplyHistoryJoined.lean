import Harness.Proofs.Guarantees.ReplyHistoryClock

set_option autoImplicit false
namespace Harness.Proofs.ReplyHistory

open JobChannel (Bytes)
open JobChannel.HTTPS.Agent

inductive Joined (r : KernelRun) : Nat → Nat → List Bytes → List Bytes → Prop where
  | quiet {i j} (le : i ≤ j) (silent : Quiet r i j) : Joined r i j [] []
  | failed {i j} (le : i ≤ j) : Joined r i j [[]] []
  | checked {i j a b mask c} {raw : Bytes}
      (lo : i ≤ a) (read : CheckedRead r a b mask c) (stop : c+1 = j)
      (size : 0 < raw.length ∧ raw.length ≤ 16384) :
      Joined r i j [if timely r b then raw else []] [raw]
  | join {i j l parser more blocks later}
      (left : Joined r i j parser blocks) (right : Joined r j l more later)
      (continues : [] ∉ parser ∨ more = []) :
      Joined r i l (parser ++ more) (blocks ++ later)

end Harness.Proofs.ReplyHistory
