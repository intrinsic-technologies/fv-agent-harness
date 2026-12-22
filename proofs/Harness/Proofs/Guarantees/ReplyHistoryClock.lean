import Harness.Proofs.ServiceObservable

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 500000
set_option backward.isDefEq.lazyWhnfCore true
namespace Harness.Proofs.ReplyHistory

open Kernel.Spec.Machine
open Harness.Spec.Headline Harness.Spec.ServiceSlot Harness.Spec.ServiceSecurity
open JobChannel.HTTPS.Agent
open scoped JobChannel.Startup.Virtual

attribute [local irreducible] Harness.Spec.Runtime.Run.state

def Quiet (r : KernelRun) (i j : Nat) : Prop :=
  ∀ u, i ≤ u → u < j →
    serviceArrival r u ServiceSite.readResume = false ∧ serviceArrival r u ServiceSite.post = false

def timely (r : KernelRun) (b : Nat) : Bool :=
  let s := slotCpu r (b+1)
  inTime (gpr s 0) (memLoad s.external deadlineAddr 64) (memLoad s.external finishByAddr 64)

structure CheckedRead (r : KernelRun) (a b mask c : Nat) : Prop where
  before : a < b
  tested : b < mask
  returned : mask < c
  read : serviceArrival r a ServiceSite.readResume = true
  count : readCountOK (dword (r.state (a+1)).cpu 0)
  clock : serviceArrival r b ServiceSite.clockResult = true
  apply : (r.state mask).cpu.RIP = pcAt ServiceSite.applyMask
  exit : serviceArrival r mask ServiceSite.readExit = true
  result : dword (r.state (mask+1)).cpu 3 =
    if timely r b then dword (r.state (a+1)).cpu 0 else 0xffffffff
  take : serviceArrival r c ServiceSite.takeResume = true
  copy : dword (r.state (c+1)).cpu 0 = dword (r.state (mask+1)).cpu 3
  quiet : Quiet r (a+1) (c+1)

end Harness.Proofs.ReplyHistory
