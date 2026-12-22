import Harness.Proofs.ServiceHttpResults
import Harness.Proofs.ServiceHttpCpu
import Harness.Proofs.ServiceElfOpsHttp
import Harness.Proofs.ServiceHttpStrings

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops

variable {σ : Type} [PhysicalMemory σ] [Bindings]
    [trans : Translate_Linear_To_Physical.Semantics σ]
    [event : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
    {s t u : X86.State σ} {i j k : Nat}

structure Called (s t u : X86.State σ) (i j k : Nat) : Prop where
  path : Path s t i
  rsp : stackPtr t = stackPtr s
  push : Pushed t u j (pcAt k)

theorem Called.walk (c : Called s t u i j k) : Walk s u :=
  c.path.walk.join (walk_one c.push.step)

theorem Called.sp (c : Called s t u i j k) : stackPtr u = pushAddr s := by
  rw [c.push.sp,pushAddr,c.rsp]
  rfl

theorem Called.target (c : Called s t u i j k) : stackTop u = pcAt k := by
  change memLoad u.external (stackPtr u) 64 = _
  rw [c.push.sp]
  exact c.push.slot

theorem Called.store (c : Called s t u i j k) :
    u.external = memStore s.external (pushAddr s) (pcAt k) := by
  rw [c.push.mem,c.path.mem,pushAddr,c.rsp]
  rfl

variable [DataModel σ]

theorem Called.frame [Separate σ] {n : Nat} {vs : List Word} (c : Called s t u i j k)
    (free : Bank s (n+1) vs) :
    Launch.Machine.Frame u j n (pcAt k :: vs) := by
  have here : Launch.Machine.Frame t i (n+1) vs :=
    ⟨c.path.mapped,c.path.wide,c.path.ready,c.path.ip,free.same c.rsp c.path.mem⟩
  exact (Launch.Machine.pushFrameStep here c.push.step c.push.ready c.push.rip
    c.push.keep c.push.sp c.push.slot c.push.mem).1

variable [StackModel σ]

def descriptor (s : X86.State σ) : Word := gpr s 5 + (-0x48#64)
def recorded (s : X86.State σ) : Word := memLoad s.external (gpr s 5 + (-0x40#64)) 64

end JobChannel.HTTPS.Agent.ServiceElf.Http.Cpu
