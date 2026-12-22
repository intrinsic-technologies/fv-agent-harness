import Harness.Proofs.ProcessAppSendPath
import Harness.Proofs.ProcessAppSendRun
import Harness.Proofs.ServiceLaunchCopy

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ToolsArgs (Instruction)
open Http.Cpu (At)
open Launch.Machine (srcEnd)
open scoped JobChannel.Startup.Virtual JobChannel.Broker.Linked.Binary.Slot3

variable {s t u : Slot.CPU} {i j n : Nat} {vs : List Word} {v : Word}

theorem stackEdge (h : At s i) (op : Instruction Slot.Mem)
    (pre : op.pre s) (pin : Slice image op.off op.raw) (step : stepTo s t)
    (rip : t.RIP = pcAt j) (off : op.off = i := by rfl) (lo : i < 0x26d6b := by decide)
    (dest : SafeEdge i (pcAt j) := by decide)
    (valid : Operand i op s := by appsend_operand)
    (size : siteLength i = op.raw.length := by rfl)
    (pos : 0 < op.raw.length := by exact Nat.zero_lt_succ _)
    (clean : QuietSite (pcAt j) := by decide) (low : OrdinaryTarget (pcAt j) := by decide) :
    CleanWalk s t ∧ ServiceStep s t ∧ OrdinaryTarget t.RIP := by
  have edge := ServiceStep.ofStep h op pre pin step off lo valid size pos
    (by rw [rip]; exact dest.2.2)
  exact ⟨.one edge (by rw [rip]; exact clean),edge,by rw [rip]; exact low⟩

inductive StackWalk : Slot.CPU → Slot.CPU → Prop
  | nil (s : Slot.CPU) : StackWalk s s
  | cons {s u v : Slot.CPU} {lo hi : Nat} (step : ServiceStep s u) (site : OrdinaryTarget u.RIP)
      (write : Binary.Change s u lo hi) (safe : srcEnd ≤ lo)
      (tail : StackWalk u v) : StackWalk s v

theorem StackWalk.join (p : StackWalk s t) (q : StackWalk t u) : StackWalk s u := by
  induction p with
  | nil => exact q
  | cons edge site write safe _ ih => exact .cons edge site write safe (ih q)

theorem StackWalk.same (path : Unchanged s t) : StackWalk s t := by
  induction path with
  | nil => exact .nil _
  | cons edge mem dest _ ih =>
    exact .cons edge dest (.still (lo := srcEnd) (hi := srcEnd) mem) (Nat.le_refl _) ih

theorem StackWalk.push (p : Secure.Point s i (n+1) vs) (call : Pushed s t j v)
    (edge : ServiceStep s t) (dest : OrdinaryTarget t.RIP)
    (high : srcEnd ≤ (stackPtr t).toNat) : StackWalk s t := by
  have change := Binary.store call.mem (Nat.le_trans p.bank.room.low MemoryLayout.limit_le)
  rw [← call.sp] at change
  exact .cons edge dest change high (.nil _)

end JobChannel.HTTPS.Agent.ServiceElf.Transport.AppSend
