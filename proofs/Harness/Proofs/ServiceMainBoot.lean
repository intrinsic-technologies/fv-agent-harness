import Harness.Proofs.ServiceMainDecisions
import Harness.Proofs.ServiceMainStart
import Harness.Proofs.ServiceLaunchConsume
import Harness.Proofs.ServiceElfClock

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace JobChannel.HTTPS.Agent.ServiceElf.Code
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate
open JobChannel.CoreTransfer hiding Path
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops
open ServiceElf.Http.Cpu
variable {σ : Type} [PhysicalMemory σ] [Bindings]
  [translation : Translate_Linear_To_Physical.Semantics σ]
  [events : Handle_Vectored_Event.Semantics σ] [MemoryModel σ]
  {s t u origin : X86.State σ} {i j : Nat}
open Launch.Machine (srcEnd Consumed)
variable [DataModel σ] {root : X86.State σ} {p : ByteArray} {n lo hi : Nat}

structure Base (root s : X86.State σ) : Prop where
  room : Lower s (stackPtr s) 6
  high : srcEnd + 48 ≤ (stackPtr s).toNat
  ptr : stackPtr s + 40 + 48 = stackPtr root
  dist : (stackPtr s).toNat + 40 = (stackPtr s + 40).toNat
  frame : Upper s (stackPtr s + 40) (slots root (pcAt 0x13))
  bp : stackPtr s = locals s

theorem Base.saved (f : Base root s) (h : At s i) (small : n ≤ 6) : Saved s i n [] :=
  ⟨h.mapped,h.wide,h.ready,h.ip,f.room.fewer small,True.intro⟩

theorem Base.move (h : Base root s) (ch : Binary.Change s t lo hi)
    (limit : hi ≤ (stackPtr s + 40).toNat)
    (sp : stackPtr t = stackPtr s) (bp : gpr t 5 = gpr s 5) : Base root t := by
  refine ⟨?_,by rw [sp]; exact h.high,by rw [sp]; exact h.ptr,
    by rw [sp]; exact h.dist,?_,?_⟩
  · rw [sp]; exact h.room.move ch
  · rw [sp]; exact h.frame.move ch limit
  · rw [sp,locals,bp]; exact h.bp

theorem Base.still (h : Base root s) (path : Path s t i) (sp : gpr t 4 = gpr s 4)
    (bp : gpr t 5 = gpr s 5) : Base root t :=
  h.move (.still (lo := 0) (hi := 0) path.mem) (Nat.zero_le _) sp bp

variable [StackModel σ] [Separate σ]

/-- The service executes locally up to the fixed-file syscall and resumes
locally after it. A malformed network page returns without issuing a read. -/
def LaunchRoute (a t : X86.State σ) (p file : ByteArray) : Prop :=
  (Page.network p = false ∧ LocalPath Launch.Machine.consumeCode a t) ∨
  (Page.network p = true ∧ ∃ issue back,
    Launch.Machine.Pending a issue (pcAt 0x49b8) p ∧
    Launch.Machine.ReadResult issue back file ∧
    LocalPath Launch.Machine.consumeCode back t)

structure Launched (root s t : X86.State σ) (p file : ByteArray) : Prop where
  invoked : ∃ a, Invoke s a 0x18e5 0x49b8 2 ∧ Consumed a t p file ∧ LaunchRoute a t p file
  frame : Base root t
  here : At t 0x49b8
  sp : stackPtr t = stackPtr s
  bp : gpr t 5 = gpr s 5
  answer : dword t 0 = Launch.Machine.flag32 (Page.parse p file).isSome

end JobChannel.HTTPS.Agent.ServiceElf.Code
