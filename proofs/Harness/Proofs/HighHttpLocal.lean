import Harness.Proofs.HighHttpStep

set_option autoImplicit false
set_option backward.isDefEq.lazyWhnfCore true
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

namespace JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
attribute [local instance] SiteScope.noFill
open JobChannel.Broker.Linked JobChannel.Broker.Linked.Binary
open JobChannel.Startup JobChannel.Gate JobChannel.CoreTransfer
open X86 X86.Machine X86.Helpers X86.UserProcess X86Proofs
open ServiceElf.Ops Http Http.Cpu
open Secure (globalEnd Point dataStart)
open ToolsArgs (Instruction)
open scoped JobChannel.Broker.Linked.Binary.Slot3 JobChannel.Startup.Virtual

variable {s t u : Slot.CPU} {env : Origin} {i j n k : Nat}

structure LocalPath (s t : Slot.CPU) (j top : Nat) : Prop extends Http.Cpu.Local s t j top where
  cert : Passage s t

theorem LocalPath.widen (h : LocalPath s t j k) (n : Nat) (size : k ≤ n := by decide) :
    LocalPath s t j n := ⟨h.toLocal.widen n size,h.cert⟩

theorem LocalPath.then (h : LocalPath s t i k) (q : LocalPath t u j k) : LocalPath s u j k :=
  ⟨h.toLocal.then q.toLocal,h.cert.join q.cert⟩

theorem LocalPath.path (q : FrameAt s i) (h : ProtectedPath s t j) (sp : stackPtr t = stackPtr s)
    (bp : gpr t 5 = gpr s 5) : LocalPath s t j k :=
  ⟨.path q h.forget sp bp,.fixed h.safe⟩

theorem LocalPath.sameRegs (q : FrameAt s i) (h : ProtectedPath s t j) (g : gpr t = gpr s) :
    LocalPath s t j 0 := ⟨.sameRegs q h.forget g,.fixed h.safe⟩

theorem LocalPath.later (h : LocalPath s t i k) (p : ProtectedPath t u j) (sp : stackPtr u = stackPtr t)
    (bp : gpr u 5 = gpr t 5) : LocalPath s u j k :=
  h.then (.path h.here p sp bp)

theorem LocalPath.same (h : LocalPath s t j k) : SameTransport s t :=
  .above h.ch (by decide)

theorem LocalPath.step (h : LocalPath s t j k) (small : k ≤ 56 := by decide) :
    Fragment env s t j [] :=
  ⟨Progress.walk h.cert h.same,h.here,h.sp,
    (InputDelta.stack (lo := afterLine) h.ch (Nat.le_refl _) (by omega)).response (Nat.le_refl _),
    .fromKeep fun x _ top => h.ch.other x (.inl (Nat.lt_of_lt_of_le top (by decide)))⟩

theorem Ready.localPath (h : Ready env s) (p : LocalPath s t j k) : Ready env t :=
  ⟨env.driver.ordinary p.cert p.same h.atSite,h.clean,HighLines.roomEq h.room p.sp⟩

structure Cell (s t : Slot.CPU) (j off : Nat) {n : Nat} (v : BitVec n) : Prop where
  run : LocalPath s t j (96-off+n/8)
  put : SlotPut s t j off v

variable {op : Instruction Slot.Mem}

theorem writeCell (q : FrameAt s i) (next off : Nat) (val : BitVec n)
    (pin : Slice ServiceElf.image op.off op.raw) (pre : op.pre s)
    (dst : (op.effect s).rip = pcAt next)
    (put : (op.effect s).writes = [⟨(Operand.mem (slotAddr s off) : Operand n),val⟩])
    (size : n = 32 ∨ n = 64 := by decide)
    (low : 40+n/8 ≤ off := by decide) (high : off ≤ 96 := by decide)
    (src : op.off = i := by rfl) (lo : i < 0x4c6e := by decide)
    (edge : SafeEdge i (pcAt next) := by decide)
    (away : ProtectedOffset next := by decide)
    (site : SiteAt i op.raw.length s op.pre := by transport_site) :
    ∃ t, Cell s t next off val := by
  obtain ⟨t,cell⟩ := q.put (op := op) next off val pin pre dst put size low high
  have cert := CertStep.ofStep q.point.here op pre pin lo
    (by rw [cell.run.here.point.rip]; exact edge) cell.store.next src site
  have pos := q.addr off high
  have above : Launch.Machine.srcEnd ≤ (stackPtr s).toNat := q.point.top
  have path := HighLines.stackStep cert cell.run.here.point.rip cell.store.change (by omega) away
  exact ⟨t,⟨cell.run,.fixed path⟩,cell⟩

end JobChannel.HTTPS.Agent.ServiceElf.Transport.HighHttp
