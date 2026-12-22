import Kernel.Proofs.ConsoleRunByte
import Kernel.Proofs.BootPairReset
import Kernel.Proofs.UcAccessBus

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Console
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def Backed (m : Ram) : Prop := ∀ a, UartMemory a → (peek m a).isSome

theorem Backed.boot {w : InitialWorld} {e : PlatformEnv} {b : PlatformState}
    (hb : Booted pin w e b) : Backed b.cpu.external := by
  obtain ⟨d,device,_,ram⟩ := (entry hb).memory
  intro a uart
  have hu : 0xea600000 ≤ a.toNat ∧ a.toNat < 0xea601000 := uart
  rw [ram,BootPair.installed_mmio hb.1 e d.ram a (.inr uart),
    BootPair.reset_read (w := w) device,ite_eq_right (by omega),ite_eq_left (show Uart.page.contains a from uart)]
  rfl

structure Mapped (s : BusCpu) : Prop where
  root : s.CR3 = 0x1a00000
  boot : BootPT.Ready s.external.ram
  slots : UcWalk.Slots s.external.ram
  page : Backed s.external.ram

variable {s : BusCpu} {pc a : Addr} {v : BitVec 8}

omit [Kernel.Proofs.NetworkConfig] in
theorem Mapped.access (h : Mapped s) (hp : UartMemory a) : ByteAccess s a := by
  refine ⟨h.root,h.boot,h.slots,?_,h.page a hp⟩
  change 0xea600000 ≤ a.toNat ∧ a.toNat < 0xea601000 at hp
  exact ⟨.inr (by omega),by omega⟩

inductive Setup : Addr → Addr → BitVec 8 → Prop
  | line : Setup 0x20a405 0xea600003 3
  | interrupts : Setup 0x20a40a 0xea600001 0
  | latch : Setup 0x20a40f 0xea600003 0x80
  | divisorLow : Setup 0x20a414 0xea600000 1
  | divisorHigh : Setup 0x20a419 0xea600001 0
  | restore : Setup 0x20a41e 0xea600003 3
  | fifo : Setup 0x20a423 0xea600002 0xc7
  | modem : Setup 0x20a428 0xea600004 3

def setupBytes (d v : BitVec 8) : List UInt8 :=
  let am := AddrMode.base 13 (.d8 d)
  0x41 :: 0xc6 :: am.modrm 0 :: (am.tail ++ immBytes 8 v)

omit [Kernel.Proofs.NetworkConfig] in
theorem Setup.encoding (h : Setup pc a v) :
    ∃ d, Encoded pc (setupBytes d v) ∧ 0xea600003#64 + d.signExtend 64 = a := by
  cases h
  · exact ⟨0,by decide +kernel,rfl⟩
  · exact ⟨0xfe,by decide +kernel,rfl⟩
  · exact ⟨0,by decide +kernel,rfl⟩
  · exact ⟨0xfd,by decide +kernel,rfl⟩
  · exact ⟨0xfe,by decide +kernel,rfl⟩
  · exact ⟨0,by decide +kernel,rfl⟩
  · exact ⟨0xff,by decide +kernel,rfl⟩
  · exact ⟨1,by decide +kernel,rfl⟩

omit [Kernel.Proofs.NetworkConfig] in
theorem Setup.uart (h : Setup pc a v) : UartMemory a := by
  cases h <;> unfold UartMemory <;> decide

def Executed [Bindings] (s : BusCpu) (len : Nat) (use : Use) (d : Effect) : Prop :=
  ∃ t : BusCpu, X86.Machine.step s = some (.next t) ∧
    residue t = record len use (fun _ => false) (eraseBus s) ∧ Realizes s t d

def writeByte (x : View) (len : Nat) (a : Addr) (v : BitVec 8) : Effect :=
  ⟨x.pc + BitVec.ofNat 64 len,x.regs,x.flags,.store a v⟩

def readStatus (x : View) (status : UInt8) : Effect :=
  ⟨x.pc + 4,x.put 10 (status.toBitVec.setWidth 64),x.flags,.none⟩

variable [inst : Bindings]

omit [Kernel.Proofs.NetworkConfig] in
theorem Setup.run (h : Setup s.RIP a v) (cpu : CpuInput s) (map : Mapped s)
    (base : (project s).reg 13 = 0xea600003) :
    Executed s 5 .store (writeByte (project s) 5 a v) := by
  obtain ⟨d,enc,off⟩ := h.encoding
  let am := AddrMode.base 13 (.d8 d)
  have ea : am.addrAt s 5 = a := by
    rw [effective]
    change (project s).reg 13 + d.signExtend 64 = a
    rw [base]
    exact off
  have hr : RexPrefix (0x41 : UInt8).toBitVec := by unfold RexPrefix; decide
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.Kernel.Proofs.Direct.Console.immediateStep s cpu.armed [0x41]
    (by simpa using hr.scanPrefix) (by decide)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) am
    ⟨by decide,fun bad => by cases bad⟩
    (by rw [sc]; exact (AddrContext.rex _ _ am rfl rfl).toSeg) v
    (encodedAt cpu enc) enc.low (by
      rw [sc]
      change ByteAccess s (am.addrAt s 5)
      rw [ea]
      exact map.access h.uart)
  simp only [sc] at step
  refine ⟨_,step,rfl,rfl,advancePC cpu.armed.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  change memStore s.external (am.addrAt s 5) (v.signExtend 8) = memStore s.external a v
  rw [ea,BitVec.signExtend_eq]

omit [Kernel.Proofs.NetworkConfig] in
theorem transmit_run (cpu : CpuInput s) (map : Mapped s)
    (site : s.RIP = KernelLinkMap.pinned.uartTxWritePc)
    (base : (project s).reg 13 = 0xea600003) :
    Executed s 4 .store (writeByte (project s) 4 Uart.page.base ((project s).reg 0 |>.setWidth 8)) := by
  let am := AddrMode.base 13 (.d8 0xfd)
  have enc : Encoded s.RIP ([0x41] ++ 0x88 :: am.modrm 0 :: am.tail) := by
    rw [site]; unfold am; decide +kernel
  have ea : am.addrAt s 4 = Uart.page.base := by
    rw [effective]
    change (project s).reg 13 + (0xfd#8).signExtend 64 = _
    rw [base]
    rfl
  have hr : RexPrefix (0x41 : UInt8).toBitVec := by unfold RexPrefix; decide
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have step := IRQ.Library.Kernel.Proofs.Direct.Console.registerStep s cpu.armed [0x41]
    (by simpa using hr.scanPrefix) (by decide)
    (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) 0 am
    (by unfold am AddrMode.Valid; decide) (by rw [sc]; exact (AddrContext.rex _ _ am rfl rfl).toSeg)
    (by rw [sc]; exact .inl rfl) (encodedAt cpu enc) enc.low (by
      rw [sc]
      change ByteAccess s (am.addrAt s 4)
      rw [ea]
      exact map.access (by unfold UartMemory; decide))
  simp only [sc] at step
  refine ⟨_,step,rfl,rfl,advancePC cpu.armed.ready _,rfl,rfl,?_,.memory "store"⟩
  rw [afterStep_store_external]
  change memStore s.external (am.addrAt s 4) (((project s).reg 0).setWidth 8) = _
  rw [ea]; rfl

omit [Kernel.Proofs.NetworkConfig] in
theorem poll_run (cpu : CpuInput s) (map : Mapped s)
    (site : s.RIP = KernelLinkMap.pinned.uartStatusPollPc)
    (port : regRdx s = statusPort) :
    Executed s 4 .load (readStatus (project s) s.external.status) := by
  let am := AddrMode.base 2 .none
  have enc : Encoded s.RIP ([0x44] ++ 0x0f :: 0xb6 :: am.modrm 2 :: am.tail) := by
    rw [site]; unfold am; decide +kernel
  have ea : am.addrAt s 4 = statusPort := by
    rw [effective]
    change regRdx s + 0#64 = _
    rw [BitVec.add_zero,port]
  have hr : RexPrefix (0x44 : UInt8).toBitVec := by unfold RexPrefix; decide
  have sc := scanContext_rex s.DS (PrefixSegments.ofState s) hr
  have access := map.access (a := statusPort) (by unfold UartMemory; decide)
  have step := IRQ.Library.Kernel.Proofs.Direct.Console.loadStep s cpu.armed [0x44]
    (by simpa using hr.scanPrefix) (by decide)
    32 (.inr rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl) (by rw [sc]; rfl)
    2 am (by unfold am AddrMode.Valid; decide)
    (by rw [sc]; exact (AddrContext.rex _ _ am rfl rfl).toSeg)
    (encodedAt cpu enc) enc.low (by
      rw [sc]
      change ByteAccess s (am.addrAt s 4)
      rw [ea]; exact access)
  simp only [sc] at step
  refine ⟨_,step,rfl,rfl,advancePC cpu.armed.ready _,?_,rfl,rfl,.memory "load"⟩
  change (project s).put 10 ((memLoad s.external (am.addrAt s 4) 8).setWidth 64) = _
  rw [ea,UcWalk.status_load _ access.present]; rfl

end Kernel.Proofs.Direct.Console
