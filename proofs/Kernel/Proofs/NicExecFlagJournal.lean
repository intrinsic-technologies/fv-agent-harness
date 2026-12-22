import Kernel.Proofs.NicExecFlagRaw
import Kernel.Proofs.NicExecClear
import Kernel.Proofs.NicExecReport

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.NicExec
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {i : Nat}
  {b c : PlatformState} {o : StepObs} {v : BitVec 32}

omit [Kernel.Proofs.NetworkConfig] in
theorem flagNoMac (v : BitVec 32) : MacLog.Untouched (Write.store 0x62a9d8 v).journal := by
  intro j u mem
  obtain ⟨l,hl,addr,_⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
  have eq := congrArg BitVec.toNat addr
  change (BitVec.ofNat 64 0x62a9d8 + BitVec.ofNat 64 l).toNat =
    (BitVec.ofNat 64 0x62a9c6 + BitVec.ofNat 64 j.val).toNat at eq
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add,addr_nat (by omega),addr_nat (by omega)] at eq
  omega

theorem ClearStep.noMac (h : ClearStep w e sig i b c o) :
    MacLog.Untouched (storesAt e (raiseSignal (sig i) b)) := by
  rcases h.2 with safe | ⟨_,stores⟩
  · intro j v mem
    apply (safe _ _ mem).1
    change Window 0x62a9c6 6 (BitVec.ofNat 64 0x62a9c6 + BitVec.ofNat 64 j.val)
    unfold Window
    rw [← BitVec.ofNat_add,addr_nat (by omega)]
    omega
  · rw [stores]
    exact flagNoMac _

omit [Kernel.Proofs.NetworkConfig] in
theorem flagRetirement (cpu : MacLog.Replays e (raiseSignal (sig i) b))
    (stores : storesAt e (raiseSignal (sig i) b) = (Write.store 0x62a9d8 v).journal) :
    retiredMemory e (raiseSignal (sig i) b) = some (memStore b.cpu.external 0x62a9d8 v) := by
  obtain ⟨m,ret,log⟩ := cpu
  rw [stores,(raised_fields (sig i) b).2.2.2.2.1] at log
  have put := MacLog.Journal.store b.cpu.external 0x62a9d8 v
  exact ret.trans (congrArg some (Eq.trans log (Eq.symm put)))

omit [Kernel.Proofs.NetworkConfig] in
theorem flagAfterService (hw : valid w) (edge : Edge e sig i b c o)
    (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma) (bar : b.nic.cfg.mmioBase = w.nicMmioBase)
    (ret : retiredMemory e (raiseSignal (sig i) b) = some (memStore b.cpu.external 0x62a9d8 v)) :
    (ramReadU32 c.cpu.external MacLog.flag).toBitVec = v := by
  have cfg := congrArg NicState.cfg (raised_fields (sig i) b).1
  have frame := device_frame_on (P := Window 0x62a9d8 4) edge ret
    (cfg.symm ▸ dma) (cfg.symm ▸ bar) (fun _ hp => flagAway hw hp)
  rw [← flagLoad]
  exact (frame.load (a := 0x62a9d8) (n := 32) ⟨by decide,by decide,fun _ lo hi => ⟨lo,hi⟩⟩).trans
    (read_back b.cpu.external 0x62a9d8 v (by decide) (by decide))

structure ZeroStore (e : PlatformEnv) (sig : SignalSchedule)
    (i : Nat) (b c : PlatformState) : Prop where
  pc : b.cpu.RIP = 0x209426
  cpl : b.cpu.CPL = 0
  next : c.cpu.CPL = 0
  replay : MacLog.Replays e (raiseSignal (sig i) b)
  protect : MacLog.Protected (storesAt e (raiseSignal (sig i) b))
  journal : storesAt e (raiseSignal (sig i) b) = (Write.store 0x62a9d8 0#32).journal
  mac : MacLog.Untouched (storesAt e (raiseSignal (sig i) b))
  retired : retiredMemory e (raiseSignal (sig i) b) = some (memStore b.cpu.external 0x62a9d8 0#32)
  flag : ramReadU32 c.cpu.external MacLog.flag = 0

theorem ClearStep.effect (h : ClearStep w e sig i b c o) (hw : valid w)
    (edge : Edge e sig i b c o) (dma : b.nic.cfg.dma = c6iMetalLayout.nicDma)
    (bar : b.nic.cfg.mmioBase = w.nicMmioBase) :
    Guarded w e sig i b c o ∨ ZeroStore e sig i b c := by
  rcases h.2 with safe | ⟨pc,stores⟩
  · exact .inl ⟨h.1,safe⟩
  · have cpu := RunMac.quiet h.1
    have ret := flagRetirement cpu.replay stores
    exact .inr ⟨pc,h.1.ring,h.1.nextRing,cpu.replay,cpu.protected,stores,h.noMac,ret,
      UInt32.toBitVec_inj.mp (flagAfterService hw edge dma bar ret)⟩

end Kernel.Proofs.Direct.NicExec
