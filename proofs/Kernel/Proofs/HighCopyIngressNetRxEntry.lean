import Kernel.Proofs.NicExecReport
import Kernel.Proofs.HighCopyStackTxEarly
import Kernel.Proofs.NicBarNetTxEarly
import Kernel.Proofs.RunServiceRecorded

namespace Kernel.Proofs.Direct.SlotModel.NetRow
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.KernelObjects.FdPipe Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.Direct.SlotModel.SysTransition
open Kernel.Proofs.Direct.SlotModel.DwordCompare (NetCall)
open Kernel.Proofs.Direct.Schedule (procTF_nat OutsideTF)
open RunService (Resident Active GuardedCpu DriverWord)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c d : PlatformState} {i j k l n h : Nat} {ip : Addr} {x y u : View}

def RxResident (e : PlatformEnv) (sig : SignalSchedule) (b : PlatformState)
    (i : Nat) (a : PlatformState) : Prop :=
  ¬ Tx.nicOffline KernelLinkMap.pinned a → ∃ h, Resident e sig b h i a

theorem RxResident.through (src : RxResident e sig b i a)
    (dma : a.nic.cfg.dma = c6iMetalLayout.nicDma)
    (path : Span e sig (GuardedCpu w e sig) i a l c)
    (frame : Frame RunService.CounterBytes a.cpu.external c.cpu.external) :
    RxResident e sig b l c := by
  intro up
  have down := GuardedCpu.offlineSpan path dma
  obtain ⟨p,res⟩ := src fun off => up (down off)
  exact ⟨p,res.through (path.map fun _ _ _ _ _ s => s.cpu.preserves s.empty s.register) frame down⟩

theorem rxOnline (mt : Matches x (view c)) (up : ¬ StackOnly.HighCert.offline x) :
    ¬ Tx.nicOffline KernelLinkMap.pinned c := by
  intro off
  apply up
  have win : Inside Direct.Inputs 0x62a9d8 4 := by
    refine ⟨by decide,by decide,?_⟩
    intro p lo hi
    change 0x62a9d8 ≤ p.toNat at lo
    change p.toNat < 0x62a9dc at hi
    exact .inl (.inl (by omega))
  have flag : memLoad c.cpu.external 0x62a9d8 32 = 0 := by
    rw [NicExec.flagLoad,show ramReadU32 c.cpu.external KernelLinkMap.pinned.nicOnlineFlag = 0 from off]
    rfl
  exact (mt.mem.load (n := 32) win).symm.trans flag

theorem rxEntrySaved (fresh : Fresh 0 u y) (hd : SysTransition.Handler y 35 0x200cae x)
    (permitted : Permitted 0 y) :
    NetCall x ∧ TxKept u x.ram ∧ x.regs[3] = Direct.Schedule.stackTF ∧
      x.regs[15] = Schedule.stride 0 := by
  refine ⟨(NetCall.ofHandler fresh.toCaller fresh.spAt permitted.2.2.2 hd).1,?_,?_,?_⟩
  · rw [hd.mem,SysTransition.pushed,fresh.spAt]
    exact TxKept.store ⟨fresh.words,fresh.ret,permitted.2.2.1⟩ _ _ (by decide) (by decide)
  · exact (hd.keep 3 (by decide) (by decide)).trans fresh.bx
  · exact (hd.keep 15 (by decide) (by decide)).trans fresh.stride

end Kernel.Proofs.Direct.SlotModel.NetRow
