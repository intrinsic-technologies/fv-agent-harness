import Kernel.Proofs.FamilyVmMmapFreeMapJournal
import Kernel.Proofs.FamilyVmMmapSearchLoop
import Kernel.Proofs.FamilyVmMmapSmallFinish

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun (entryAddr fieldAddr field_nat role_inside)
open Kernel.Proofs.Direct.UserAlloc (cursor2M kept brkArea)
open Kernel.Proofs.Direct.UserImage (hugePages hugePages_bound)
open Kernel.Proofs.Direct.SlotModel.UserImage (MappedCall)
open Kernel.Proofs.Direct.SlotModel.SysTransition (AtSchedule raxCell stateCell state_field rax_nat Reply)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

theorem valueFinishJ {s : Fin 16} {x u y : View} {v : Addr} (r : Started s 19 x u)
    (pc : y.pc = 0x20ba75) (sp : y.regs[4] = 0x123fec0) (value : y.regs[0] = v) (g : FixInv s u y.ram)
    (nb : v ≠ KernelObjects.Dispatch.kBlock) :
    JRun s 22 y (fun z => MmapPosted s u v z ∧ Frame BootPT.area y.ram z.ram) := by
  have sl := s.isLt
  refine (JRun.cert s (Registry.PC.Journal.Checked.Vm.mmapEpilogueW pc sp value g.words)).bind
    (m := 14) fun y2 ep => ?_
  obtain ⟨pc2,sp2,v2,bx2,_,_,_,_,r152,ram2⟩ := ep
  have reply : Reply s y2 := ⟨pc2,sp2,bx2.trans r.dispatch.bx,r152.trans r.dispatch.index⟩
  have outer : memLoad y2.ram 0x123ff48 64 = 0x2070b2 := by
    rw [ram2]
    refine (g.frame.load ⟨by decide,by decide,fun q lo hi => ?_⟩).trans r.dispatch.outer
    simp only [BitVec.reduceToNat] at lo hi
    exact ⟨kept.caller s (by unfold Window; omega),stackInput (by omega) (by omega)⟩
  have live : memLoad y2.ram (stateCell s) 32 = 1 := by
    have p1 := field_nat s (off := 688) (by decide)
    rw [ram2,state_field]
    refine (g.frame.load ?_).trans (by rw [← state_field]; exact r.dispatch.live)
    refine ⟨by omega,by omega,fun q lo hi => ⟨kept.role s ?_,?_⟩⟩
    · exact (role_inside s (off := 688) (by decide) (by decide)).2.2 q lo hi
    · apply FsRun.Records.input
      unfold FsRun.Records
      omega
  refine (JRun.cert s (toJournal (SysTransition.History.Safe.Reply.nonblocking reply outer live
    (by rw [v2]; exact nb)))).weaken ?_
  rintro z ⟨sched,eq⟩
  rw [v2] at eq
  have store : Frame (offResult s) y2.ram z.ram := eq.symm ▸ storeResult s y2.ram v
  have ra := rax_nat s
  refine ⟨⟨sched,?_,?_,?_⟩,?_⟩
  · rw [eq]
    exact WordAt.write _ _ _
  · rw [← ram2] at g
    exact (g.frame.mono fun _ h => ⟨h.1,h.2.2⟩).trans (store.mono fun _ h => h.2.1)
  · rw [← ram2] at g
    exact g.brk.trans (store.mono fun p hp => by unfold brkArea Window at hp; unfold offResult Window; omega)
  · rw [← ram2]
    exact store.mono fun p hp => by unfold offResult Window; unfold BootPT.area at hp; omega

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {model : PlatformState}
  {s : Fin 16} {u : View} {a E p k : Nat} {b : PlatformState}

omit [Kernel.Proofs.NetworkConfig] in
theorem FreeHead.matches {z : View} {d : PlatformState} (h : FreeHead a E p z)
    (mt : Matches z (view d)) : FreeHead a E p (view d) :=
  ⟨by rw [mt.pc]; exact h.pc,by rw [mt.regs]; exact h.sp,by rw [mt.regs]; exact h.bp,
    by rw [mt.regs]; exact h.page,by rw [mt.regs]; exact h.start,by rw [mt.regs]; exact h.stop⟩

abbrev RunExit (a : Nat) (z : View) : Prop :=
  z.pc = 0x20ba75 ∧ z.regs[4] = 0x123fec0 ∧ z.regs[0] = cursor2M a

end Kernel.Proofs.Direct.SlotModel.UserAlloc.Vm
