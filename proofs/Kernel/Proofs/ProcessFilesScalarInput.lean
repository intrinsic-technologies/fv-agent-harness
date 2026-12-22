import Kernel.Proofs.ProcessFilesArrival
import Kernel.Proofs.ProcessFilesRows
import Kernel.Proofs.RunGuardFreshReadEntry

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open ProcessView.Files (File Inode Description)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c x : PlatformState} {i : Fin 16} {j t num : Nat} {ip : Addr}
  {o : Description} {u : Inode}

structure ScalarInput (x c : PlatformState) : Prop where
  tables : Frame FsRun.TableBytes x.cpu.external c.cpu.external
  fd : (view c).regs[6] = x.cpu.GPR[7]
  buf : (view c).regs[2] = x.cpu.GPR[6]
  len : (view c).regs[1] = x.cpu.GPR[2]

theorem Arrived.scalar (a : Arrived w e sig b j i ip num t c) :
    ScalarInput (traceWith e sig b j) c := by
  obtain ⟨_,_,_,src,_,_,_,_,_,_,x,y,fresh,hd,mt⟩ := a
  have fr := RunGuardCold.Fresh.toEntry fresh hd mt
  obtain ⟨_,di,si,dx,_⟩ := fresh.user _ src.origin.regs
  have fd : x.regs[6] = SlotModel.SysTransition.saved y 0x248 := (hd.args 0).2.1
  have buf : x.regs[2] = SlotModel.SysTransition.saved y 0x250 := (hd.args 0).2.2.1
  have len : x.regs[1] = SlotModel.SysTransition.saved y 0x258 := (hd.args 0).2.2.2.1
  refine ⟨(src.frame.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)).trans
    (fr.mono fun _ hp => ⟨FsRun.Records.input (FsRun.TableBytes.records hp),
      SlotModel.FsRecovery.SysClose.tables_outside hp i⟩),?_,?_,?_⟩
  · rw [mt.regs]; exact fd.trans di
  · rw [mt.regs]; exact buf.trans si
  · rw [mt.regs]; exact len.trans dx

omit [Kernel.Proofs.NetworkConfig] in
theorem ScalarInput.selected (a : ScalarInput x c)
    (held : File x i x.cpu.GPR[7].toNat o u) :
    ∃ d : Fin 32, (view c).regs[6] = bump d.val ∧
      (memLoad (view c).ram (Transport.fdAddr lm i d) 16).toNat = o.val+1 ∧
      (SlotModel.SysRead.tag (view c).ram o = 1 ∨ SlotModel.SysRead.tag (view c).ram o = 2) := by
  have present := file_frame a.tables held
  obtain ⟨d,v,idx,_⟩ := present.1
  refine ⟨d,?_,?_,kind_at present⟩
  · apply BitVec.eq_of_toNat_eq
    rw [a.fd,bump,addr_nat (by omega),v]
  change (memLoad c.cpu.external (Transport.fdAddr lm i d) 16).toNat = _
  rw [(FsRecovery.descriptor_reads _ _ _).1]
  exact idx

end Kernel.Proofs.Direct.ProcessFiles
