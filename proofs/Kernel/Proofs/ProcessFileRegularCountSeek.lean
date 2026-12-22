import Kernel.Proofs.ProcessFileRegularCountMode
import Kernel.Proofs.ProcessFileRegularSeek

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysSeek (Decision choose)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000

theorem tableLowBoth {m r : Ram} (tab : Frame FsRun.TableBytes m r)
    (low : Frame (fun p => 0x20d000 ≤ p.toNat ∧ p.toNat < 0x211d60) m r) :
    both m → both r := by
  apply stableBoth
  intro p hp
  rcases hp with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · exact tab p (.inl (.inr ⟨inode.1,by omega⟩))
  · exact tab p (.inr (.inr (.inl ⟨k,row⟩)))
  · unfold Window at cwd
    exact low p ⟨by omega,by omega⟩
  unfold Window at state
  exact low p ⟨by omega,by omega⟩

theorem seekBoth [Kernel.Proofs.NetworkConfig] : AtResult both SeekAt := by
  intro w e sig b j i n ip t c _ _ ans old
  obtain ⟨_,_,_,src,_,_,x,_,_,start,_,_,_,_,_,_,_,_,_,v,ret,vm⟩ := ans
  have before : Frame (SlotModel.SysSeek.preserved i)
      (traceWith e sig b j).cpu.external x.ram :=
    (src.frame.mono fun _ hp => hp.1).trans start.frame
  let q : Decision := choose x.ram i x.regs[6] x.regs[2] x.regs[1]
  have post : Frame FsRun.Records (q.update x.ram) c.cpu.external :=
    (ret.frame.mono fun _ hp => SlotModel.SysRead.Secure.dispatch_records hp).trans
      (vm.mem.mono fun _ hp => FsRun.Records.input hp)
  exact readBoth post (tableLowBoth (q.fields x.ram)
    ((q.outside x.ram).mono fun _ hp => .inl hp.2) (replyBoth before old))

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
