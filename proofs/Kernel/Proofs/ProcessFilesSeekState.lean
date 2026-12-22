import Kernel.Proofs.ProcessFilesRows
import Kernel.Proofs.ProcessFilesSeek
import Kernel.Proofs.ProcessFilesPool

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessFiles
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open SlotModel.SysTransition (PidStep)
open SlotModel.SysSeek (ReadByte Decision classify choose)
open SlotModel.DwordCompare.Write (position positionSet)
open ProcessView.Files (File Inode Description offset)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {i : Fin 16} {j t : Nat} {ip : Addr}
  {o : Description} {u : Inode}

theorem SeekAt.decision (ans : SeekAt w e sig b j i ip t c)
    (rt : FsRun.RuntimeTables w (traceWith e sig b j).cpu.external)
    (held : File (traceWith e sig b j) i (traceWith e sig b j).cpu.GPR[7].toNat o u) :
    let x := traceWith e sig b j
    let q := classify x.cpu.external o x.cpu.GPR[6] x.cpu.GPR[2]
    c.cpu.GPR[0] = q.result ∧ Frame ReadByte (q.update x.cpu.external) c.cpu.external := by
  obtain ⟨_,_,_,src,_,_,x,_,_,start,_,_,_,_,_,_,_,_,_,v,ret,vm⟩ := ans
  have fr : Frame ReadByte (traceWith e sig b j).cpu.external x.ram :=
    (src.frame.mono fun _ hp => ReadByte.input hp).trans
      (start.frame.mono fun _ hp => SlotModel.SysSeek.onReads i hp)
  obtain ⟨_,_,dx,_,si,di,_⟩ :=
    Direct.SysTransition.saved_arguments (traceWith e sig b j).cpu ip
  have fd : x.regs[6] = (traceWith e sig b j).cpu.GPR[7] := by
    rw [start.fd,src.origin.regs]; exact di
  have step : x.regs[2] = (traceWith e sig b j).cpu.GPR[6] := by
    rw [start.delta,src.origin.regs]; exact si
  have how : x.regs[1] = (traceWith e sig b j).cpu.GPR[2] := by
    rw [start.whence,src.origin.regs]; exact dx
  have eq := choice_at held fr rt.files rt.balanced (congrArg BitVec.toNat fd) x.regs[2] x.regs[1]
  rw [eq,step,how] at ret
  let q := classify (traceWith e sig b j).cpu.external o (traceWith e sig b j).cpu.GPR[6]
    (traceWith e sig b j).cpu.GPR[2]
  refine ⟨?_,(q.transfer fr).trans ((ret.frame.mono ?_).trans
    (vm.mem.mono fun _ hp => ReadByte.input hp))⟩
  · change (view c).regs[0] = q.result
    rw [vm.regs]
    exact ret.ax
  · intro p hp
    apply SlotModel.SysRead.Secure.dispatch_records
    rcases hp with field | row
    · exact FsRun.TableBytes.records field
    exact ⟨by omega,by omega⟩

theorem SeekAt.pool (ans : SeekAt w e sig b j i ip t c)
    (hw : valid w) (initial : Frame c6iMetalLayout.ramfsPool.contains
      (traceWith e sig b j).cpu.external (traceWith e sig b (j+1)).cpu.external) :
    Frame c6iMetalLayout.ramfsPool.contains (traceWith e sig b j).cpu.external c.cpu.external := by
  obtain ⟨k,a,pre,_,m,h,_,hist,avoid,_⟩ := ans
  have span : Span e sig (PidStep w e sig) k a m h :=
    hist.map fun _ _ _ _ _ step => .inr step
  apply (initial.trans (poolSpan hw (pre.trans span))).trans
  exact avoid.fold (fun _ z => Frame c6iMetalLayout.ramfsPool.contains h.cpu.external z.cpu.external)
    (Frame.refl _) (fun _ _ _ _ prev _ step =>
      prev.trans ((SlotModel.ClockRow.checkedOutside step.1.kernel).mono fun _ hp => poolOutside hw hp))

omit [Kernel.Proofs.NetworkConfig] in
theorem seekPosition {q : Decision} {m n : Ram}
    (fr : Frame ReadByte (q.update m) n) (write : q.write = some o) :
    offset n o = q.result.toNat := by
  have pos : position n o = position (q.update m) o :=
    SlotModel.SysSeek.rowRead fr o 16 64 (by decide)
  rw [← position_at,pos,Decision.update,write]
  exact congrArg BitVec.toNat (positionSet m o q.result)

end Kernel.Proofs.Direct.ProcessFiles
