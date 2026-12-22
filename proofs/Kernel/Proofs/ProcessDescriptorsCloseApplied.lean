import Kernel.Proofs.ProcessDescriptorsCloseSpec
import Kernel.Proofs.ProcessDescriptorsClose
import Kernel.Proofs.FsRunChannels

namespace Kernel.Proofs.Direct.ProcessDescriptors
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Transport
open SlotModel.FsRecovery.SysClose (Exit room result index handler_frame tables_outside)
open SlotModel.FsRecovery.Close (handle handle_read)
open SlotModel.FsRun.Fcntl (Valid status)
open ProcessFiles (CloseAt closeResult unique physicalApplied)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 620000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b c : PlatformState} {j t : Nat} {i : Fin 16} {ip : Addr} {x y : View} {d : Fin 32}

private theorem targetCell (out : Exit x i 0x123ff18 0x200cae FsRun.poolWords y)
    (arg : d.val = x.regs[6].toNat) (bound : (handle x.ram i d).toNat ≤ 128) :
    ramReadU16 y.ram (fdAddr ProcessView.link i d) = 0 := by
  have small : x.regs[6].toNat < 32 := by rw [← arg]; exact d.isLt
  have eq : index x = d := Fin.ext ((Nat.mod_eq_of_lt small).trans arg.symm)
  apply UInt16.toNat_inj.mp
  by_cases ok : y.regs[0] = 0
  · rw [← eq]
    exact ((out.successful ok).2.cleared room).1
  have no : result x i ≠ 0 := fun h => ok (out.ax.trans h)
  rw [result,ite_eq_right (by omega),eq,status] at no
  have absent : (handle x.ram i d).toNat = 0 := by
    apply Classical.byContradiction
    intro ne
    exact no (ite_eq_left (show Valid (handle x.ram i d) from ⟨Nat.pos_of_ne_zero ne,bound⟩))
  rw [(out.error ok).2,← handle_read]
  exact absent

variable [Kernel.Proofs.NetworkConfig]

private theorem callerCell (ans : CloseAt w e sig b j i ip t c)
    (rt : FsRun.RuntimeTables w (Checked.Execution.traceWith e sig b j).cpu.external)
    (d : Fin 32) :
    ramReadU16 c.cpu.external (fdAddr ProcessView.link i d) =
      if d.val = (Checked.Execution.traceWith e sig b j).cpu.GPR[7].toNat then 0
      else ramReadU16 (Checked.Execution.traceWith e sig b j).cpu.external
        (fdAddr ProcessView.link i d) := by
  obtain ⟨_,_,_,src,_,_,x,_,_,_,fresh,hd,_,_,_,_,_,_,_,_,v,ex,_,vm⟩ := ans
  have arg : x.regs[6] = (Checked.Execution.traceWith e sig b j).cpu.GPR[7] :=
    (hd.args 0).2.1.trans (fresh.user _ src.origin.regs).2.1
  have pre : Frame FsRun.TableBytes (Checked.Execution.traceWith e sig b j).cpu.external x.ram :=
    (src.frame.mono fun _ hp => FsRun.Records.input (FsRun.TableBytes.records hp)).trans
      ((fresh.frame.mono fun _ hp => tables_outside hp i).trans
        ((handler_frame fresh hd).mono fun _ hp => FsRun.TableBytes.records hp))
  have post : Frame FsRun.TableBytes v.ram c.cpu.external :=
    vm.mem.mono fun _ hp => hp.records.input
  have before := (FsRun.TableBytes.channels pre).fd i d
  have after := (FsRun.TableBytes.channels post).fd i d
  rw [← arg,FsRun.fd_low,← after]
  split
  · rename_i hit
    rw [← FsRun.fd_low]
    apply targetCell ex hit
    rw [handle_read,FsRun.fd_low,← before,← FsRun.fd_low,← FsRun.slot_read]
    exact rt.files.slots i d
  · rename_i miss
    rw [FsRun.fd_low,ex.othersRdi room (.inr miss),before]

theorem closeApplied : CloseApplied := by
  intro w e sig b i j t hb cov call nr app d
  have sim : Refinement.Match e sig b := ProcessBoundary.replay hb
  obtain ⟨ent,_,_,issued⟩ := ProcessBoundary.issued hb (cov.mono app.order) call
  have pre := sim.state (cov.mono (Nat.le_of_lt app.order))
  have seen := app.pc
  rw [sim.state cov] at seen
  obtain ⟨m,le,applied,ans⟩ := closeResult ent issued (by rw [← pre]; exact nr) app.order (.inr seen)
  have eq := unique (physicalApplied sim (cov.mono le) applied) app
  subst m
  rw [pre,sim.state cov]
  exact callerCell ans ent.src.resources.tables d

end Kernel.Proofs.Direct.ProcessDescriptors
