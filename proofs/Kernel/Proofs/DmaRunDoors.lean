import Kernel.Proofs.DmaRunDoorView
import Kernel.Proofs.DmaRunRuntime

namespace Kernel.Proofs.Direct.DmaRun
open X86.Machine Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Proofs.Checked.Ena
open scoped Service
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
openEnaInternals

variable {cfg : Ena.Config} {m : Ram} {d z : Ena.Device} {c : DestroyCommand}

theorem runtime (i : Ena.Input) (f : Option ByteArray)
    (dma : cfg.dma = c6iMetalLayout.nicDma) (rd : z.ctrl.readRequest = none)
    (groups : z.ctrl.groups = 0) (pending : TeardownPending (captureStep cfg d m)) (door : Doors cfg d m z) :
    let io := applyBar0Writes cfg d m i
    Runtime z (Kernel.Proofs.Checked.Ena.deliverAsyncRx cfg io.nic io.ram f i).nic := by
  let s := (barEvents cfg m).foldl handle (beginStep cfg d m)
  let ctl := serviceControl s i
  let rx := finishRx ctl i
  let pre := prepareService cfg d m i (barEvents cfg m)
  let io := applyBar0Writes cfg d m i
  have same : kernelView s.nic = kernelView z := door
  have read := congrArg (fun d => d.ctrl.readRequest) same
  have g := congrArg (fun d => d.ctrl.groups) same
  have h : Runtime z ctl.nic :=
    (runtime_control s i dma (read.trans rd) (g.trans groups) pending).before same
  have done : Runtime z rx.nic := h.rx (finish_receive ctl i).dev
  have repair : pre.nic = rx.nic := (repaired rx [Reg.ver,Reg.ctrlVer,Reg.caps,Reg.devSts,Reg.acqTail]).1
  have fixed : Runtime z pre.nic := by rw [repair]; exact done
  have tx : Runtime z io.nic := fixed.transmit dma i
  exact tx.rx (async_frame cfg io.nic io.ram f i)

end Kernel.Proofs.Direct.DmaRun
