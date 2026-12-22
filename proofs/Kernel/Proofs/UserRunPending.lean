import Kernel.Proofs.UserRunTables
import Kernel.Proofs.UserRunResume
import Kernel.Proofs.UserRunIssue
import Kernel.Proofs.FxStateFrames
import Kernel.Proofs.UserFaultSysService

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.UserRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k n : Nat} {b c d : PlatformState} {i : Fin 16} {ip : Addr}

structure DebugEntry (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (i : Fin 16) (d : PlatformState) : Prop where
  retirement : Retired w e sig k d i (UserFault.debugResult e (raiseSignal (sig k) d))
  replay : BootPair.ModelReplay w e sig k d
  edge : let a := raiseSignal (sig k) d
         let z := complete e a (UserFault.debugResult e a)
         RunEdge w e sig k d z.1 z.2
  landing : let a := raiseSignal (sig k) d
            let f := (complete e a (UserFault.debugResult e a)).1
            SlotModel.Ready w e f ∧ SlotModel.Segments f ∧ Trap i f ∧ KernelSaved d f ∧
              Frame Inputs d.cpu.external f.cpu.external
  tables : let a := raiseSignal (sig k) d
           TableFrame d (complete e a (UserFault.debugResult e a)).1

theorem SysDebug.entry (db : SysDebug i d) (p : Resume.Boundary (RunPrefix I) w e sig b k d)
    (support : Support w d) : DebugEntry w e sig k i d := by
  have atK := at_prefix p
  obtain ⟨r,rep,_⟩ := db.retired atK
  have code := (boot_immutable p.boot).frame (p.intact.frame.mono fun _ hp => .inl hp)
  exact ⟨r,rep,db.edge p,db.serviced atK code support.present support.precise,r.tables atK⟩

theorem Retired.pending (r : Retired w e sig k c i
      (callResult (input e (raiseSignal (sig k) c)) n ip))
    (p : Resume.Boundary (RunPrefix I) w e sig b k c) (h : Source i c) (sup : Support w c)
    (single : (fetchInput (input e (raiseSignal (sig k) c))).Debug_Single_Step_Trap_Detected = true) :
    let a := raiseSignal (sig k) c
    let z := complete e a (callResult (input e a) n ip)
    SysDebug i z.1 ∧ RunEdge w e sig k c z.1 z.2 ∧
      CoveredPrefix e sig b (k+1) ∧ traceWith e sig b (k+1) = z.1 ∧
      DebugEntry w e sig (k+1) i z.1 := by
  let a := raiseSignal (sig k) c
  let s := input e a
  let z := complete e a (callResult s n ip)
  have atK := at_prefix p
  have db := (r.sysDebug atK h single).1
  have edge : Edge e sig k c z.1 z.2 := r.step.retire
  have checked := r.ordinary_edge p h.slot (call_controls s n ip).nmi
  obtain ⟨cov,next,_⟩ := edge.actual p.atIndex p.covered
  have dma : c.nic.cfg.dma = c6iMetalLayout.nicDma := p.cfg.symm ▸ (entry p.boot).dma
  have bar : c.nic.cfg.mmioBase = w.nicMmioBase := p.cfg.symm ▸ (entry p.boot).bar
  have intact := p.intact.step p.boot.1 dma bar r.step (r.preserved p.boot.1)
  have post : Resume.Boundary (RunPrefix (fun _ _ _ _ _ y => SysDebug i y)) w e sig b (k+1) z.1 :=
    ⟨p.boot,cov,next,⟨p.inv.1.snoc edge checked,db⟩,intact,edge.timing.2.2.1.trans p.cfg⟩
  exact ⟨db,checked,cov,next,db.entry post (r.support p.boot.1 sup db.memory)⟩

end Kernel.Proofs.Direct.UserRun
