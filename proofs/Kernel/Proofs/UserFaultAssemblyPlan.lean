import Kernel.Proofs.UserFaultAssembly
import Kernel.Proofs.AssemblyRun
import Kernel.Proofs.UserFaultRejoin
import Kernel.Proofs.TrapLandingGuarded
import Kernel.Proofs.TrapLandingMemory
import Kernel.Proofs.UserMapRunFlush

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.SymbolRegions
open Kernel.Proofs.Direct.UserRun (AtTrap Transition TableFrame)
open Kernel.Proofs.Direct.UserFault (Hardware index)
open Kernel.Proofs.Direct.SlotModel.TrapLanding (ControlledUser Dispatched UserStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k j l : Nat} {base x y c d : PlatformState} {i : Fin 16} {o : StepObs}
  {v : Int} {hv : Hardware v}

structure AtProc (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (k : Nat) (x y : PlatformState) (i : Fin 16) (v : Int) (hv : Hardware v)
    (l : Nat) (d : PlatformState) : Prop where
  first : Frame (UserRun.Stable i) x.cpu.external y.cpu.external
  land : AtTrap w sig (k+1) i y
  trace : ∃ j c, Span e sig (ControlledUser w e sig) (k+1) y j c ∧ Dispatched w e i v y c ∧
    Span e sig (Trap.ProtectedStep w e sig) j c l d ∧ ExitReached w e i (index v hv) c d

theorem trapPlan (p : RunSecurity.At I w e sig base (k+1) y)
    (user : Assembly.User w e sig base k x i)
    (step : Transition w e sig base k x i y o) (land : AtTrap w sig (k+1) i y) :
    ∃ (v : Int) (hv : Hardware v),
      Resume.PlanCost e sig (Assembly.Tick w e sig base) (cost v hv) (k+1) y
        (AtProc w e sig k x y i v hv) := by
  have ctx := TrapLanding.Context.ofAt p land.present land.precise
  have owner := trapOwner p user step land
  obtain ⟨v,hv,stub⟩ := TrapLanding.controlled_user_plan (sig := sig) (k := k+1)
    ctx land.trap land.saved
  refine ⟨v,hv,?_⟩
  apply (stub.history.map (Q := Assembly.Tick w e sig base)
    fun _ _ _ _ _ h => stubTick h.1.1.1 h.2).bind (m := steps (index v hv))
  rintro j c ⟨path,_,arr⟩
  apply (dispatchTicks (base := base) (j := j) ctx.env land owner hv arr).weaken
  rintro l d ⟨tail,exit,_⟩
  exact ⟨trapFrame p step,land,j,c,path,arr,tail,exit⟩

theorem trapHere (p : Assembly.Here w e sig base (k+1) y)
    (user : Assembly.User w e sig base k x i)
    (step : Transition w e sig base k x i y o) (land : AtTrap w sig (k+1) i y) :
    ∃ (v : Int) (hv : Hardware v),
      Resume.PlanCost e sig (Assembly.Tick w e sig base) (cost v hv) (k+1) y
        (AtProc w e sig k x y i v hv) :=
  trapPlan (UserRun.at_prefix p) user step land

namespace AtProc
variable (h : AtProc w e sig k x y i v hv l d)
include h

theorem owner : Owner i d := by
  obtain ⟨_,_,_,_,_,exit⟩ := h.trace
  exact exit.owner

theorem args :
    d.cpu.RIP = 0x200f70 ∧ d.cpu.GPR[4] = 0x123ff28 ∧
    d.cpu.GPR[7] = Direct.ProcessRun.entryAddr i ∧ d.cpu.GPR[6] = signal v.toNat ∧
    memLoad d.cpu.external 0x123ff28 64 = 0x200d7d ∧
    memLoad d.cpu.external 0x123ff48 64 = 0x20749b := by
  obtain ⟨_,_,_,_,_,exit⟩ := h.trace
  exact ⟨exit.run.pc,exit.run.sp,exit.run.proc,exit.run.si,exit.run.fetch,exit.run.ret⟩

theorem kernel : Span e sig (UserStep w e sig) (k+1) y l d := by
  obtain ⟨_,_,stub,_,tail,_⟩ := h.trace
  exact (stub.map (Q := UserStep w e sig) fun _ _ _ _ _ hit => hit.1.1.1).trans
    (tail.map fun _ _ _ _ _ hit => .inl hit.1)

theorem tables : TableFrame x d := by
  have start : TableFrame x y := h.first.mono fun _ hp => .inr (.inl hp)
  exact h.kernel.fold (fun _ s => TableFrame x s) start
    fun _ _ _ _ before _ hit => before.trans hit.descriptors

theorem recordsFrame : Frame records x.cpu.external d.cpu.external := by
  obtain ⟨_,_,_,arr,_,exit⟩ := h.trace
  exact (h.first.mono (Q := records) fun _ hp => hp.stable).trans
    ((arrival_records arr.arrived).trans exit.run.records)

theorem cr3Field :
    memLoad d.cpu.external (UserMap.cr3Addr i) 64 =
      memLoad x.cpu.external (UserMap.cr3Addr i) 64 := by
  apply h.recordsFrame.load
  unfold Inside records
  rw [UserMap.cr3_nat]
  exact ⟨by omega,by omega,fun _ lo hi => ⟨by omega,by omega⟩⟩

theorem history : History sig l y d := by
  obtain ⟨_,_,stub,arr,tail,exit⟩ := h.trace
  have hist := arrival_history h.land.toLanding arr (stub.map fun _ _ _ _ _ hit => hit.1.1.1)
  have edges := Trap.Guarded.path tail
  exact ⟨Trap.Checked.priorBlock edges hist.prior,
    Trap.Checked.memory edges arr.ready exit.context.ready exit.kept hist.memory exit.context.back,
    hist.tables.trans (Trap.Checked.tables edges)⟩

theorem selected : Trap.Selected w e i d := by
  obtain ⟨_,_,_,_,_,exit⟩ := h.trace
  have ctx := exit.context
  exact ⟨ctx.ready,ctx.segments,ctx.system,ctx.image,h.owner.root,h.history.memory,ctx.busOff⟩

theorem entry (res : Resources i x.cpu.external) : ProcEntry i v hv k x y w e sig l d := by
  obtain ⟨_,c,_,arr,_,exit⟩ := h.trace
  have data := arr.data.trans exit.data
  have hist := h.history
  have call : FaultExit w e sig l i v hv y d :=
    ⟨⟨c,arr,exit⟩,hist,res.frame h.recordsFrame,hist.tables.gdt h.land.gdt,
      exit.ss.trans arr.ss,data,(arrival_records arr.arrived).trans exit.run.records⟩
  exact ⟨call,⟨data.ordinary h.land.data,exit.context.busOff⟩,h.tables,h.recordsFrame,h.kernel⟩
end AtProc

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
