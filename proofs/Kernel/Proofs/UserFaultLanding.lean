import Kernel.Proofs.UserFaultHistory
import Kernel.Proofs.UserRunLanding
import Kernel.Proofs.TrapLandingScheduled
import Kernel.Proofs.SlotModelPrior
import Kernel.Proofs.SlotModelTrapSelected
import Kernel.Proofs.UserFaultPlan
import Kernel.Proofs.UserFaultResources

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.UserRun (Prior TableFrame Landing UserMemory)
open Kernel.Proofs.Direct.UserFault (Hardware index)
open Kernel.Proofs.Direct.SlotModel.TrapLanding (Dispatched UserStep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
set_option pp.structureInstances false
set_option pp.maxSteps 320

variable {I : Invariant} {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k l : Nat} {b c d a : PlatformState} {t : BusCpu} {i : Fin 16}
  {v : Int} {x y : View} {o : StepObs}

omit [Kernel.Proofs.NetworkConfig] in
theorem arrival_records (h : TrapLanding.Arrived v x y) : Frame records x.ram y.ram := by
  apply h.frame.mono
  intro p hp
  refine ⟨?_,?_⟩
  · by_cases lo : p.toNat < 0x20d210
    · exact .inr (.inr (.inl ⟨hp.1,lo⟩))
    · exact Workspace.input (.inl ⟨by omega,Nat.lt_trans hp.2 (by decide)⟩)
  · unfold records at hp
    unfold Window
    omega

theorem arrival_owner (prior : Owner i b) (arr : Dispatched w e i v b c) : Owner i c :=
  prior.frame arr.kept.root arr.arrived.guards

theorem arrival_call (owner : Owner i c) (hv : Hardware v) (arr : Dispatched w e i v b c) :
    Caller i (index v hv) (view c) :=
  ⟨arr.arrived.pc,arr.arrived.sp,arr.arrived.arg,arr.arrived.ret,arr.arrived.number,owner.current⟩

theorem arrival_context (land : Landing w sig k i b) (off : UserInstr.BusLockOff b.cpu)
    (arr : Dispatched w e i v b c) : Context w e c :=
  ⟨arr.ready,arr.back,arr.cs,arr.stack,arr.nonCode land.nonCode,arr.flatStack land.flatStack,
    arr.segments,arr.system,arr.image,arr.holes,arr.busOff off⟩

theorem arrival_history (land : Landing w sig k i b) (arr : Dispatched w e i v b c)
    (path : Span e sig (UserStep w e sig) k b l c) : History sig l b c :=
  by
    have tabs := path.fold (fun _ a => TableFrame b a) (Frame.refl _) (by
      rintro _ x _ _ prev _ (h | ⟨_,_,h⟩)
      · exact prev.trans h.descriptors
      · exact prev.trans (show TableFrame x _ from h.descriptors))
    refine ⟨path.fold (Prior sig) land.prior ?_,⟨land.trap.memory.holes.slot arr.kept.tables,
      land.trap.memory.installed.frame tabs.fields,arr.back,arr.ready.backed,?_⟩,tabs⟩
    · rintro _ _ _ _ _ _ (h | ⟨_,_,h⟩) <;> exact h.prior
    · intro u
      apply path.fold (fun _ a => UserRun.SlotBacked a.cpu.external u) (land.trap.memory.slots u)
      rintro _ _ _ _ prev _ (h | ⟨_,_,h⟩) <;> exact prev.frame (h.slot arr.ready.world u)

structure FaultExit (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule) (l : Nat)
    (i : Fin 16) (v : Int) (hv : Hardware v) (b d : PlatformState) : Prop where
  path : ∃ c, Dispatched w e i v b c ∧ ExitReached w e i (index v hv) c d
  history : History sig l b d
  resources : Resources i d.cpu.external
  gdt : WordAt d.cpu.external 0x1200018 0x00cf13000000ffff
  ss : d.cpu.SS = b.cpu.SS
  data : DataKept b d
  records : Frame FaultDispatch.records b.cpu.external d.cpu.external

def cost (v : Int) (hv : Hardware v) : Nat := TrapLanding.cost v + steps (index v hv)

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
