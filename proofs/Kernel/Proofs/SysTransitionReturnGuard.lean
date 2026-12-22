import Kernel.Proofs.SlotModelReady
import Kernel.Proofs.UserRunPath
import Kernel.Proofs.RegistryPCSpan
import Kernel.Proofs.LoaderBoundarySlotJournal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b a c : PlatformState} {i : Fin 16} {x : View} {f : Addr} {o : StepObs}

theorem returnStores (h : ReturnStep w e sig i f k a c o)
    (p : Addr) (v : UInt8) (mem : (p,v) ∈ storesAt e (raiseSignal (sig k) a)) :
    0x62a9f0 ≤ p.toNat := by
  cases h with
  | pause irq =>
    cases irq with
    | enter q =>
      have hit := perm_nmiFrameAddresses_subset (prof := awsInterruptProfile)
        (by decide) (by decide) q.trip.delivery.stores p v mem
      rw [InterruptFrame.inside] at hit
      omega
    | leave q =>
      rw [q.trip.restore.stores] at mem
      cases mem
  | sysret _ q =>
    rw [q.bus.stores] at mem
    cases mem

theorem returnJournal (h : ReturnStep w e sig i f k a c o) :
    NicExec.SafeJournal (storesAt e (raiseSignal (sig k) a)) := by
  intro p v mem
  have := returnStores h p v mem
  unfold Window
  omega

def ReturnChecked (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (i : Fin 16) (f : Addr) : Check := fun k b c o =>
  ReturnStep w e sig i f k b c o ∧ RunControl b ∧ RunControl c

theorem returnPauseControl {d : PlatformState} {r : StepObs}
    (pause : KernelPause w e sig k a d c o r) : RunControl d := by
  refine ⟨?_,?_⟩
  · intro _
    rw [pause.trip.delivery.rip]
    unfold inText
    decide
  · rw [stepCpu pause.trip.enter (RunNmi.uniform_enter pause.prepared).1]
    exact RunNmi.enter_masked e (raiseSignal (sig k) a)

theorem returnControl (sel : SlotModel.Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (v : ReturnView x f) (mt : Matches x (view b)) :
    Resume.PlanCost e sig (Registry.PC.protect (ReturnChecked w e sig i f)) 1 k b
      (fun _ c => Returned w b i x f c) := by
  have atB : b.cpu.RIP = 0x207159 := mt.pc.trans v.pc
  have skip (a : PlatformState) (m : Matches (view b) (view a)) : Registry.PC.skip a := by
    unfold Registry.PC.skip
    rw [show a.cpu.RIP = 0x207159 from m.pc.trans atB]
    decide
  have atInstruction (a : PlatformState) (ha : Ready w e a)
      (m : Matches (view b) (view a)) : RunControl a := by
    refine ⟨fun _ => ?_,ha.masked⟩
    rw [show a.cpu.RIP = 0x207159 from m.pc.trans atB]
    exact Direct.SysTransition.encoded_sysret.1
  refine Live.single (G := Resume.Eligible sig)
    (I := fun _ a => Ready w e a ∧ KernelState a ∧ Kept b a ∧ DataKept b a ∧
      Matches (view b) (view a) ∧ a.cpu.MXCSR = b.cpu.MXCSR ∧
      Frame (Resume.StableByte w) b.cpu.external a.cpu.external)
    ⟨sel.ready,sel.kernel,.refl _,.refl _,.refl _,rfl,.refl _⟩ ?_ ?_
  · rintro j a _ _ ⟨ha,sa,kept,data,m,mx,fr⟩ blocked
    have raised := ha.raise (sig j)
    have clear : ¬ Resume.Pending (raiseSignal (sig j) a) :=
      fun p => blocked ⟨p,raised.free,raised.run.movss⟩
    have pt : Frame BootPT.area b.cpu.external a.cpu.external :=
      m.mem.mono fun _ hp => Direct.Inputs.tables hp
    have q := sa.returnAt ha clear (sel.system.transfer kept.regs) (ha.image sel.image pt)
      (kept.root.trans sel.root) v (mt.trans m)
    exact ⟨_,_,q.serviced.exactStep,⟨⟨.sysret ha q,atInstruction a ha m,q.control⟩,skip a m⟩,
      SlotModel.returned q ha sa sel.memory data mx sel.off fr (mt.trans m),fun p => p⟩
  · rintro j a _ _ ⟨ha,sa,kept,data,m,mx,fr⟩ go
    have text : inText a.cpu.RIP := by
      rw [show a.cpu.RIP = 0x207159 from m.pc.trans atB]
      exact Direct.SysTransition.encoded_sysret.1
    obtain ⟨d,c,o,r,p⟩ := kernelHandler he ha sa.segments text go
    obtain ⟨keep,res⟩ := Kept.resume ha p.ready p.trip p.mx
    have next := p.kernelDetour.span.fold (fun _ t => t.cpu.MXCSR = b.cpu.MXCSR) mx
      (fun _ _ _ _ eq _ irq => irq.mxcsr.trans eq)
    have handler := returnPauseControl p
    have trip := Registry.PC.detour (P := ReturnChecked w e sig i f) p.trip (skip a m)
      ⟨.pause (.enter p),atInstruction a ha m,handler⟩
      ⟨.pause (.leave p),handler,atInstruction c p.ready (m.trans res)⟩
    exact ⟨_,c,trip,
      ⟨p.ready,p.kernel sa,kept.trans keep,data.trans p.data,m.trans res,next,
        fr.trans p.trip.restore.frame⟩,p.consumes⟩

theorem returnUser (sel : SlotModel.Selected w e i b) (he : EnvValid c6iMetalLayout e)
    (v : ReturnView x f) (mt : Matches x (view b))
    (data : UserAccess.OrdinaryData b.cpu) (mx : FxState.ValidMXCSR b.cpu.MXCSR)
    (prior : UserRun.Prior sig k b)
    (gdt : WordAt b.cpu.external 0x1200018 0x00cf13000000ffff) :
    Resume.PlanCost e sig (Registry.PC.protect (ReturnChecked w e sig i f)) 1 k b
      (fun l c => Returned w b i x f c ∧ UserRun.AtUser w sig l i c) := by
  apply (returnControl (sig := sig) (k := k) sel he v mt).history.weaken
  rintro l c ⟨path,_,out⟩
  have seen := path.fold (UserRun.Prior sig) prior fun _ _ _ _ prev _ step =>
    step.1.1.prior prev
  exact ⟨out,out.ready data,out.conditions sel.ready.world mx seen gdt⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
