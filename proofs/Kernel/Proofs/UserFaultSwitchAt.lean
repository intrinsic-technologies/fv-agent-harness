import Kernel.Proofs.AssemblyRoot
import Kernel.Proofs.UserFaultCleanupTicks

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.FaultDispatch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.Schedule (TrapSwitchReturn)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {k l j : Nat}
  {base b c x y : PlatformState} {s : Fin 16} {a : Addr} {z : View} {o : StepObs}
  {T : Invariant}

structure AtSwitch (w : InitialWorld) (e : PlatformEnv) (s : Fin 16) (a : Addr)
    (b c : PlatformState) : Prop where
  selected : Trap.Selected w e s c
  data : DataKept b c
  caches : Trap.Caches b c
  call : ∃ z, ExitCall (view b) a 0x2074ec 0x200fed c6iMetalLayout.kernelPml4 z ∧
    Matches z (view c)

theorem switchStart (he : EnvValid c6iMetalLayout e) (sel : Trap.Selected w e s b)
    (pc : b.cpu.RIP = 0x200fe1) (sp : b.cpu.GPR[4] = a) (ha : ExitStack a)
    (root : WordAt b.cpu.external 0x20d010 0x1a00000) :
    Resume.PlanCost e sig (Assembly.Tick w e sig base) 2 k b
      (fun l c => Span e sig (CleanupStep w e sig) k b l c ∧ AtSwitch w e s a b c) := by
  have cert := exit_root (x := view b) pc sp ha root
  have plan := followSelected (k := k) (sig := sig) sel he (.ofSlot cert) (.refl _)
    fun _ h => h.tables ha
  apply trapTicks
  apply plan.weaken
  rintro _ c ⟨after,_,data,cache,z,call,mt⟩
  exact ⟨after,data,cache,z,call,mt.ordinary⟩

namespace AtSwitch
variable (h : AtSwitch w e s a b c) (ha : ExitStack a)
include h ha

theorem finish {f : PlatformState} (he : EnvValid c6iMetalLayout e)
    (sw : TrapSwitchReturn w e none c 0x200fed f) :
    Resume.PlanCost e sig (ControlledCleanup w e sig) 1 j f
      (fun _ d => KernelExit w e s a b d) := by
  obtain ⟨_,call,mt⟩ := h.call
  have state := (ExitMachine.selected h.selected).switch sw
  apply (clearControlled (k := j) (sig := sig) he state sw.pc sw.selected).weaken
  intro _ d clear
  have ptr : c.cpu.GPR[4] = (a-8 : Addr) := (congrArg (·[4]) mt.regs).trans call.sp
  have first := ExitEffect.call call mt ha h.data h.caches s
  have keep : ∀ {m n : Ram}, Frame Direct.Inputs m n → Frame BootPT.area m n :=
    fun fr => fr.mono fun _ hp => Direct.Inputs.tables hp
  have tables := (((call.tables ha).trans (keep mt.mem)).trans (keep sw.frame)).trans
    ((clear_tables _).trans (keep clear.frame))
  refine ⟨clear.machine,clear.pc,clear.root,?_,
    (first.trans (.switch sw s a)).trans (clear.effect s a),tables,clear.slot,?_,?_⟩
  · rw [clear.regs,sw.sp,ptr,BitVec.sub_add_cancel]
  · apply clear_same call mt sw clear (fpuOwner.mono fun _ hp => Workspace.input hp) _ (by decide)
    have := ha.lo
    have := ha.hi
    have := ha.word
    unfold Separate
    simp only [BitVec.reduceToNat]
    omega
  · have input : Inside Direct.Inputs (Direct.UserMap.countAddr s) 8 :=
      (Direct.UserMap.count_workspace s).mono fun _ hp => .inl hp
    apply clear_same call mt sw clear input
    all_goals
      have := ha.lo
      have := ha.hi
      have := ha.word
      have := Direct.UserMap.count_nat s
      unfold Separate
      try simp only [BitVec.reduceToNat]
      omega

end AtSwitch

end Kernel.Proofs.Direct.SlotModel.FaultDispatch
