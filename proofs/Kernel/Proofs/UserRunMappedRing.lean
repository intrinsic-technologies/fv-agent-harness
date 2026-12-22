import Kernel.Proofs.UserRunAssembly
import Kernel.Proofs.UserRunMapped
import Kernel.Proofs.UserRunLocal

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.Assembly
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.World Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {k : Nat} {b c : PlatformState} {i : Fin 16} {P : Invariant}

theorem User.mappedStep (src : User w e sig b k c i)
    (p : Resume.Boundary (RunPrefix P) w e sig b k c)
    (bytes : userMappedByte c.cpu.external c.cpu.RIP.toNat 0xb8 i ∨
      (userMappedByte c.cpu.external c.cpu.RIP.toNat 0x0f i ∧
        userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 1#64).toNat 5 i)) :
    UserRun.Step w e sig b k c i := by
  let a := raiseSignal (sig k) c
  letI : Bindings := bindAt e a
  let s := UserRun.fetchInput (input e a)
  apply src.cpu.step p
  intro _
  have fields := (raised_fields (sig k) c).2.2.2.2
  have selected : userMappedByte a.cpu.external a.cpu.RIP.toNat 0xb8 i ∨
      (userMappedByte a.cpu.external a.cpu.RIP.toNat 0x0f i ∧
        userMappedByte a.cpu.external (BitVec.add a.cpu.RIP 1#64).toNat 5 i) := by
    rw [fields.1,fields.2.1]
    exact bytes
  have d := (src.cpu.inputs (e := e) p.boot.2.1).1
  rcases selected with mov | ⟨lo,hi⟩
  · have read := UserAccess.fetch8_mapped d.hardware d.code (ip := s.RIP) (.inl rfl) mov
    have first := read 0
    rw [afterFetches_zero] at first
    exact (d.movOpcode first (read 1)).movWideImm d (by decide)
  · exact ((d.mappedCall lo hi).syscall d.ready d.hardware.machine d.syscall).path

theorem localRingCases (p : RunSecurity.At ExecutionInvariant w e sig b k c) (user : c.cpu.CPL = 3)
    (active : c6iMetalLayout.activeSlotOfCR3 c.cpu.CR3 = some i) :
    let y := traceWith e sig b (k+1)
    let o := obsWith e sig b k
    (RunSecurity.RingContract w e sig b k c i awsInterruptProfile ∧
      UserRun.Checked w e sig b k c i ∧
      (UserGap e (raiseSignal (sig k) c) ∨
        (UserRun.Transition w e sig b k c i y o ∧ UserRun.UserEdge w e sig b i k c y o))) ∨
    (UserRun.Remaining i e (raiseSignal (sig k) c) ∧
      ¬ userMappedByte c.cpu.external c.cpu.RIP.toNat 0xb8 i ∧
      ¬ (userMappedByte c.cpu.external c.cpu.RIP.toNat 0x0f i ∧
         userMappedByte c.cpu.external (BitVec.add c.cpu.RIP 1#64).toNat 5 i)) := by
  intro y o
  have src := userSlot p user active
  have now := src.cpu.sinceBoot p.boot p.inv.1
  by_cases step : UserRun.Step w e sig b k c i
  · refine .inl ⟨step.checked.localRing p.boot src.system.device.boundary,step.checked,?_⟩
    rcases step.outcome with gap | ⟨_,_,tr⟩
    · exact .inl gap
    obtain ⟨_,next,obs⟩ := tr.edge.actual p.state p.covered
    unfold y o
    rw [next,obs]
    exact .inr ⟨tr,tr.userEdge now step.checked src.system.device.boundary⟩
  exact .inr ⟨(src.cpu.stepCases now src.system.tables).resolve_left step,
    fun mov => step (src.mappedStep now (.inl mov)),
    fun call => step (src.mappedStep now (.inr call))⟩

end Kernel.Proofs.Direct.Assembly
