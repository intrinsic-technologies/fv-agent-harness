import Kernel.Proofs.PipeRetrySuspendEdge
import Kernel.Proofs.PipeRetrySuspendPlan
import Kernel.Proofs.ProcessPipeCallPark
import Kernel.Proofs.ProcessSwitchAdvance

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.ProcessSwitch
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions Kernel.Spec.PageTable
open Kernel.Proofs.KernelObjects.Dispatch (kBlock)
open RunGuardCold (ParkHandler ParkReturn StrongParkTick mxcsrSpan)
open RunGuardCold.Fresh.VisitRead (BodyCode)
open SlotModel.SysTransition
open SlotModel.Schedule (roundSlot)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b z a : PlatformState} {u : Option (Fin 16)} {ret ip x : Addr}
  {idle flag : Bool} {first n k t i j m len : Nat} {Q : Resume.Post}

theorem Suspended.pairedRead {slot : Fin 16}
    (base : PlatformState) (hw : valid w) (hm : restricted w a.cpu.external)
    (active : ∀ v : Fin 16, c6iMetalLayout.activeSlotOfCR3 a.cpu.CR3 = some v → v = 0)
    (path : Resume.PlanCost e sig (BodyCode (slot ≠ 0) (NonRow PhysKeep)
      (ProcessPipeCall.target a.cpu.external slot a.cpu.GPR[2] len) w e sig) m t a Q) :
    Resume.PlanCost e sig (fun l c y o => BodyCode (slot ≠ 0) (NonRow PhysKeep)
      (ProcessPipeCall.target a.cpu.external slot a.cpu.GPR[2] len) w e sig l c y o ∧
      StrongParkTick w e sig base l c y o) m t a Q := by
  have carry := SlotModel.SysTransition.costCarry (X := fun v y _ _ => ReadsAt e sig v y)
    (H := fun _ y => y.cpu.CR3 = a.cpu.CR3) path rfl (by
      intro v y c obs _ hit root
      refine ⟨?_,(CodeCheck.control hit).1.kept.root.trans root⟩
      exact reads_service fun p act => active p (by
        rw [(SlotModel.Kept.raise y (sig v)).root,root] at act
        exact act))
  have pair := PipeEffects.pairedRows (J := ProcessPipeCall.target a.cpu.external
      slot a.cpu.GPR[2] len) base carry
    (fun hit => ⟨⟨CodeCheck.control hit.1,
      ⟨fun q v mem hp => (CodeCheck.check hit.1).1.1.1.1 q v mem (NonRow.phys hp),
        (CodeCheck.check hit.1).1.1.1.2⟩,
      fun _ => hit.2⟩,CodeCheck.skip hit.1⟩) hm hw
    (by
      rintro p v ⟨_,_,hit⟩
      exact slotStores_dma (i := slot) p v ⟨rfl,userByteAddress_in_slot hit⟩)
    (by
      rintro p v ⟨_,_,hit⟩
      exact slotStores_nic (i := slot) hw p v ⟨rfl,userByteAddress_in_slot hit⟩)
  exact (pair.map fun _ _ _ _ _ hit => ⟨hit.1.1,hit.2⟩).weaken fun result => result.1.2.2.1

theorem Suspended.returnOfExclusion
    (h : ParkHandler w e sig b u ret idle first n flag k z t a)
    (eq : roundSlot first n = 0)
    (number : procWord (roundSlot first n) z.cpu.external 14 = (traceWith e sig b i).cpu.GPR[0])
    (miss : ProcessView.nr (traceWith e sig b) i = 0 → ∀ len,
      UserState.Tree a.cpu.external (roundSlot first n) → len ≤ SlotModel.SysRead.count (view a) →
      ∀ value, ¬ ProcessPipeCall.target a.cpu.external (roundSlot first n) a.cpu.GPR[2] len x value)
    (num : ProcessView.nr (traceWith e sig b) i ∈ [0,1])
    (tj : t ≤ j) (cov : CoveredPrefix e sig b (j+1))
    (reg : (c6iMetalLayout.slotRange 0).contains x)
    (diff : PhysicalMemory.read (traceWith e sig b (j+1)).cpu.external x ≠
      PhysicalMemory.read (traceWith e sig b j).cpu.external x) :
    ∃ cost r y, 0 < cost ∧ t+cost ≤ r ∧ r ≤ j ∧
      ParkReturn w e sig b u ret idle flag (procWord (roundSlot first n) z.cpu.external 14)
        t a cost r y ∧
      ((view y).regs[0] = kBlock → Frame (UserState.Reads 0) a.cpu.external y.cpu.external) := by
  have hw := h.facts.boot.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at num
  rcases num with read | write
  · have nr : procWord (roundSlot first n) z.cpu.external 14 = 0 :=
      number.trans (BitVec.eq_of_toNat_eq read)
    obtain ⟨ready,call,stk,ctx,fs,arg⟩ := SlotModel.SysTransition.ParkHandler.readEntry h nr
    obtain ⟨len,le,m,pos,path⟩ := suspendedReadPlan (sig := sig) (j := t)
      h.facts.boot.2.1 ready h.facts.segments call stk ctx fs arg (by decide) (parkCode h.facts) eq
    have off := miss read len ctx.tree le
    obtain ⟨r,y,elapsed,upper,span,_,res,kc⟩ := Suspended.beforeChange
      (Suspended.pairedRead b hw h.facts.available
        (SlotModel.SysTransition.ParkHandler.serviceRoot h eq) path) h.facts.actual tj cov diff
      (fun hit => Suspended.store hw reg off (CodeCheck.control hit.1).1)
    have secure := span.map fun _ _ _ _ _ hit => (CodeCheck.control hit.1).1
    have mx := mxcsrSpan span fun hit => (CodeCheck.check hit.1).1.1.1.2
    have st := retrySp_cases idle
    have low := readLowFrame st res
    have high := readHighFrame st res
    exact ⟨m,r,y,pos,elapsed,upper,ParkReturn.ofEffects h.facts
      (span.map fun _ _ _ _ _ hit => hit.2.1) elapsed
      (readRetryReturn st h.facts.back res) (SlotModel.HighCert.TrapSecure.priorBlock secure h.facts.prior)
      mx (fun v _ => readPreserved low high v) (fun v => .inl (readState low v))
      (readEffects h.facts st secure res)
      (readOrigin h.facts res kc fun p hp => high p (area_high hp)),
      fun block => ProcessPipeCall.readBlocked hw stk res block 0⟩
  have nr : procWord (roundSlot first n) z.cpu.external 14 = 1 :=
    number.trans (BitVec.eq_of_toNat_eq write)
  obtain ⟨cost,pos,path⟩ := writeParkFrames h nr
  obtain ⟨r,y,elapsed,upper,_,_,back,_,_,frame,_⟩ := Suspended.beforeChange path h.facts.actual tj
    cov diff (fun hit => Suspended.store hw reg (Suspended.pool w reg) (CodeCheck.control hit.1.1).1)
  rw [nr]
  exact ⟨cost,r,y,pos,elapsed,upper,back,by rw [eq] at frame; exact frame.blocked⟩

end Kernel.Proofs.Direct.ProcessSwitch
