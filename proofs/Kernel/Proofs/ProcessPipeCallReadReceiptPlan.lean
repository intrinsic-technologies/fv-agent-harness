import Kernel.Proofs.ProcessPipeCallReadEmpty
import Kernel.Proofs.ProcessPipeCallReadVisit
import Kernel.Proofs.ProcessRingsKeepPhys

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeCall (readFullOrEmpty readSize ReadRangeKeep ReadBytes target Response Bounded)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {a b : PlatformState} {sp ret : Addr} {u : Nat} {i p : Fin 16} {o : Fin 128}

abbrev EmptyReadCheck (C : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (a : PlatformState) (i p : Fin 16) : Check :=
  ReadCheck C (ReadRangeKeep (readSize (view a) i p))
    (target a.cpu.external i a.cpu.GPR[2] (readSize (view a) i p)) w e sig

def EmptyReadPost (w : InitialWorld) (e : PlatformEnv) (a : PlatformState)
    (i p : Fin 16) (sp ret : Addr) : Resume.Post := fun _ c =>
  HighCert.TrapResult (fun _ => False) w e a (fun y =>
    SysRead.Post i sp ret (view a) y ∧ Response i p sp ret (view a) y ∧
    Bounded a.cpu.GPR[1] y.regs[0]) c ∧ Direct.SysTransition.kernelCode c.cpu.CS

abbrev DataReadCheck (C : Prop) (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b : PlatformState) (u : Nat) (a : PlatformState) (i p : Fin 16) (sp ret : Addr) : Check :=
  ReadPhase C (NonRow PhysKeep) w e sig b a i p sp ret u (view a)

def DataReadPost (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (b a : PlatformState) (i p : Fin 16) (sp ret : Addr) : Resume.Post := fun l c =>
  ∃ y, ReadCursor w e sig b a l y c ∧ SysRead.Post i sp ret (view a) y ∧
    SysRead.Piped i p sp ret (SysRead.amount (view a) p) (view a) y ∧
    ReadBytes i p (view a) (SysRead.amount (view a) p) y.ram

theorem readReceiptPlan (he : EnvValid c6iMetalLayout e) (ready : HighCert.Ready w e a)
    (seg : Trap.Segments a) (Ci : C → i ≠ 0)
    (sim : Refinement.Match e sig b) (cov : CoveredPrefix e sig b u)
    (actual : traceWith e sig b u = a)
    (h : SysRead.Caller sp ret (view a)) (st : SysRead.Stack sp)
    (ctx : SysRead.Resident a.cpu.external i)
    (arg : (view a).regs[7] = Transport.proc .pinned i) (hret : ret ≠ 0x202520)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS)
    (used : SysRead.Used i (view a) o) (kind : SysRead.tag a.cpu.external o = 3)
    (obj : (SysRead.object a.cpu.external o).toNat = p.val) :
    (readSize (view a) i p = 0 ∧ ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (EmptyReadCheck C w e sig a i p) n u a (EmptyReadPost w e a i p sp ret)) ∨
    (0 < SysRead.amount (view a) p ∧ ∃ n, 0 < n ∧ Resume.PlanCost e sig
      (DataReadCheck C w e sig b u a i p sp ret) n u a (DataReadPost w e sig b a i p sp ret)) := by
  rcases readFullOrEmpty (view a) i p with empty | ⟨nz,ne,ok⟩
  · exact .inl ⟨empty,readRangePlan he ready seg Ci h st ctx arg hret kc used kind obj⟩
  have cur : ReadCursor w e sig b a u (view a) a :=
    ⟨⟨ready,seg,.refl _,.refl _,.refl _,fun _ h => h,.refl _,.refl _,kc⟩,
      (sim.state cov).symm.trans actual,sim.covered.mp cov⟩
  have avoid : ReadAvoid (NonRow PhysKeep) p :=
    ⟨fun _ hp => hp.1.nmi,fun _ ht => PhysKeep.nonRow_head p (by omega),
      fun _ ht => PhysKeep.nonRow_count p ht⟩
  exact .inr ⟨SysRead.amount_pos nz ne,measuredRead avoid (Trap.handler he) Ci cur h st ctx
    arg used kind obj nz ne ok⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
