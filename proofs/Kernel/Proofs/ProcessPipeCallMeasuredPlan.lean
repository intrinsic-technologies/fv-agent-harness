import Kernel.Proofs.ProcessPipeCallMeasuredCode
import Kernel.Proofs.PlanHistory
import Kernel.Proofs.NicAdminMacTrapXK

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.Direct.PrepCopy
open Kernel.Proofs.Direct.ProcessPipeCall (Measured)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop} {K : Addr → Prop}
  {J : Addr → UInt8 → Prop} {x : View} {j t n : Nat} {m : Ram}
  {b a c start : PlatformState} {p : Fin 16} {o : StepObs}

def MeasuredCheck (C : Prop) (K : Addr → Prop) (J : Addr → UInt8 → Prop)
    (w : InitialWorld) (e : PlatformEnv) (sig : SignalSchedule)
    (p : Fin 16) (n : Nat) (m : Ram) : Check := fun t a c o =>
  ReadCheck C K J w e sig t a c o ∧ Measured p n m t a c o ∧
    Frame (ReadSaved p) a.cpu.external c.cpu.external

theorem MeasuredCheck.retain (hw : valid w)
    (h : CodeCheck (fun _ => False) J w e sig
      (WithRx (Counted C (fun d => K d ∨ ReadSaved p d) e sig (Measured p n m))) t a c o) :
    MeasuredCheck C K J w e sig p n m t a c o := by
  have step := (CodeCheck.control h).1
  obtain ⟨⟨⟨⟨avoid,mx⟩,reads⟩,mark⟩,rx⟩ := CodeCheck.check h
  have fr : StoresAvoid (ReadSaved p) e sig t a :=
    fun d v hit hp => avoid d v hit (.inr hp)
  obtain ⟨_,ret,pre⟩ := RunService.cpu_frame step.replays fr
  refine ⟨⟨⟨h.1.1,⟨⟨fun d v hit hp => avoid d v hit (.inl hp),mx⟩,reads⟩,rx⟩,h.2⟩,
    mark,pre.trans (device_frame_on step.edge ret step.dma (trap_bar step) ?_)⟩
  rintro d (⟨_,slot⟩ | ⟨records,_⟩)
  · exact slot.off_nic hw
  unfold FsRun.Records at records
  unfold NicMemory
  rw [nic_addr hw]
  change ¬ ((0x1600000 ≤ d.toNat ∧ d.toNat < 0x1a00000) ∨
    (0xa8000000 ≤ d.toNat ∧ d.toNat < 0xa8002000))
  omega

theorem measuredPlan (avoid : ReadAvoid K p)
    (handler : Trap.Handler w e sig) (safe : Direct.HighCert.Protects w J)
    (cur : ReadCursor w e sig b start j x a) (ip : x.pc = 0x20264f)
    (reg : x.regs[12] = Pipe.countAddr p) (len : x.regs[3] = bump n)
    (le : n ≤ (Pipe.count x.ram p).toNat) :
    Resume.PlanCost e sig (MeasuredCheck C K J w e sig p n x.ram) 6 j a
      (fun t c => ∃ y, ReadCursor w e sig b start t y c ∧ Pipe.ConsumePost p n x y) := by
  have h := cur.atStore
  have plan := followCodeXK (I := fun _ _ => True) (i := j)
    (measuredCode (C := C) (e := e) (sig := sig) avoid.protect ip reg len le)
    handler h.ready h.seg h.same h.frame safe Direct.HighCert.Policy.none trivial
    (fun pause => ⟨TameKcR.pause pause avoid.protect.nmi,Measured.pause pause⟩) h.code
  refine ((plan.map (Q := MeasuredCheck C K J w e sig p n x.ram)
    fun _ _ _ _ _ step => MeasuredCheck.retain h.ready.world step).history).weaken ?_
  rintro t c ⟨path,_,⟨_,ready,seg,kept,data,caches,backing,y,post,same,frame⟩,code⟩
  obtain ⟨cov,atC,_⟩ := path.traced cur.actual cur.covered
  exact ⟨y,⟨⟨ready,seg,h.kept.trans kept,h.data.trans data,h.caches.trans caches,
    fun q hp => backing q (h.backing q hp),same,frame,code⟩,atC,cov⟩,post⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
