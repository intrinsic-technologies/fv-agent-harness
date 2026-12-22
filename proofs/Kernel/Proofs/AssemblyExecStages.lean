import Kernel.Proofs.AssemblyExecInput
import Kernel.Proofs.FamilyExecSlotStable

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.SlotModel.SysTransition (WithRx)
open Kernel.Proofs.Direct.SlotModel.StackCopy (PhysKeep)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}

theorem segStageS {n j : Nat} {z : View} {a : PlatformState} {i : Fin 16} {Q : View → Prop}
    (he : EnvValid c6iMetalLayout e) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (proof : SysTransition.Driver.Framed.Safe.Proof n z Q)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external) :
    Resume.PlanCost e sig (ExecTickS w e sig) n j a (fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ y, Q y ∧ Direct.Matches y (view c) ∧ Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  refine ((SysTransition.Driver.Framed.followStable (k := j) (sig := sig) he sel back proof mt
    stable).history.map (Q := ExecTickS w e sig) fun _ _ _ _ _ hit => Or.inl hit).weaken ?_
  rintro l c ⟨path,_,sel',_,_,_,y,hy,my,sy⟩
  exact ⟨sel',SysTransition.History.Step.dmaBacked (SysTransition.Driver.Framed.Step.path path) back,y,hy,my,sy⟩

theorem ptrStageOfS {n j : Nat} {z : View} {a : PlatformState} {i : Fin 16} {va ret : Addr}
    {Q : View → Prop} (hw : valid w) (he : EnvValid c6iMetalLayout e)
    (handler : KernelHandler w e sig) (slot : i ≠ 0) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (proof : SysTransition.Driver.Framed.Safe.Proof n z Q)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external)
    (facts : ∀ x, Q x → ProcessRun.ExecPre.PtrCall i va ret x) :
    ∃ n', Resume.PlanCost e sig (ExecTickS w e sig) n' j a (fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ x y, Q x ∧ Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y ∧
        Direct.HighCert.Matches (fun _ => False) y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have p1 := (SysTransition.Driver.Framed.followStable (k := j) (sig := sig) he sel back proof mt
    stable).history
  obtain ⟨n2,q⟩ := RunGuardCold.Cost.bindVariable (S := fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ x y, Q x ∧ Direct.UserCopy.Bulk.Result false i va 0x123fec0 8 0x123fe50 ret x y ∧
        Direct.HighCert.Matches (fun _ => False) y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external)
    (p1.map (Q := ExecTickS w e sig) fun _ _ _ _ _ hit => Or.inl hit) (by
      rintro l c ⟨path1,_,sel1,ready1,keep1,data1,x,hx,mx,sx⟩
      obtain ⟨n,run⟩ := execPtrPlanS hw (facts x hx)
      have plan := (run (C := True) (D := fun _ => False) (J := fun _ _ => False)
        (I := fun _ _ => True) (j := l) (b := c) (fun _ => slot)
        (UserCopy.Bulk.Low.protects hw (fun _ _ f => f.elim)) handler ready1 sel1.kernel
        (SysTransition.History.stableMatch sel1.ready.world mx sx) sx Direct.HighCert.Policy.none
        trivial).history
      refine ⟨n,(plan.map (Q := ExecTickS w e sig) fun _ _ _ _ _ hit =>
        Or.inr (Or.inl hit)).weaken ?_⟩
      rintro l2 c2 ⟨path2,_,_,out⟩
      have sel2 := out.selectedCopy (path2.map fun _ _ _ _ _ h => ExecPtrTickS.old h) sel1 sx (fun y r => ProcessRun.ExecPre.ptrBootFrame r)
      obtain ⟨ready2,_,_,_,y,r,my,sy⟩ := out
      exact ⟨sel2,ready2.aperture,x,y,hx,r,my,sy⟩)
  exact ⟨_,q⟩

theorem strStageOfS {n j : Nat} {z : View} {a : PlatformState} {i : Fin 16} {ret L : Addr}
    {Q : View → Prop} (he : EnvValid c6iMetalLayout e)
    (handler : KernelHandler w e sig) (slot : i ≠ 0) (sel : SlotModel.Selected w e i a)
    (back : FlowCert.DmaBacked a.cpu.external) (proof : SysTransition.Driver.Framed.Safe.Proof n z Q)
    (mt : Direct.Matches z (view a)) (stable : Frame (Resume.StableByte w) z.ram a.cpu.external)
    (len : L.toNat ≤ 0x1000)
    (facts : ∀ x, Q x → UserCopy.Str.Caller i 0x123fe60 ret x ∧ x.regs[6] = L + 0x210b20 ∧
      x.regs[1] = 0x1000 - L) :
    ∃ n', Resume.PlanCost e sig (ExecTickS w e sig) n' j a (fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ x y, Q x ∧ Direct.UserCopy.Str.Post i 0x123fe60 ret x y ∧
        Direct.HighCert.Matches (fun _ => False) y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external) := by
  have p1 := (SysTransition.Driver.Framed.followStable (k := j) (sig := sig) he sel back proof mt
    stable).history
  obtain ⟨n2,q⟩ := RunGuardCold.Cost.bindVariable (S := fun _ c =>
      SlotModel.Selected w e i c ∧ FlowCert.DmaBacked c.cpu.external ∧
      ∃ x y, Q x ∧ Direct.UserCopy.Str.Post i 0x123fe60 ret x y ∧
        Direct.HighCert.Matches (fun _ => False) y (view c) ∧
        Frame (Resume.StableByte w) y.ram c.cpu.external)
    (p1.map (Q := ExecTickS w e sig) fun _ _ _ _ _ hit => Or.inl hit) (by
      rintro l c ⟨path1,_,sel1,ready1,keep1,data1,x,hx,mx,sx⟩
      obtain ⟨cx,dst,room⟩ := facts x hx
      obtain ⟨n,_,plan0⟩ := ProcessRun.ExecPre.strPlanS (k := l) handler ready1 sel1.kernel
        (SysTransition.History.stableMatch sel1.ready.world mx sx) sx cx slot dst room len
      refine ⟨n,(plan0.history.map (Q := ExecTickS w e sig) fun _ _ _ _ _ hit =>
        Or.inr (Or.inr (Or.inl hit))).weaken ?_⟩
      rintro l2 c2 ⟨path2,_,out⟩
      have sel2 := out.selectedCopy (path2.map (Q := FsRun.Resolve.CopyTickX w e sig) fun _ _ _ _ _ h => h.1) sel1 sx
        (fun y post => ProcessRun.ExecPre.strBootFrame post dst room len)
      obtain ⟨ready2,_,_,_,y,post,my,sy⟩ := out
      exact ⟨sel2,ready2.aperture,x,y,hx,post,my,sy⟩)
  exact ⟨_,q⟩

end Kernel.Proofs.Direct.SlotModel.HighCert
