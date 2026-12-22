import Kernel.Proofs.ProcessPipeCallWritePhase
import Kernel.Proofs.ProcessPipeCallWriteTrap

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Proofs.Direct.ProcessPipeCall (WriteResponse)
open DwordCompare.Write hiding stageP
open StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write (stageP)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {C : Prop}
  {x : View} {a : PlatformState} {sp ret v : Addr} {n j : Nat} {i p : Fin 16}

def ReceiptPost (x : View) (i p : Fin 16) (sp ret : Addr) (y : View) : Prop :=
  LowReturn x i sp ret y ∧ WriteResponse x i p sp ret y

private theorem fullReceipt (src : Source w i sp ret x)
    (t : HighCert.ATrackX w C PhysKeep (fun _ => False) (HighCopy.PoolLog w) n x
      (ReceiptPost x i p sp ret)) :
    ∃ cost, 0 < cost ∧ TrapCodeX (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WritePhase C e sig x i sp ret) cost x (ReceiptPost x i p sp ret) :=
  ⟨n,DwordCompare.Write.ATrackTP.pos (HighCert.ATrackX.toP t) (fun out => RawPost.not_entry src (.inl out.1)),
    (ATrackX.trapCodeX t).mono fun h => .inl h⟩

private theorem quickReceipt (src : Source w i sp ret x)
    (val : v = ebadf ∨ v = epipe ∨ v = 0 ∨ v = block)
    (c : StackCopy.SCertX n x (Quick x (sp+80) ret v))
    (ans : ∀ y : View, y.regs[0] = v → WriteResponse x i p sp ret y) :
    ∃ cost, 0 < cost ∧ TrapCodeX (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WritePhase C e sig x i sp ret) cost x (ReceiptPost x i p sp ret) :=
  fullReceipt src ((HighCert.ATrackX.ofStack c phys_kstack).weaken fun y q =>
    ⟨.stop v val q,ans y q.ax⟩)

theorem writeReceiptCode (hw : valid w) (Ci : C → i ≠ 0)
    (src : Source w i sp ret x) (path : PipePath i (sp+80) ret x p) :
    ∃ cost, 0 < cost ∧ TrapCodeX (fun _ => False) (HighCopy.PoolLog w) w e sig
      (WritePhase C e sig x i sp ret) cost x (ReceiptPost x i p sp ret) := by
  by_cases no : readers x.ram p = 0
  · exact quickReceipt src (.inr (.inl rfl))
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.noReaders
        path no) fun _ eq => .broken no eq
  by_cases zero : x.regs[1] = 0
  · exact quickReceipt src (.inr (.inr (.inl rfl)))
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.zero
        path no zero) fun _ eq => .zero zero eq
  by_cases room : fits x p
  · rcases stageP (C := C) hw Ci src.toInput
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.transfer
        path no zero room) with ⟨bad,m,run⟩ | ⟨ok,m,run⟩
    · exact fullReceipt src (run.weaken fun _ q => ⟨.fail bad q,.denied bad q.out.ax⟩)
    refine ⟨m+((6+(7*count x.regs[1]+3))+4),by omega,
      TrapCodeX.bind ((ATrackX.trapCodeX run).mono fun h => .inl h) ?_⟩
    intro y staged
    have enough : (PrepCopy.Pipe.count y.ram p).toNat + count x.regs[1] ≤ 4096 := by
      unfold fits at room
      rw [pipeCountEq] at room
      rw [(staged.header src.area p).2]
      exact room
    have pos := countPos zero
    have code := PrepCopy.Pipe.writeRowsCode (w := w) (C := C) (D := fun _ => False)
      (J := HighCopy.PoolLog w) (e := e) (sig := sig) (PhysKeep.writeAvoid p)
      pos (by omega) staged.pc staged.bx staged.ptr
    refine TrapCodeX.bind ((WriteCode.asX code).mono
      fun h => .inr ⟨h.1.1,p,path,y,staged,enough,h.2⟩) ?_
    intro z done
    have tail := StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.Staged.pipeReturn
      staged src.toInput room done
    exact (ATrackX.trapCodeX ((HighCert.ATrackX.ofStack tail phys_kstack).weaken fun _ q =>
      ⟨.pipe p path no pos room ok q,.pushed pos q⟩)).mono fun h => .inl h
  exact quickReceipt src (.inr (.inr (.inr rfl)))
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.PipePath.blocked
      path no zero room) fun _ eq => .blocked room eq

theorem writeReceiptPlan (he : EnvValid c6iMetalLayout e) (hw : valid w) (Ci : C → i ≠ 0)
    (src : Source w i sp ret (view a)) (path : PipePath i (sp+80) ret (view a) p)
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (WriteVisit C w e sig (view a) i sp ret) n j a
      (fun _ c => HighCert.TrapResult (fun _ => False) w e a (ReceiptPost (view a) i p sp ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := writeReceiptCode (e := e) (sig := sig) hw Ci src path
  exact ⟨n,pos,(followCodeXK (i := j) t (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun irq => .inl (TameKcR.pause irq fun _ hp => hp.nmi)) kc).weaken
      fun h => ⟨h.1.2,h.2⟩⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
