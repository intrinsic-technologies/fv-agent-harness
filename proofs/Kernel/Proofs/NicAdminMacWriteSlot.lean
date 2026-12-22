import Kernel.Proofs.NicAdminMacCopySRead
import Kernel.Proofs.RunServiceRamfsWriteRxCheck
import Kernel.Proofs.NicAdminMacTrapSlot
import Kernel.Proofs.NicAdminMacTrapXK

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec

theorem _root_.Kernel.Proofs.Direct.SlotModel.StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.zero_word_private
    {p : Addr} (x : View) (off : ∀ j, j < 8 → ¬ ServicePage.contains (p + bump j)) :
    SlotOp (SlotModel.HighCert.Form.storeImm p 0x48 (.sib 0 (some 1) 3 .none) 0) x := by
  refine ⟨?_,?_⟩
  · intro m fr g
    change SlotModel.HighCert.Store x.ram (x.ea (.sib 0 (some 1) 3 .none)
      (7+(AddrMode.sib 0 (some 1) 3 .none).tail.length)) p 8 at g
    exact ⟨⟨g.mapping,fun i hi => (fr _ (off i hi)) ▸ g.present i hi⟩,fun _ => rfl⟩
  · intro _ q v mem
    obtain ⟨i,hi,rfl,_⟩ := (BusMemory.entry_iff _ _ _ _).mp mem
    exact off i hi

tames_read SlotModel.RamfsWrite.fileCallsTameX
end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.SysTransition
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Spec.Execution
open Kernel.Spec.Guarantees.Definitions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule} {a : PlatformState}
  {i : Fin 16} {s ret : Addr} {k : Nat} {x : View}

theorem sys_writeS {C : Prop} (hw : valid w) (Ci : C → i ≠ 0)
    (src : DwordCompare.Write.Source w i s ret x) :
    DwordCompare.Write.SplitWrite (HighCert.ATrackS w C PhysKeep (fun _ => False) (HighCopy.PoolLog w))
      w x i s ret :=
    StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.DwordCompare.Write.sys_writeSplitP
      hw Ci src (StackCopyS.Local.Kernel.Proofs.Direct.SlotModel.RamfsWrite.fileCallsTameX hw C src)

variable [Kernel.Proofs.NetworkConfig]

theorem writeTrapPlanSK {C : Prop} (he : EnvValid c6iMetalLayout e) (hw : valid w)
    (Ci : C → i ≠ 0) (src : DwordCompare.Write.Source w i s ret (view a))
    (ready : HighCert.Ready w e a) (seg : Trap.Segments a)
    (kc : Direct.SysTransition.kernelCode a.cpu.CS) :
    ∃ n, 0 < n ∧ Resume.PlanCost e sig (CodeCheck (fun _ => False) (HighCopy.PoolLog w) w e sig
        (WithRx (WithRows (TameKcS C (NonRow PhysKeep) (fun _ => False) (HighCopy.PoolLog w) w e sig) w e sig k a))) n k a (fun _ c =>
      HighCert.TrapResult (fun _ => False) w e a (DwordCompare.Write.RawPost w (view a) i s ret) c ∧
        Direct.SysTransition.kernelCode c.cpu.CS) := by
  obtain ⟨n,pos,t⟩ := assembleWriteS (e := e) (sig := sig) src PhysKeep.writeAvoid
    (sys_writeS (C := C) hw Ci src)
  refine ⟨n,pos,Resume.PlanCost.map ((followCodeXK (i := k) t (Trap.handler he)
    ready seg (.refl _) (.refl _) (HighCopy.PoolLog.protects hw) Direct.HighCert.Policy.none trivial
    (fun p => .inl (TameKcS.pause p (fun _ hp => PhysKeep.nmi hp))) kc).weaken
      fun h => ⟨h.1.2,h.2⟩) ?_⟩
  intro _ _ _ _ _ h
  exact ⟨⟨h.1.1,⟨WriteSlots.rows hw (fun _ hp => hp.phys) h.1.1.1 h.1.2.1,h.1.2.2⟩⟩,h.2⟩

end Kernel.Proofs.Direct.SlotModel.SysTransition
