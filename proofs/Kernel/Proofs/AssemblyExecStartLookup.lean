import Kernel.Proofs.AssemblyExecStart
import Kernel.Proofs.FamilyFilesResolveEntry
import Kernel.Proofs.RunGuardFreshTick
import Kernel.Proofs.AssemblyExecLookupSaved

variable [Kernel.Proofs.NetworkConfig]

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Spec.Guarantees.Definitions
open Kernel.Proofs.Direct.ProcessRun
open Kernel.Proofs.Direct.FsRun (Records TableBytes RuntimeTables)
open Kernel.Proofs.KernelObjects.Ramfs
open Assembly.Slice (ExecClosed)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b a c : PlatformState} {j k n : Nat} {i : Fin 16} {ip : Addr} {u z : View}

theorem routeOutside (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (route : ExecRoute i (view a) u) :
    Frame (fun p => Inputs p ∧ SysTransition.OutsideCall i p)
      (traceWith e sig b j).cpu.external u.ram := by
  obtain ⟨y,f,_,mem⟩ := route.fresh
  rw [mem]
  exact (ent.frame.mono fun _ h => h.1).trans (f.afterPush.frame.mono fun _ h => h.2)

omit [Kernel.Proofs.NetworkConfig] in
theorem setupRecords (start : AtResolveUser u.regs u.ram z) (mt : Direct.Matches z (view c)) :
    Frame Records u.ram (view c).ram := by
  have fr := mt.mem
  rw [start.ram] at fr
  refine Frame.trans ((execStack_frame u.regs u.ram).mono ?_)
    (Frame.trans ((resolveStores u.regs u.ram).mono ?_) (fr.mono fun _ hp => hp.input))
  all_goals intro p hp; unfold Records at hp; unfold Window; omega

theorem lookupInputs
    (src : Assembly.Slice.LaterUser w e sig b j (traceWith e sig b j) i)
    (ent : SysTransition.AtDispatchEntry w e sig b j i ip k a)
    (cap : ¬ ExecClosed i (traceWith e sig b) j)
    (route : ExecRoute i (view a) u) (start : AtResolveUser u.regs u.ram z)
    (mt : Direct.Matches z (view c)) (sel : Selected w e i c) :
    CallMem i (view c).ram ∧ i ≠ 0 ∧ (FsRun.Resolve.cwd (view c).ram i).toNat < 256 ∧
    (∀ p, p < 256 → (inoParent (view c).ram p).toNat < 256) ∧ inoMode u.ram 2 = 0x8100 := by
  have f := routeOutside ent route
  have r := setupRecords start mt
  have tabs : Frame TableBytes (traceWith e sig b j).cpu.external u.ram :=
    f.mono fun _ hp => ⟨hp.records.input,SlotModel.FsRecovery.SysClose.tables_outside hp i⟩
  have inv : RuntimeTables w u.ram := by
    apply src.resources.tables.fields tabs
    intro p lo hi _
    have recd : Records p := ⟨by omega,by omega⟩
    rw [← r p recd]
    exact sel.ready.present p recd.input
  have live : Transport.live lm (traceWith e sig b j) i := .inl src.user.runnable
  refine ⟨⟨src.resources.io.data.frame ?_,sel.image.slots i,sel.memory.slots i⟩,?_,?_,
    (inv.frame r).boot.fs.parent,inv.boot.key.key_mode⟩
  · apply Frame.trans (f.mono ?_) (r.mono ?_)
    · intro p hp
      unfold Direct.UserMap.layoutArea Window at hp
      refine ⟨Records.input ⟨by omega,by omega⟩,?_⟩
      unfold SysTransition.OutsideCall Kernel.Proofs.Direct.Schedule.OutsideTF Window
      rw [Kernel.Proofs.Direct.Schedule.procTF_nat]
      omega
    · intro p hp
      unfold Direct.UserMap.layoutArea Window at hp
      exact ⟨by omega,by omega⟩
  · intro zero
    exact cap (src.user.system.roles.restricted live (by rw [zero]; decide) (by rw [zero]; decide)).1
  · have inside : Inside Records (fieldAddr i 724) 4 := by
      unfold Inside
      rw [field_nat i (by decide)]
      exact ⟨by omega,by omega,fun _ _ _ => by unfold Records; omega⟩
    have outside := SlotModel.ProcessRun.call_outside_field i (off := 724) (by decide) (by decide)
    change (memLoad (view c).ram (fieldAddr i 724) 32).toNat < 256
    have both : Inside (fun p => Inputs p ∧ SysTransition.OutsideCall i p) (fieldAddr i 724) 4 :=
      ⟨inside.1,inside.2.1,fun p lo hi => ⟨(inside.2.2 p lo hi).input,outside.2.2 p lo hi⟩⟩
    rw [r.load (n := 32) inside,f.load (n := 32) both]
    exact src.resources.cwd i live

end Kernel.Proofs.Direct.SlotModel.ProcessRun.ExecPre
