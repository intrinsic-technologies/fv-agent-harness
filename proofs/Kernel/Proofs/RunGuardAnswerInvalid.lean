import Kernel.Proofs.RunGuardAnswerRestore

namespace Kernel.Proofs.Direct.RunGuardCold.AnswerRestore
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution Kernel.Spec.Guarantees.Definitions
open BootLayout (ExitBytes Region)
open SlotModel (KernelChecked)
open SlotModel.SysTransition (AtBadExit)
open SlotModel.FaultDispatch (Resources)
open ProcessRun (fieldAddr)
open scoped X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 320000
set_option pp.structureInstances false

variable {w : InitialWorld} {e : PlatformEnv} {sig : SignalSchedule}
  {b x y : PlatformState} {k l : Nat} {i : Fin 16} {ret : Addr} {z : View}

theorem exitResources (rt : FsRun.RuntimeTables w x.cpu.external)
    (layout : UserMap.LayoutWords x.cpu.external) (root : WordAt x.cpu.external 0x20d010 0x1a00000)
    (cwd : (memLoad x.cpu.external (fieldAddr i 724) 32).toNat < 256)
    (bad : AtBadExit i ret (view x) z) (mt : Matches z (view y)) (pr : Present y.cpu.external) :
    Resources i y.cpu.external := by
  have fr := rejectFrame bad mt
  have dirs : Frame ExitBytes x.cpu.external y.cpu.external :=
    fr.mono fun _ hp => ⟨hp.records,hp.restore i⟩
  have files : Frame FsRun.TableBytes x.cpu.external y.cpu.external :=
    fr.mono fun _ hp => ⟨hp.records,hp.restore i⟩
  have tables := rt.of_present files pr
  have keep : Frame Region x.cpu.external y.cpu.external := dirs.mono fun _ hp => .inl hp
  have data := layout.frame (keep.mono (Q := UserMap.layoutArea) (by
    intro p hp
    unfold UserMap.layoutArea Window at hp
    unfold Region Window
    omega))
  refine ⟨data,⟨root.frame keep ?_,data.slot⟩,by rw [BootLayout.cwd dirs]; exact cwd,
    tables.files,tables.balanced,tables.ends,tables.boot.fs⟩
  intro u hu
  unfold Region Window
  rw [addr_sum _ _ (by simp only [BitVec.reduceToNat]; omega)]
  simp only [BitVec.reduceToNat]
  omega

variable [Kernel.Proofs.NetworkConfig]

theorem rejected (p : AnswerRestore w e sig b i ret k x)
    (rt : FsRun.RuntimeTables w x.cpu.external)
    (layout : UserMap.LayoutWords x.cpu.external) (root : WordAt x.cpu.external 0x20d010 0x1a00000)
    (cwd : (memLoad x.cpu.external (fieldAddr i 724) 32).toNat < 256)
    (history : Span e sig (KernelChecked w e sig) k x l y) (len : k+150 ≤ l)
    (sel : SlotModel.Selected w e i y) (kept : SlotModel.Kept x y) (data : SlotModel.DataKept x y)
    (bad : AtBadExit i ret (view x) z) (mt : Matches z (view y)) :
    RejectedExit w e sig b i ret k x l y := by
  obtain ⟨cov,atX,_⟩ := p.edges.traced (b₀ := b) rfl covered_zero
  obtain ⟨covered,atY,_⟩ := history.traced atX cov
  exact ⟨history,len,sel,kept,data,⟨z,bad,mt⟩,bad.start p.owner.current mt,
    (rejectRoot bad mt).trans p.peers.active.root,exitResources rt layout root cwd bad mt sel.ready.present,
    p.registered.kernel p.boot history,covered,atY⟩

end Kernel.Proofs.Direct.RunGuardCold.AnswerRestore
