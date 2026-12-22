import Kernel.Proofs.SysTransitionReadBodyRxSource
import Kernel.Proofs.NicAdminMacTrapXK

namespace Kernel.Proofs.Direct.SlotModel.SysRead.Secure
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
open Kernel.Proofs.Direct.SlotModel.SysTransition (phys_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000

variable {w : InitialWorld} {C : Prop} {s ret : Addr} {i : Fin 16} {x : View}
  {d : Fin 32} {j : Fin 128}

private theorem ordinaryPost {n : Nat} (proof : TrackC w C i n x (ReadEffect i s ret x)) :
    TrackC w C i n x (Post i s ret x) :=
  (HighCert.ATrackC.keep proof).weaken fun _ r => ⟨r.1.back,r.1,r.2⟩

private theorem otherDescriptor (hw : valid w) (Ci : C → i ≠ 0)
    (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i) (fs : Files w x.ram)
    (arg : x.regs[7] = proc .pinned i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr .pinned i d) 16).toNat = j.val+1)
    (other : tag x.ram j ≠ 3) :
    ∃ k, ∀ {y : View}, y.pc = destination (tag x.ram j) → Args s x j y →
      TrackC w C i k y (ReadEffect i s ret x) := by
  by_cases file : tag x.ram j = 1
  · have src := fs.inode_source (x := x) slot file
    obtain ⟨k,run⟩ := file_runTC hw Ci (j := j) h st ctx arg src
    refine ⟨k,?_⟩
    intro y pc a
    rw [destination,ite_eq_left file] at pc
    exact (run pc a).weaken fun _ => ReadEffect.of_file ⟨d,fd,slot⟩ file
  by_cases dir : tag x.ram j = 2
  · refine ⟨10,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_left dir] at pc
    exact stoppedTC h st i (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.directory pc))
  refine ⟨9,?_⟩
  intro y pc a
  rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_right other] at pc
  exact stoppedTC h st i (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.invalid pc))

theorem readOrPipe (hw : valid w) (Ci : C → i ≠ 0)
    (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i) (fs : Files w x.ram)
    (arg : x.regs[7] = proc .pinned i) :
    (∃ n, TrackC w C i n x (Post i s ret x)) ∨
      ∃ (o : Fin 128) (p : Fin 16), Used i x o ∧ tag x.ram o = 3 ∧
        (object x.ram o).toNat = p.val := by
  by_cases small : x.regs[6].toNat < 32
  · let d : Fin 32 := ⟨_,small⟩
    have fd : x.regs[6] = bump d.val := by
      change x.regs[6] = BitVec.ofNat 64 x.regs[6].toNat
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    let num := (memLoad x.ram (fdAddr .pinned i d) 16).toNat
    by_cases valid : 0 < num ∧ num ≤ 128
    · let j : Fin 128 := ⟨num-1,by omega⟩
      have slot : (memLoad x.ram (fdAddr .pinned i d) 16).toNat = j.val+1 := by
        change num = num-1+1
        omega
      by_cases pipe : tag x.ram j = 3
      · obtain ⟨p,obj,_⟩ := Direct.FsRun.active_pipe_load (j := j)
          fs.tables fs.balance fs.ends slot (.inl pipe)
        exact .inr ⟨j,p,⟨d,fd,slot⟩,pipe,obj⟩
      obtain ⟨k,go⟩ := otherDescriptor (j := j) hw Ci h st ctx fs arg fd slot pipe
      exact .inl ⟨_,ordinaryPost
        (HighCert.ATrackC.bind (HighCert.ATrackC.ofStack
          (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.branch (j := j) h st arg fd slot) phys_kstack) fun _ a => go a.1 a.2)⟩
    exact .inl ⟨_,ordinaryPost (stoppedTC h st i (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.missing h st arg fd valid))⟩
  have run := StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.above_limitS h st
    (Nat.le_of_not_gt small)
  exact .inl ⟨_,ordinaryPost
    (stoppedTC h st i (StackCopy.RulesX.bind (m := 0) run fun _ r => .done ⟨r.1,r.2.1⟩))⟩

end Kernel.Proofs.Direct.SlotModel.SysRead.Secure
