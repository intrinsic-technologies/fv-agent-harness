import Kernel.Proofs.PipeRetrySuspendFile
import Kernel.Proofs.ProcessPipeCallReadTrap

namespace Kernel.Proofs.Direct.SlotModel.SysRead.Suspended
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport Kernel.Spec.World Kernel.Spec.Layout
open Kernel.Proofs.Direct.SlotModel.SysTransition (phys_kstack)
open Kernel.Proofs.Direct.ProcessPipeCall (Track CommitTrack readBody readSize)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000

local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {C : Prop} {i : Fin 16} {s ret v : Addr} {x y : View}
  {n k : Nat} {j : Fin 128} {d : Fin 32}

private theorem finish (proof : Track w C x.ram i x.regs[2] n k x (ReadEffect i s ret x)) :
    CommitTrack w C x.ram i x.regs[2] n k x (Post i s ret x) :=
  ((HighCert.ATrackC.keep proof).mono (K' := SysTransition.NonRow SysTransition.PhysKeep)
    (fun _ hp => hp.1)).weaken fun _ r => ⟨r.1.back,r.1,r.2⟩

private theorem stopped (h : Caller s ret x) (st : Stack s) (i : Fin 16)
    (run : StackCopy.SCertX n y (fun z => Returned s ret v x z ∧ z.ram = spill s x)) :
    Track w C x.ram i x.regs[2] 0 n y (ReadEffect i s ret x) :=
  (HighCert.ATrackC.ofStack run phys_kstack).weaken fun _ r => .stopped (Stopped.spilled h st r.1 r.2)

private theorem other (h : Caller s ret x) (st : Stack s) (i : Fin 16)
    (file : tag x.ram j ≠ 1) (pipe : tag x.ram j ≠ 3) :
    ∃ k, ∀ {y : View}, y.pc = destination (tag x.ram j) → Args s x j y →
      Track w C x.ram i x.regs[2] 0 k y (ReadEffect i s ret x) := by
  by_cases dir : tag x.ram j = 2
  · refine ⟨10,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_left dir] at pc
    exact stopped h st i (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.directory pc))
  refine ⟨9,?_⟩
  intro y pc a
  rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_right pipe] at pc
  exact stopped h st i (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.invalid pc))

private theorem selected (hw : valid w) (Ci : C → i ≠ 0)
    (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) :
    ∃ len, len ≤ count x ∧ ∃ k, CommitTrack w C x.ram i x.regs[2] len k x (Post i s ret x) := by
  have used : Used i x j := ⟨d,fd,slot⟩
  by_cases pipe : tag x.ram j = 3
  · obtain ⟨p,obj,_,_,_⟩ := Direct.FsRun.active_pipe_load (j := j)
      fs.tables fs.balance fs.ends slot (.inl pipe)
    have field : (object x.ram j).toNat = p.val := obj
    obtain ⟨k,run⟩ := readBody hw Ci h st ctx arg used pipe field
    refine ⟨readSize x i p,?_,k,run.weaken fun _ out => out.1⟩
    unfold readSize amount
    split <;> omega
  have head := StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.branch (j := j) h st arg fd slot
  by_cases file : tag x.ram j = 1
  · have src := fs.inode_source (x := x) slot file
    obtain ⟨k,run⟩ := file_runTC hw Ci (j := j) h st ctx arg src
    have bound : actual x j ≤ count x := by
      have len : (request x j).regs[1] = bump (count x) := by simp [request]
      unfold actual FsRun.Read.length
      rw [len,clamped]
      omega
    refine ⟨actual x j,bound,22+(4+checks (tag x.ram j))+k,finish ?_⟩
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack head phys_kstack) ?_
    rintro y ⟨pc,a⟩
    rw [destination,ite_eq_left file] at pc
    exact (run pc a).weaken fun _ => ReadEffect.of_file used file
  obtain ⟨k,run⟩ := other (C := C) (w := w) h st i file pipe
  exact ⟨0,Nat.zero_le _,_,finish (HighCert.ATrackC.bind
    (HighCert.ATrackC.ofStack head phys_kstack) fun _ a => run a.1 a.2)⟩

theorem body (hw : valid w) (Ci : C → i ≠ 0)
    (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) :
    ∃ len, len ≤ count x ∧ ∃ k, CommitTrack w C x.ram i x.regs[2] len k x (Post i s ret x) := by
  by_cases small : x.regs[6].toNat < 32
  · let d : Fin 32 := ⟨_,small⟩
    have fd : x.regs[6] = bump d.val := by
      change x.regs[6] = BitVec.ofNat 64 x.regs[6].toNat
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    let num := (memLoad x.ram (fdAddr lm i d) 16).toNat
    by_cases valid : 0 < num ∧ num ≤ 128
    · let j : Fin 128 := ⟨num-1,by omega⟩
      have slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1 := by
        change num = num-1+1
        omega
      exact selected hw Ci h st ctx fs arg fd slot
    exact ⟨0,Nat.zero_le _,27,finish (stopped h st i
      (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.missing h st arg fd valid))⟩
  have run := StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.above_limitS h st
    (Nat.le_of_not_gt small)
  exact ⟨0,Nat.zero_le _,_,finish (stopped h st i
    (StackCopy.RulesX.bind (m := 0) run fun _ r => .done ⟨r.1,r.2.1⟩))⟩

end Kernel.Proofs.Direct.SlotModel.SysRead.Suspended
