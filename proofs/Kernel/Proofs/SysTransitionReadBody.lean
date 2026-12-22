import Kernel.Proofs.SysTransitionReadWrappers
import Kernel.Proofs.SysTransitionReadAccess
import Kernel.Proofs.SysTransitionReadDescriptor
import Kernel.Proofs.SysTransitionReadCallTame
import Kernel.Proofs.SysTransitionRamfsTame
import Kernel.Proofs.SysTransitionFillSlot
import Kernel.Proofs.SlotStackCopy
import Kernel.Proofs.PrepQuietReadSecure
import Kernel.Proofs.FsRunActive

set_option maxRecDepth 100000
namespace Kernel.Proofs.Direct.SlotModel.StackCopy
stack_read SysRead.pipe_zero
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf delta)
open Kernel.Proofs.Direct.SlotModel.SysTransition (ParkKeep park_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Secure

local notation "lm" => KernelLinkMap.pinned

abbrev Tame (C : Prop) (i : Fin 16) :=
  HighCert.ATrackT C ParkKeep (fun _ => False) (UserCopy.Bulk.slotStores true i)

abbrev TameE (C : Prop) (r : Nat) (i : Fin 16) :=
  HighCert.ATrackT C (SysTransition.ParkKeepExcept r) (fun _ => False) (UserCopy.Bulk.slotStores true i)

theorem Tame.except {C : Prop} {i : Fin 16} {r n : Nat} {x : View} {Q : View → Prop}
    (h : Tame C i n x Q) : TameE C r i n x Q := h.mono fun _ hp => hp.1

variable {w : InitialWorld} {C : Prop} {m : Ram} {i : Fin 16} {s ret v : Addr} {x y z u : View}
  {n : Nat} {file : Bool} {p : Fin 16} {j : Fin 128} {d : Fin 32}

theorem buf_away (j : Nat) (hj : j < 4096) : ¬ ParkKeep (buf + bump j) :=
  SysTransition.ParkKeep.not_buf hj

theorem copyT (Ci : C → i ≠ 0) (file : Bool) (st : Stack s) (ctx : Resident m i)
    (va len : Addr) (size : len.toNat ≤ 4096) :
    ∃ n, ∀ {x : View}, x.pc = copyPC file → Source m i s va len x →
      Tame C i n x (Copied file i s va len x) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyTame m true i va len
  refine ⟨1+(n+tests file),?_⟩
  intro x pc src
  refine HighCert.ATrackT.bind (HighCert.ATrackT.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.send st pc src.sp) park_kstack) ?_
  intro u c
  have arg : Direct.UserCopy.Bulk.user (!true) u = buf :=
    (c.regs 2 (by decide) (by decide)).trans src.src
  have low := src.low st ctx c size
  refine HighCert.ATrackT.bind (HighCert.ATrackT.journal_outside
    (run (q := buf) (src.request st ctx c) (fun _ _ => by rw [arg]; exact low.buffers _ true)
      (fun _ _ => low.journal fun write _ _ hit => ⟨write,hit⟩) Ci
      (fun _ j hj => SysTransition.low_private (by
        rw [PrepCopy.Pipe.buf_nat (show j < 4096 by omega)]
        omega))
      park_kstack (fun p hp => by have := hp.bounds; omega)
      (fun j hj => buf_away j (by omega)))) ?_
  intro v r
  refine (HighCert.ATrackT.ofStack
    (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.test_copy (file := file) r.pc)
    park_kstack).weaken ?_
  intro y t
  exact ⟨u,v,c,r,t⟩

theorem pipe_transferT (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (p : Fin 16) (pos : 0 < n) (le : n ≤ 4096)
    (ok : permitted x i n = 0) :
    ∃ k, ∀ {y}, Guarded false s ret (delta p) (bump n) 0 x y →
      TameE C p.val i k y (Piped i p s ret n x) := by
  have size : (bump n).toNat ≤ 4096 := by rw [bump,addr_nat (by omega)]; exact le
  obtain ⟨cost,run⟩ := copyT Ci false st ctx x.regs[2] (bump n) size
  refine ⟨(4+(7*n+4))+(cost+16),?_⟩
  intro y g
  refine HighCert.ATrackT.bind
    (Tame.except (buffer_ringTame (p := p) (n := n) h st arg pos le g)) ?_
  rintro u ⟨b,_⟩
  refine HighCert.ATrackT.bind (Tame.except (run b.pc b.src)) ?_
  intro z c
  exact Buffered.consumeTame (p := p) (n := n) b h st (c.post st b.src) ok

theorem pipe_positiveT (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (nz : x.regs[1] ≠ 0) (ne : available x.ram p ≠ 0) :
    ∃ k, ∀ {y}, Probe s x p y → TameE C p.val i k y (PipeResult i p s ret x) := by
  obtain ⟨k,run⟩ := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.guard false h st ctx arg (delta p) (bump (amount x p))
  by_cases ok : permitted x i (amount x p) = 0
  · obtain ⟨t,go⟩ := pipe_transferT Ci h st ctx arg p (amount_pos nz ne) (amount_le x p) ok
    refine ⟨2+(k+t),?_⟩
    intro y a
    refine HighCert.ATrackT.bind (HighCert.ATrackT.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) (fun q hq => park_kstack q hq.1)) ?_
    intro u b
    refine HighCert.ATrackT.bind (HighCert.ATrackT.ofStack (run b) (fun q hq => park_kstack q hq.1)) ?_
    intro z g
    change Guarded false s ret (delta p) (bump (amount x p)) (permitted x i (amount x p)) x z at g
    rw [ok] at g
    refine (go g).weaken ?_
    intro w result
    simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_left ok] using result
  · refine ⟨2+(k+8),?_⟩
    intro y a
    refine HighCert.ATrackT.bind (HighCert.ATrackT.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) (fun q hq => park_kstack q hq.1)) ?_
    intro u b
    refine HighCert.ATrackT.bind (HighCert.ATrackT.ofStack (run b) (fun q hq => park_kstack q hq.1)) ?_
    intro z g
    refine (HighCert.ATrackT.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Guarded.rejected g h st ok) (fun q hq => park_kstack q hq.1)).weaken ?_
    intro w result
    simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_right ok] using result

theorem pipe_runT (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (slot : (object x.ram j).toNat = p.val) :
    ∃ k, ∀ {y : View}, y.pc = 0x2025a9 → Args s x j y →
      TameE C p.val i k y (PipeResult i p s ret x) := by
  by_cases nz : x.regs[1] = 0
  · refine ⟨12,?_⟩
    intro y pc a
    refine (HighCert.ATrackT.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.pipe_zero pc (a.len.trans nz))) (fun q hq => park_kstack q hq.1)).weaken ?_
    rintro z ⟨r,mem⟩
    rw [PipeResult,ite_eq_left nz]
    exact Stopped.spilled h st r mem
  by_cases ne : available x.ram p = 0
  · refine ⟨7+13,?_⟩
    intro y pc a
    refine HighCert.ATrackT.bind (HighCert.ATrackT.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz slot) (fun q hq => park_kstack q hq.1)) ?_
    intro u b
    refine (HighCert.ATrackT.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Probe.empty b h st ne) (fun q hq => park_kstack q hq.1)).weaken ?_
    rintro z ⟨r,mem⟩
    rw [PipeResult,ite_eq_right nz,ite_eq_left ne]
    exact Stopped.spilled h st r mem
  obtain ⟨k,go⟩ := pipe_positiveT Ci h st ctx arg nz ne
  exact ⟨7+k,fun pc a =>
    HighCert.ATrackT.bind (HighCert.ATrackT.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz slot) (fun q hq => park_kstack q hq.1)) fun _ b => go b⟩

theorem stoppedT (h : Caller s ret x) (st : Stack s) (i : Fin 16)
    (run : StackCopy.SCert n y (fun z => Returned s ret v x z ∧ z.ram = spill s x)) :
    Tame C i n y (ReadEffect i s ret x) :=
  HighCert.ATrackT.ofStack (run.weaken fun _ r => .stopped (Stopped.spilled h st r.1 r.2)) park_kstack

theorem non_file_tailT (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) (file : tag x.ram j ≠ 1) :
    ∃ r k, ∀ {y : View}, y.pc = destination (tag x.ram j) → Args s x j y →
      TameE C r i k y (ReadEffect i s ret x) := by
  have used : Used i x j := ⟨d,fd,slot⟩
  by_cases dir : tag x.ram j = 2
  · refine ⟨16,10,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_left dir] at pc
    exact Tame.except <| stoppedT h st i (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.directory pc))
  by_cases pipe : tag x.ram j = 3
  · obtain ⟨p,obj,_,_,_⟩ := Direct.FsRun.active_pipe_load (j := j)
      fs.tables fs.balance fs.ends slot (.inl pipe)
    have field : (object x.ram j).toNat = p.val := obj
    obtain ⟨k,run⟩ := pipe_runT Ci h st ctx arg field
    refine ⟨p.val,k,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_left pipe] at pc
    exact (run pc a).weaken fun _ => ReadEffect.of_pipe used pipe field
  refine ⟨16,9,?_⟩
  intro y pc a
  rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_right pipe] at pc
  exact Tame.except <| stoppedT h st i (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.invalid pc))

theorem above_limitS (h : Caller s ret x) (st : Stack s) (bad : 32 ≤ x.regs[6].toNat) :
    StackCopy.SCert 23 x (fun z => Returned s ret FsRun.BadFd.ebadf x z ∧ z.ram = spill s x ∧
      Frame (fun p => ¬ Window s.toNat 56 p) x.ram z.ram) := by
  refine StackCopy.SCert.bind (m := 14) (enterS h st) ?_
  intro y e
  have branch := FsRun.BadFd.above y.regs[6] (e.fd.symm ▸ bad)
  apply StackCopy.SCert.atPc e.pc
  refine .issue ip202535 rfl trivial (fun _ => StackCopy.InStack.nil)
    (StackCopy.tame_auto ip202535 rfl StackCopy.mxField_rfl) fun _ => ?_
  change StackCopy.SCert 13 ⟨0x202539,y.regs,(cmpSpec y.regs[6] 31).store y.flags,y.ram⟩ _
  refine StackCopy.Rules.jcc ip202539 0x202551 0x20253b (by decide) rfl (by decide) rfl ?_
  simp only [StatusFlags.ofRFLAGS_store,branch,ite_true]
  refine StackCopy.SCert.weaken (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.reject h rfl e.sp e.ax e.mem) ?_
  rintro z ⟨back,ram⟩
  exact ⟨back,ram,by rw [ram]; exact h.frame⟩

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead
