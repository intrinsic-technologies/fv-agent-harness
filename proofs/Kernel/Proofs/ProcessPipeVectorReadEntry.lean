import Kernel.Proofs.SysTransitionReadBodyPublic
import Kernel.Proofs.ProcessPipeVector
import Kernel.Proofs.DwordCompareWriteLookup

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
namespace Secure.Vector
open Kernel.Proofs.Direct.ProcessPipeCall (row selected)
open Kernel.Proofs.Direct.PrepCopy.Pipe (countAddr)

local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {C : Prop} {m : Ram} {i : Fin 16} {s ret v : Addr} {x y z u : View}
  {n : Nat} {file : Bool} {p : Fin 16} {j : Fin 128} {d : Fin 32}

def Picked (pending : Bool) (T Q : View → Prop) (z : View) : Prop :=
  if pending then ReadStop true Q z ∧ T z else Q z

def Pointer (p : Fin 16) (z : View) : Prop := z.regs[12] = countAddr p

def Descriptor (i : Fin 16) (x z : View) : Prop :=
  ∀ q, Pointer (row q) z → selected x.ram i x.regs[6] q false

theorem Picked.weaken {pending : Bool} {T U Q R : View → Prop} (h : Picked pending T Q z)
    (carry : T z → U z) (f : ∀ v, Q v → R v) : Picked pending U R z := by
  cases pending
  · exact f z h
  change ReadStop true Q z ∧ T z at h
  exact ⟨h.1.weaken f,carry h.2⟩

theorem Pointer.eq {q : Fin 16} (a : Pointer p z) (b : Pointer q z) : p = q := by
  have eq := congrArg BitVec.toNat (a.symm.trans b)
  rw [PrepCopy.Pipe.count_nat,PrepCopy.Pipe.count_nat] at eq
  exact Fin.ext (by omega)

theorem transferPicked (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (p : Fin 16) (pos : 0 < n) (le : n ≤ 4096)
    (ok : permitted x i n = 0) (avail : n ≤ available x.ram p) :
    ∃ k, ∀ {y}, Guarded false s ret (delta p) (bump n) 0 x y →
      TameP w C i k y (Picked true (Pointer p) (Piped i p s ret n x)) := by
  have size : (bump n).toNat ≤ 4096 := by rw [bump,addr_nat (by omega)]; exact le
  obtain ⟨cost,run⟩ := copyTP hw Ci false st ctx x.regs[2] (bump n) size
  refine ⟨(4+(7*n+4))+cost,?_⟩
  intro y g
  refine HighCert.ATrackTP.bind
    (buffer_ringTameP (p := p) (n := n) h st arg pos le g) ?_
  rintro u ⟨b,_⟩
  refine (run b.pc b.src).weaken ?_
  intro z c
  exact ⟨b.beforeConsume h st (c.post st b.src) ok pos le avail,
    (c.post st b.src).r12.trans b.ptrReg⟩

theorem positivePicked (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (nz : x.regs[1] ≠ 0) (ne : available x.ram p ≠ 0) :
    ∃ pending k, ∀ {y}, Probe s x p y → TameP w C i k y (Picked pending (Pointer p) (PipeResult i p s ret x)) := by
  obtain ⟨k,run⟩ := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.guard false h st ctx arg (delta p) (bump (amount x p))
  by_cases ok : permitted x i (amount x p) = 0
  · obtain ⟨t,go⟩ := transferPicked hw Ci h st ctx arg p (amount_pos nz ne) (amount_le x p) ok (Nat.min_le_left _ _)
    refine ⟨true,2+(k+t),?_⟩
    intro y a
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) park_kstack) ?_
    intro u b
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (run b) park_kstack) ?_
    intro z g
    change Guarded false s ret (delta p) (bump (amount x p)) (permitted x i (amount x p)) x z at g
    rw [ok] at g
    refine (go g).weaken ?_
    intro w result
    refine result.weaken id ?_
    intro u r
    simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_left ok] using r
  · refine ⟨false,2+(k+8),?_⟩
    intro y a
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) park_kstack) ?_
    intro u b
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (run b) park_kstack) ?_
    intro z g
    refine (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Guarded.rejected g h st ok) park_kstack).weaken ?_
    intro w result
    change PipeResult i p s ret x w
    simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_right ok] using result

theorem runPicked (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (slot : (object x.ram j).toNat = p.val) :
    ∃ pending k, ∀ {y : View}, y.pc = 0x2025a9 → Args s x j y →
      TameP w C i k y (Picked pending (Pointer p) (PipeResult i p s ret x)) := by
  by_cases nz : x.regs[1] = 0
  · refine ⟨false,12,?_⟩
    intro y pc a
    refine (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.pipe_zero pc (a.len.trans nz))) park_kstack).weaken ?_
    rintro z ⟨r,mem⟩
    change PipeResult i p s ret x z
    rw [PipeResult,ite_eq_left nz]
    exact Stopped.spilled h st r mem
  by_cases ne : available x.ram p = 0
  · refine ⟨false,7+13,?_⟩
    intro y pc a
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz slot) park_kstack) ?_
    intro u b
    refine (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Probe.empty b h st ne) park_kstack).weaken ?_
    rintro z ⟨r,mem⟩
    change PipeResult i p s ret x z
    rw [PipeResult,ite_eq_right nz,ite_eq_left ne]
    exact Stopped.spilled h st r mem
  obtain ⟨pending,k,go⟩ := positivePicked hw Ci h st ctx arg nz ne
  exact ⟨pending,7+k,fun pc a =>
    HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz slot) park_kstack) fun _ b => go b⟩

theorem nonFilePicked (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) (file : tag x.ram j ≠ 1) :
    ∃ pending k, ∀ {y : View}, y.pc = destination (tag x.ram j) → Args s x j y →
      TameP w C i k y (Picked pending (Descriptor i x) (ReadEffect i s ret x)) := by
  have used : Used i x j := ⟨d,fd,slot⟩
  by_cases dir : tag x.ram j = 2
  · refine ⟨false,10,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_left dir] at pc
    exact stoppedTP h st i (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.directory pc))
  by_cases pipe : tag x.ram j = 3
  · obtain ⟨p,obj,_,_,_⟩ := Direct.FsRun.active_pipe_load (j := j)
      fs.tables fs.balance fs.ends slot (.inl pipe)
    have field : (object x.ram j).toNat = p.val := obj
    obtain ⟨pending,k,run⟩ := runPicked hw Ci h st ctx arg field
    refine ⟨pending,k,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_left pipe] at pc
    refine (run pc a).weaken fun _ hit => hit.weaken ?_ (fun _ => ReadEffect.of_pipe used pipe field)
    intro ptr q actual
    exact ⟨d,j,fd,(DwordCompare.Write.slotValue x.ram i d).symm.trans slot,pipe,
      field.trans (congrArg Fin.val (Pointer.eq ptr actual))⟩
  refine ⟨false,9,?_⟩
  intro y pc a
  rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_right pipe] at pc
  exact stoppedTP h st i (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.invalid pc))

theorem selectedPicked (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) :
    ∃ pending k, ∀ {y : View}, y.pc = destination (tag x.ram j) → Args s x j y →
      TameP w C i k y (Picked pending (Descriptor i x) (ReadEffect i s ret x)) := by
  have used : Used i x j := ⟨d,fd,slot⟩
  by_cases file : tag x.ram j = 1
  · have src := fs.inode_source (x := x) slot file
    obtain ⟨k,run⟩ := file_runTP hw Ci (j := j) h st ctx arg src
    refine ⟨false,k,?_⟩
    intro y pc a
    rw [destination,ite_eq_left file] at pc
    exact (run pc a).weaken fun _ => ReadEffect.of_file used file
  exact nonFilePicked hw Ci h st ctx fs arg fd slot file

theorem inTablePicked (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val) :
    ∃ pending n, TameP w C i n x (Picked pending (Descriptor i x) (ReadEffect i s ret x)) := by
  let num := (memLoad x.ram (fdAddr lm i d) 16).toNat
  by_cases valid : 0 < num ∧ num ≤ 128
  · let j : Fin 128 := ⟨num-1,by omega⟩
    have slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1 := by
      change num = num-1+1
      omega
    obtain ⟨pending,k,run⟩ := selectedPicked hw Ci (j := j) h st ctx fs arg fd slot
    exact ⟨pending,_,HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.branch (j := j) h st arg fd slot) park_kstack)
      fun _ a => run a.1 a.2⟩
  exact ⟨false,27,stoppedTP h st i (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.missing h st arg fd valid)⟩

theorem postPicked {pending : Bool} (proof : TameP w C i n x (Picked pending (Descriptor i x) (ReadEffect i s ret x))) : TameP w C i n x (Picked pending (Descriptor i x) (Post i s ret x)) :=
  (HighCert.ATrackTP.keep proof).weaken fun z r => by
    cases pending
    · exact ReadStop.post (pending := false) r.1 r.2
    change (ReadStop true (ReadEffect i s ret x) z ∧ Descriptor i x z) ∧ _ at r
    exact ⟨r.1.1.post r.2,r.1.2⟩

theorem readPicked (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) :
    ∃ pending n, TameP w C i n x (Picked pending (Descriptor i x) (Post i s ret x)) := by
  by_cases small : x.regs[6].toNat < 32
  · let d : Fin 32 := ⟨_,small⟩
    have fd : x.regs[6] = bump d.val := by
      change x.regs[6] = BitVec.ofNat 64 x.regs[6].toNat
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    obtain ⟨pending,n,run⟩ := inTablePicked hw Ci h st ctx fs arg fd
    exact ⟨pending,n,postPicked run⟩
  have run := above_limitS h st (Nat.le_of_not_gt small)
  exact ⟨false,23,postPicked (stoppedTP h st i (run.weaken (fun _ r => ⟨r.1,r.2.1⟩)))⟩

end Secure.Vector
end Kernel.Proofs.Direct.SlotModel.SysRead
