import Kernel.Proofs.ProcessPipeVectorReadEntry
import Kernel.Proofs.ProcessPipeVectorRowsPieces

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf delta)
open Kernel.Proofs.Direct.ProcessPipeVector.Rows (PrefixTrack PrefixPieces Decoded Lookup)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Secure.Wide
open Kernel.Proofs.Direct.SlotModel.SysRead.Secure.Vector (Picked Pointer)
open Kernel.Proofs.Direct.PrepCopy.Pipe (countAddr)

local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {C : Prop} {m : Ram} {i : Fin 16} {s ret v : Addr} {x y z u : View}
  {n : Nat} {file : Bool} {p : Fin 16} {j : Fin 128} {d : Fin 32}

theorem closedPrefix (h : Caller s ret x) (st : Stack s) (i : Fin 16)
    (run : StackCopy.SCert n y (fun z => Returned s ret v x z ∧ z.ram = spill s x)) :
    PrefixTrack w C i n y (ReadEffect i s ret x) :=
  HighCert.ATrackTP.ofStack (run.weaken fun _ r => .stopped (Stopped.spilled h st r.1 r.2)) ChildKeep.park_kstack

theorem transferPicked (parts : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (p : Fin 16) (pos : 0 < n) (le : n ≤ 4096)
    (ok : permitted x i n = 0) (avail : n ≤ available x.ram p) :
    ∃ k, ∀ {y}, Guarded false s ret (delta p) (bump n) 0 x y →
      PrefixTrack w C i k y (Picked true (Pointer p) (Piped i p s ret n x)) := by
  have size : (bump n).toNat ≤ 4096 := by rw [bump,addr_nat (by omega)]; exact le
  obtain ⟨cost,run⟩ := parts.copy hw Ci false st ctx x.regs[2] (bump n) size
  refine ⟨(4+(7*n+4))+cost,?_⟩
  intro y g
  refine HighCert.ATrackTP.bind
    (parts.ring (p := p) (n := n) h st arg pos le g) ?_
  rintro u ⟨b,_⟩
  refine (run b.pc b.src).weaken ?_
  intro z c
  exact ⟨b.beforeConsume h st (c.post st b.src) ok pos le avail,
    (c.post st b.src).r12.trans b.ptrReg⟩

theorem positivePicked (parts : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (nz : x.regs[1] ≠ 0) (ne : available x.ram p ≠ 0) :
    ∃ pending k, ∀ {y}, Probe s x p y → PrefixTrack w C i k y (Picked pending (Pointer p) (PipeResult i p s ret x)) := by
  obtain ⟨k,run⟩ := StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.guard false h st ctx arg (delta p) (bump (amount x p))
  by_cases ok : permitted x i (amount x p) = 0
  · obtain ⟨t,go⟩ := transferPicked parts hw Ci h st ctx arg p (amount_pos nz ne) (amount_le x p) ok (Nat.min_le_left _ _)
    refine ⟨true,2+(k+t),?_⟩
    intro y a
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) ChildKeep.park_kstack) ?_
    intro u b
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (run b) ChildKeep.park_kstack) ?_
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
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) ChildKeep.park_kstack) ?_
    intro u b
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (run b) ChildKeep.park_kstack) ?_
    intro z g
    refine (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Guarded.rejected g h st ok) ChildKeep.park_kstack).weaken ?_
    intro w result
    change PipeResult i p s ret x w
    simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_right ok] using result

theorem runPicked (parts : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (slot : (object x.ram j).toNat = p.val) :
    ∃ pending k, ∀ {y : View}, y.pc = 0x2025a9 → Args s x j y →
      PrefixTrack w C i k y (Picked pending (Pointer p) (PipeResult i p s ret x)) := by
  by_cases nz : x.regs[1] = 0
  · refine ⟨false,12,?_⟩
    intro y pc a
    refine (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.pipe_zero pc (a.len.trans nz))) ChildKeep.park_kstack).weaken ?_
    rintro z ⟨r,mem⟩
    change PipeResult i p s ret x z
    rw [PipeResult,ite_eq_left nz]
    exact Stopped.spilled h st r mem
  by_cases ne : available x.ram p = 0
  · refine ⟨false,7+13,?_⟩
    intro y pc a
    refine HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz slot) ChildKeep.park_kstack) ?_
    intro u b
    refine (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Probe.empty b h st ne) ChildKeep.park_kstack).weaken ?_
    rintro z ⟨r,mem⟩
    change PipeResult i p s ret x z
    rw [PipeResult,ite_eq_right nz,ite_eq_left ne]
    exact Stopped.spilled h st r mem
  obtain ⟨pending,k,go⟩ := positivePicked parts hw Ci h st ctx arg nz ne
  exact ⟨pending,7+k,fun pc a =>
    HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz slot) ChildKeep.park_kstack) fun _ b => go b⟩

theorem nonFilePicked (parts : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) (file : tag x.ram j ≠ 1) :
    ∃ pending k, ∀ {y : View}, y.pc = destination (tag x.ram j) → Args s x j y →
      PrefixTrack w C i k y (Picked pending (Decoded i x) (ReadEffect i s ret x)) := by
  have used : Used i x j := ⟨d,fd,slot⟩
  by_cases dir : tag x.ram j = 2
  · refine ⟨false,10,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_left dir] at pc
    exact closedPrefix h st i (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.directory pc))
  by_cases pipe : tag x.ram j = 3
  · obtain ⟨p,obj,_,_,_⟩ := Direct.FsRun.active_pipe_load (j := j)
      fs.tables fs.balance fs.ends slot (.inl pipe)
    have field : (object x.ram j).toNat = p.val := obj
    obtain ⟨pending,k,run⟩ := runPicked parts hw Ci h st ctx arg field
    refine ⟨pending,k,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_left pipe] at pc
    refine (run pc a).weaken fun _ hit => hit.weaken ?_ (fun _ => ReadEffect.of_pipe used pipe field)
    intro ptr q actual
    exact ⟨d,j,fd,(DwordCompare.Write.slotValue x.ram i d).symm.trans slot,pipe,
      field.trans (congrArg Fin.val (Pointer.eq (q := q) ptr actual))⟩
  refine ⟨false,9,?_⟩
  intro y pc a
  rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_right pipe] at pc
  exact closedPrefix h st i (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.invalid pc))

theorem selectedPicked (parts : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) :
    ∃ pending k, ∀ {y : View}, y.pc = destination (tag x.ram j) → Args s x j y →
      PrefixTrack w C i k y (Picked pending (Decoded i x) (ReadEffect i s ret x)) := by
  have used : Used i x j := ⟨d,fd,slot⟩
  by_cases file : tag x.ram j = 1
  · have src := fs.inode_source (x := x) slot file
    obtain ⟨k,run⟩ := parts.file hw Ci (j := j) h st ctx arg src
    refine ⟨false,k,?_⟩
    intro y pc a
    rw [destination,ite_eq_left file] at pc
    exact (run pc a).weaken fun _ => ReadEffect.of_file used file
  exact nonFilePicked parts hw Ci h st ctx fs arg fd slot file

theorem inTablePicked (parts : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val) :
    ∃ pending n, PrefixTrack w C i n x (Picked pending (Decoded i x) (ReadEffect i s ret x)) := by
  let num := (memLoad x.ram (fdAddr lm i d) 16).toNat
  by_cases valid : 0 < num ∧ num ≤ 128
  · let j : Fin 128 := ⟨num-1,by omega⟩
    have slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1 := by
      change num = num-1+1
      omega
    obtain ⟨pending,k,run⟩ := selectedPicked parts hw Ci (j := j) h st ctx fs arg fd slot
    exact ⟨pending,_,HighCert.ATrackTP.bind (HighCert.ATrackTP.ofStack (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.branch (j := j) h st arg fd slot) ChildKeep.park_kstack)
      fun _ a => run a.1 a.2⟩
  exact ⟨false,27,closedPrefix h st i (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.missing h st arg fd valid)⟩

theorem postPicked {pending : Bool} (proof : PrefixTrack w C i n x (Picked pending (Decoded i x) (ReadEffect i s ret x))) : PrefixTrack w C i n x (Picked pending (Decoded i x) (Post i s ret x)) :=
  (HighCert.ATrackTP.keep proof).weaken fun z r => by
    cases pending
    · exact ReadStop.post (pending := false) r.1 r.2
    change (ReadStop true (ReadEffect i s ret x) z ∧ Decoded i x z) ∧ _ at r
    exact ⟨r.1.1.post r.2,r.1.2⟩

theorem readPicked (parts : PrefixPieces) (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) :
    ∃ pending n, PrefixTrack w C i n x (Picked pending (Decoded i x) (Post i s ret x)) := by
  by_cases small : x.regs[6].toNat < 32
  · let d : Fin 32 := ⟨_,small⟩
    have fd : x.regs[6] = bump d.val := by
      change x.regs[6] = BitVec.ofNat 64 x.regs[6].toNat
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    obtain ⟨pending,n,run⟩ := inTablePicked parts hw Ci h st ctx fs arg fd
    exact ⟨pending,n,postPicked run⟩
  have run := above_limitS h st (Nat.le_of_not_gt small)
  exact ⟨false,23,postPicked (closedPrefix h st i (run.weaken (fun _ r => ⟨r.1,r.2.1⟩)))⟩

theorem lookup (parts : PrefixPieces) : Lookup := by
  intro w C i s ret x hw ci call stack ctx files arg
  exact readPicked parts hw ci call stack ctx files arg

theorem prefixLookup : Lookup :=
  lookup ProcessPipeVector.Rows.Pieces.pieces

end Secure.Wide
end Kernel.Proofs.Direct.SlotModel.SysRead
