import Kernel.Proofs.SysTransitionReadPhys
import Kernel.Proofs.SlotCopyOutEntry
import Kernel.Proofs.NicAdminMacTrackRxReplay
import Kernel.Proofs.SysTransitionCopyOutEntry

set_option maxRecDepth 100000

namespace Kernel.Proofs.Direct.SlotModel.SysRead.Secure
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees Kernel.Spec.Guarantees.Transport
set_option autoImplicit false

local notation "lm" => KernelLinkMap.pinned

theorem accessPipeS {s ret : Addr} {x : View} (h : Caller s ret x) (st : Stack s) (i : Fin 16)
    (data : Direct.UserMap.LayoutWords x.ram) (va len : Addr) :
    type_of% (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.access false h st i data va len) :=
  StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.access false h st i data va len

theorem accessFileS {s ret : Addr} {x : View} (h : Caller s ret x) (st : Stack s) (i : Fin 16)
    (data : Direct.UserMap.LayoutWords x.ram) (va len : Addr) :
    type_of% (StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.access true h st i data va len) :=
  StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.access true h st i data va len

end Kernel.Proofs.Direct.SlotModel.SysRead.Secure

namespace Kernel.Proofs.Direct.SlotModel.StackCopy
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.send
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.test_copy
tamex_read SlotModel.SysRead.Secure.accessPipeS
tamex_read SlotModel.SysRead.Secure.accessFileS
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Guarded.rejected
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.pipe_zero
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Probe.empty
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.directory
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.invalid
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.branch
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.write_only
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_file
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.missing
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.FetchedFile.args
tamex_read SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Buffered.fault
tamex_read SlotModel.SysRead.Secure.above_limitS
tamex_read SlotModel.FsRun.Read.public_readTameP
tamex_read SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.buffer_ringTameP
tamex_read SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.Buffered.consumeTameP
tamex_read SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.Buffered.advanceTameP
tamex_read SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.call_fileTameP
end Kernel.Proofs.Direct.SlotModel.StackCopy

namespace Kernel.Proofs.Direct.SlotModel.HighCert
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform Kernel.Spec.World
set_option autoImplicit false

variable {w : InitialWorld} {C : Prop} {K D : Addr → Prop} {J : Addr → UInt8 → Prop}
  {n : Nat} {x : View} {Q : View → Prop}

theorem ATrackC.keep (h : ATrackC w C K D J n x Q) :
    ATrackC w C K D J n x
      (fun y => Q y ∧ ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome) := by
  induction h with
  | done p => exact .done ⟨p,fun _ hp => hp⟩
  | @issue _ z _ _ op site ip g st tm _ ih =>
    refine .issue site ip g st tm fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp
  | @memory _ z _ _ op site pub priv ip g logz st tm _ ih =>
    refine .memory site pub priv ip g logz st tm fun t => (ih t).weaken ?_
    rintro y ⟨post,keep⟩
    refine ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp

end Kernel.Proofs.Direct.SlotModel.HighCert

namespace Kernel.Proofs.Direct.SlotModel.SysRead
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport
open scoped X86.Machine.Hardware
open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement Kernel.Spec.Execution
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf delta)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep phys_kstack)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Secure

local notation "lm" => KernelLinkMap.pinned

abbrev TrackC (w : InitialWorld) (C : Prop) (i : Fin 16) :=
  HighCert.ATrackC w C PhysKeep (fun _ => False) (UserCopy.Bulk.slotStores true i)

variable {w : InitialWorld} {C : Prop} {m : Ram} {i : Fin 16} {s ret v : Addr} {x y z u : View}
  {n : Nat} {file : Bool} {p : Fin 16} {j : Fin 128} {d : Fin 32}

theorem keepX {n : Nat} {x : View} {Q : View → Prop} (path : StackCopy.SCertX n x Q) :
    StackCopy.SCertX n x fun y => Q y ∧ ∀ p, (peek x.ram p).isSome → (peek y.ram p).isSome := by
  induction path with
  | done h => exact .done ⟨h,fun _ hp => hp⟩
  | @issue _ z _ _ op site ip g safe tm _ ih =>
    refine .issue site ip g safe tm fun t => StackCopy.RulesX.bind (m := 0) (ih t) ?_
    rintro y ⟨post,keep⟩
    refine .done ⟨post,fun p hp => keep p ?_⟩
    change (peek ((op.eval z t).write.ram z.ram) p).isSome = true
    cases (op.eval z t).write with
    | none => exact hp
    | store a v => exact memStore_isSome _ _ _ _ hp

theorem guardPipeX (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (ptr len : Addr) :
    ∃ n, ∀ {y}, Before false s ptr len x y →
      StackCopy.SCertX n y (Guarded false s ret ptr len
        (Direct.UserCopy.Access.result x.ram true i x.regs[2] len) x) := by
  obtain ⟨n,run⟩ := StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.accessPipeS
    h st i ctx.layout x.regs[2] len
  refine ⟨n+0,?_⟩
  intro y b
  refine StackCopy.RulesX.bind (m := 0) (keepX (run b.pc b.sp (b.proc.trans arg) b.buf b.bx b.mem)) ?_
  rintro z ⟨c,keep⟩
  exact .done (b.after h st c keep)

theorem guardFileX (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (ptr len : Addr) :
    ∃ n, ∀ {y}, Before true s ptr len x y →
      StackCopy.SCertX n y (Guarded true s ret ptr len
        (Direct.UserCopy.Access.result x.ram true i x.regs[2] len) x) := by
  obtain ⟨n,run⟩ := StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.accessFileS
    h st i ctx.layout x.regs[2] len
  refine ⟨n+0,?_⟩
  intro y b
  refine StackCopy.RulesX.bind (m := 0) (keepX (run b.pc b.sp (b.proc.trans arg) b.buf b.bx b.mem)) ?_
  rintro z ⟨c,keep⟩
  exact .done (b.after h st c keep)

theorem buf_rxOut : StackCopy.RxOutAt buf :=
  SysTransition.rxOut_low (by unfold PrepCopy.Pipe.buf; decide)

theorem copyTC (hw : valid w) (Ci : C → i ≠ 0) (file : Bool) (st : Stack s) (ctx : Resident m i)
    (va len : Addr) (size : len.toNat ≤ 4096) :
    ∃ n, ∀ {x : View}, x.pc = copyPC file → Source m i s va len x →
      TrackC w C i n x (Copied file i s va len x) := by
  obtain ⟨n,run⟩ := StackCopy.UserCopy.Bulk.copyOutEntry hw m i va len
  refine ⟨1+((n+1)+tests file),?_⟩
  intro x pc src
  refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.send
      st pc src.sp) phys_kstack) ?_
  intro u c
  have arg : Direct.UserCopy.Bulk.user (!true) u = buf :=
    (c.regs 2 (by decide) (by decide)).trans src.src
  have rdx : u.regs[2] = buf := by simpa [Direct.UserCopy.Bulk.user] using arg
  have low := src.low st ctx c size
  refine HighCert.ATrackC.bind (HighCert.ATrackC.journal_outside
    (run (q := buf) (src.request st ctx c) (fun _ _ => by rw [arg]; exact low.buffers _ true)
      (fun _ _ => low.journal fun write _ _ hit => ⟨write,hit⟩) Ci
      (fun _ j hj => SysTransition.low_private (by
        rw [PrepCopy.Pipe.buf_nat (show j < 4096 by omega)]
        omega))
      phys_kstack (fun p hp => by have := hp.bounds; omega)
      (fun j hj => SysTransition.PhysKeep.not_buf (by omega)) (fun _ _ => low.offKey hw)
      (by rw [rdx]; exact buf_rxOut))) ?_
  intro v r
  refine (HighCert.ATrackC.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.test_copy
      (file := file) r.pc) phys_kstack).weaken ?_
  intro y t
  exact ⟨u,v,c,r,t⟩

theorem pipe_transferTC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (p : Fin 16) (pos : 0 < n) (le : n ≤ 4096)
    (ok : permitted x i n = 0) (avail : n ≤ available x.ram p) :
    ∃ k, ∀ {y}, Guarded false s ret (delta p) (bump n) 0 x y →
      TrackC w C i k y (ReadStop true (Piped i p s ret n x)) := by
  have size : (bump n).toNat ≤ 4096 := by rw [bump,addr_nat (by omega)]; exact le
  obtain ⟨cost,run⟩ := copyTC hw Ci false st ctx x.regs[2] (bump n) size
  refine ⟨(4+(7*n+4))+cost,?_⟩
  intro y g
  refine HighCert.ATrackC.bind
    (HighCert.ATrackX.toC (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.buffer_ringTameP (p := p) (n := n) h st arg pos le g)) ?_
  rintro u ⟨b,_⟩
  refine (run b.pc b.src).weaken ?_
  intro z c
  exact b.beforeConsume h st (c.post st b.src) ok pos le avail

theorem pipe_positiveTC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (nz : x.regs[1] ≠ 0) (ne : available x.ram p ≠ 0) :
    ∃ pending k, ∀ {y}, Probe s x p y → TrackC w C i k y (ReadStop pending (PipeResult i p s ret x)) := by
  obtain ⟨k,run⟩ := guardPipeX h st ctx arg (delta p) (bump (amount x p))
  by_cases ok : permitted x i (amount x p) = 0
  · obtain ⟨t,go⟩ := pipe_transferTC hw Ci h st ctx arg p (amount_pos nz ne) (amount_le x p) ok (Nat.min_le_left _ _)
    refine ⟨true,2+(k+t),?_⟩
    intro y a
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) phys_kstack) ?_
    intro u b
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (run b) phys_kstack) ?_
    intro z g
    change Guarded false s ret (delta p) (bump (amount x p)) (permitted x i (amount x p)) x z at g
    rw [ok] at g
    refine (go g).weaken ?_
    intro w result
    refine result.weaken ?_
    intro u r
    simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_left ok] using r
  · refine ⟨false,2+(k+8),?_⟩
    intro y a
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_pipe a ne) phys_kstack) ?_
    intro u b
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (run b) phys_kstack) ?_
    intro z g
    refine (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Guarded.rejected g h st ok) phys_kstack).weaken ?_
    intro w result
    change PipeResult i p s ret x w
    simpa only [PipeResult,ite_eq_right nz,ite_eq_right ne,ite_eq_right ok] using result

theorem pipe_runTC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (slot : (object x.ram j).toNat = p.val) :
    ∃ pending k, ∀ {y : View}, y.pc = 0x2025a9 → Args s x j y →
      TrackC w C i k y (ReadStop pending (PipeResult i p s ret x)) := by
  by_cases nz : x.regs[1] = 0
  · refine ⟨false,12,?_⟩
    intro y pc a
    refine (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.pipe_zero pc (a.len.trans nz))) phys_kstack).weaken ?_
    rintro z ⟨r,mem⟩
    change PipeResult i p s ret x z
    rw [PipeResult,ite_eq_left nz]
    exact Stopped.spilled h st r mem
  by_cases ne : available x.ram p = 0
  · refine ⟨false,7+13,?_⟩
    intro y pc a
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz slot) phys_kstack) ?_
    intro u b
    refine (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Probe.empty b h st ne) phys_kstack).weaken ?_
    rintro z ⟨r,mem⟩
    change PipeResult i p s ret x z
    rw [PipeResult,ite_eq_right nz,ite_eq_left ne]
    exact Stopped.spilled h st r mem
  obtain ⟨pending,k,go⟩ := pipe_positiveTC hw Ci h st ctx arg nz ne
  exact ⟨pending,7+k,fun pc a =>
    HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.probe h st pc a nz slot) phys_kstack) fun _ b => go b⟩

theorem stoppedTC (h : Caller s ret x) (st : Stack s) (i : Fin 16)
    (run : StackCopy.SCertX n y (fun z => Returned s ret v x z ∧ z.ram = spill s x)) :
    TrackC w C i n y (ReadEffect i s ret x) :=
  (HighCert.ATrackC.ofStack run phys_kstack).weaken fun _ r => .stopped (Stopped.spilled h st r.1 r.2)

theorem non_file_tailTC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) (file : tag x.ram j ≠ 1) :
    ∃ pending k, ∀ {y : View}, y.pc = destination (tag x.ram j) → Args s x j y →
      TrackC w C i k y (ReadStop pending (ReadEffect i s ret x)) := by
  have used : Used i x j := ⟨d,fd,slot⟩
  by_cases dir : tag x.ram j = 2
  · refine ⟨false,10,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_left dir] at pc
    exact stoppedTC h st i (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.directory pc))
  by_cases pipe : tag x.ram j = 3
  · obtain ⟨p,obj,_,_,_⟩ := Direct.FsRun.active_pipe_load (j := j)
      fs.tables fs.balance fs.ends slot (.inl pipe)
    have field : (object x.ram j).toNat = p.val := obj
    obtain ⟨pending,k,run⟩ := pipe_runTC hw Ci h st ctx arg field
    refine ⟨pending,k,?_⟩
    intro y pc a
    rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_left pipe] at pc
    exact (run pc a).weaken fun _ q => q.weaken fun _ => ReadEffect.of_pipe used pipe field
  refine ⟨false,9,?_⟩
  intro y pc a
  rw [destination,ite_eq_right file,ite_eq_right dir,ite_eq_right pipe] at pc
  exact stoppedTC h st i (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.early h a.sp a.mem (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.invalid pc))

theorem file_copyTC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (j : Fin 128) :
    ∃ k, ∀ {y}, FileBuffer i s ret j x y → TrackC w C i k y (FileCopyResult i j s ret x) := by
  have le := actual_le x j
  have size : (bump (actual x j)).toNat ≤ 4096 := by rw [bump,addr_nat (by omega)]; exact le
  obtain ⟨n,run⟩ := copyTC hw Ci true st ctx x.regs[2] (bump (actual x j)) size
  by_cases ok : permitted x i (actual x j) = 0
  · refine ⟨n+11,?_⟩
    intro y b
    refine HighCert.ATrackC.bind (run b.pc b.src) ?_
    intro z c
    refine (HighCert.ATrackX.toC (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.Buffered.advanceTameP (j := j) b h st (c.post st b.src) ok)).weaken ?_
    intro u r
    rw [FileCopyResult,ite_eq_left ok]
    exact r
  · refine ⟨n+8,?_⟩
    intro y b
    refine HighCert.ATrackC.bind (run b.pc b.src) ?_
    intro z c
    refine (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Buffered.fault b h st (c.post st b.src) ok) phys_kstack).weaken ?_
    intro u r
    rw [FileCopyResult,ite_eq_right ok]
    exact r

theorem fetch_fileTC (hw : valid w) (st : Stack s) (ctx : Resident x.ram i)
    (src : FsRun.Read.Source w x (inode x.ram j))
    (g : FileReady s ret j x y) (c : FileCall s j y z) :
    TrackC w C i (readCost x j) z (FetchedFile s j x z) := by
  have lo := st.lo
  have hi := st.hi
  have base : (s-80).toNat = s.toNat-80 := st.sub_nat 80 (by decide)
  have stack : FsRun.Read.Stack (s-80) := ⟨by omega,by omega⟩
  have here := source_after (y := z) src (after_call st g c) (after_present g c)
  have same := same_request st g c src.bound
  have obj : object y.ram j = object x.ram j := record_field (before_call st g) j 8 32 (by decide)
  have arg : z.regs[7].setWidth 32 = BitVec.ofNat 32 (inode x.ram j) := by
    rw [c.inode,obj,inode,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  have size : z.regs[1].toNat ≤ 4096 := by
    rw [c.size,g.bx,clamped]; unfold count; omega
  have target := c.target
  have sp := c.sp
  rw [← Stack.call_addr] at sp target
  have dst := FsRun.Read.Destination.kbuf (i := inode x.ram j) stack c.dst size
    (fun p hp => after_present g c p (ctx.present p hp))
  have area : Inside Workspace (0x629980 : Addr) (FsRun.Read.length z (inode x.ram j)) := by
    rcases dst.region with ⟨_,area⟩ | ⟨_,hi⟩
    · exact area
    · exact absurd hi (by decide)
  have len := FsRun.Read.length_request z (inode x.ram j)
  have run := StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.FsRun.Read.public_readTameP (C := C) hw (K := PhysKeep) (D := fun _ => False)
    (J := UserCopy.Bulk.slotStores true i) here stack c.pc sp arg (by decide) target
    (fun _ => ⟨dst,FsRun.Read.Stores.low area⟩) phys_kstack
    (fun k hk => SysTransition.PhysKeep.not_buf (show k < 4096 by omega))
    (by change 0x629980 + _ ≤ _; omega)
  rw [same.cost_eq here] at run
  exact (HighCert.ATrackX.toC run).weaken fun _ r => ⟨r,same.len⟩

theorem buffer_fileTC (hw : valid w) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (src : FsRun.Read.Source w x (inode x.ram j))
    (g : FileReady s ret j x y) :
    TrackC w C i (5+(readCost x j+5)) y (FileBuffer i s ret j x) := by
  have pc : y.pc = 0x2026ba := g.pc.trans (ite_eq_left rfl)
  refine HighCert.ATrackC.bind
    (HighCert.ATrackX.toC (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysTransition.PhysLocal.Kernel.Proofs.Direct.SlotModel.SysRead.call_fileTameP (j := j) st pc g.sp g.ptrReg)) ?_
  intro z c
  refine HighCert.ATrackC.bind (fetch_fileTC hw st ctx src g c) ?_
  intro u r
  exact HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.FetchedFile.args r h st g c arg) phys_kstack

theorem file_runTC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (src : FsRun.Read.Source w x (inode x.ram j)) :
    ∃ k, ∀ {y : View}, y.pc = 0x202672 → Args s x j y →
      TrackC w C i k y (FileResult i j s ret x) := by
  by_cases bad : mode x.ram j = 1
  · refine ⟨13,?_⟩
    intro y pc a
    refine (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.write_only h st pc a bad) phys_kstack).weaken ?_
    rintro z ⟨back,mem⟩
    rw [FileResult,ite_eq_left bad]
    exact Stopped.spilled h st back mem
  obtain ⟨k,run⟩ := guardFileX h st ctx arg (openFileAddr lm j.val) (bump (count x))
  by_cases ok : permitted x i (count x) = 0
  · obtain ⟨n,go⟩ := file_copyTC hw Ci h st ctx j
    refine ⟨4+(k+((5+(readCost x j+5))+n)),?_⟩
    intro y pc a
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_file h st pc a bad) phys_kstack) ?_
    intro z b
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (run b) phys_kstack) ?_
    intro u g
    change Guarded true s ret (openFileAddr lm j.val) (bump (count x))
      (permitted x i (count x)) x u at g
    rw [ok] at g
    refine HighCert.ATrackC.bind (buffer_fileTC hw h st ctx arg src g) ?_
    intro v f
    refine (go f).weaken ?_
    intro t r
    rw [FileResult,ite_eq_right bad,ite_eq_left ok]
    exact r
  · refine ⟨4+(k+8),?_⟩
    intro y pc a
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.before_file h st pc a bad) phys_kstack) ?_
    intro z b
    refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (run b) phys_kstack) ?_
    intro u g
    refine (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Guarded.rejected g h st ok) phys_kstack).weaken ?_
    intro t r
    rw [FileResult,ite_eq_right bad,ite_eq_right ok]
    exact r

theorem selectedTC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val)
    (slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1) :
    ∃ pending k, ∀ {y : View}, y.pc = destination (tag x.ram j) → Args s x j y →
      TrackC w C i k y (ReadStop pending (ReadEffect i s ret x)) := by
  have used : Used i x j := ⟨d,fd,slot⟩
  by_cases file : tag x.ram j = 1
  · have src := fs.inode_source (x := x) slot file
    obtain ⟨k,run⟩ := file_runTC hw Ci (j := j) h st ctx arg src
    refine ⟨false,k,?_⟩
    intro y pc a
    rw [destination,ite_eq_left file] at pc
    exact (run pc a).weaken fun _ => ReadEffect.of_file used file
  exact non_file_tailTC hw Ci h st ctx fs arg fd slot file

theorem in_tableTC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) (fd : x.regs[6] = bump d.val) :
    ∃ pending n, TrackC w C i n x (ReadStop pending (ReadEffect i s ret x)) := by
  let num := (memLoad x.ram (fdAddr lm i d) 16).toNat
  by_cases valid : 0 < num ∧ num ≤ 128
  · let j : Fin 128 := ⟨num-1,by omega⟩
    have slot : (memLoad x.ram (fdAddr lm i d) 16).toNat = j.val+1 := by
      change num = num-1+1
      omega
    obtain ⟨pending,k,run⟩ := selectedTC hw Ci (j := j) h st ctx fs arg fd slot
    exact ⟨pending,_,HighCert.ATrackC.bind (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.branch (j := j) h st arg fd slot) phys_kstack)
      fun _ a => run a.1 a.2⟩
  exact ⟨false,27,stoppedTC h st i (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.missing h st arg fd valid)⟩

theorem postTC {pending : Bool} (proof : TrackC w C i n x (ReadStop pending (ReadEffect i s ret x))) : TrackC w C i n x (ReadStop pending (Post i s ret x)) :=
  (HighCert.ATrackC.keep proof).weaken fun _ r => r.1.post r.2

theorem sys_readTameC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (fs : Files w x.ram) (arg : x.regs[7] = proc lm i) :
    ∃ pending n, TrackC w C i n x (ReadStop pending (Post i s ret x)) := by
  by_cases small : x.regs[6].toNat < 32
  · let d : Fin 32 := ⟨_,small⟩
    have fd : x.regs[6] = bump d.val := by
      change x.regs[6] = BitVec.ofNat 64 x.regs[6].toNat
      rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    obtain ⟨pending,n,run⟩ := in_tableTC hw Ci h st ctx fs arg fd
    exact ⟨pending,n,postTC run⟩
  have run := StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.SysRead.Secure.above_limitS h st
    (Nat.le_of_not_gt small)
  exact ⟨false,_,postTC (stoppedTC h st i (StackCopy.RulesX.bind (m := 0) run fun _ r => .done ⟨r.1,r.2.1⟩))⟩

end Secure
end Kernel.Proofs.Direct.SlotModel.SysRead
