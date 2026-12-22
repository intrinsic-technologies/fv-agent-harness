import Kernel.Proofs.ProcessPipeCallReadBody

namespace Kernel.Proofs.Direct.SlotModel.SysRead.Suspended
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.Guarantees
open Kernel.Spec.Guarantees.Transport Kernel.Spec.PageTable
open scoped X86.Machine.Hardware
open Kernel.Spec.World Kernel.Spec.Layout Kernel.Spec.Statement
open Kernel.Proofs.Direct.PrepCopy.Pipe (buf)
open Kernel.Proofs.Direct.SlotModel.SysTransition (PhysKeep phys_kstack)
open Kernel.Proofs.Direct.ProcessPipeCall (Track target)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

local notation "lm" => KernelLinkMap.pinned

variable {w : InitialWorld} {C : Prop} {m r : Ram} {i : Fin 16} {s ret v : Addr} {x y z : View}
  {n : Nat} {j : Fin 128} {d : Fin 32}

private theorem mapped (st : Stack s) (tree : UserState.Tree m i)
    (fr : Frame (stable s) m r) {d : Nat} {a : Addr}
    (hit : userByteAddress r i d true a) : userByteAddress m i d true a := by
  have tables : Frame (c6iMetalLayout.slotTables i).contains m r := by
    refine fr.mono ?_
    intro q hq
    have lo := Nat.le_trans (BootPT.slot_bounds i).1 hq.1
    have := st.hi
    unfold stable Window
    omega
  have eq : walkUserVa r (c6iMetalLayout.slotPml4 i) d =
      walkUserVa m (c6iMetalLayout.slotPml4 i) d := tree.holds.walk_frame tables _ _ _ _
  unfold userByteAddress at hit
  rw [eq] at hit
  exact hit

private theorem fileOut (hw : valid w) (Ci : C → i ≠ 0) (st : Stack s) (ctx : Resident m i)
    (va : Addr) (le : n ≤ 4096) :
    ∃ cost, ∀ {x : View}, x.pc = copyPC true → Source m i s va (bump n) x →
      Track w C m i va n cost x (Copied true i s va (bump n) x) := by
  have size : (bump n).toNat ≤ 4096 := by rw [bump,addr_nat (by omega)]; exact le
  obtain ⟨k,run⟩ := StackCopy.UserCopy.Bulk.copyOutEntry hw m i va (bump n)
  refine ⟨1+((k+1)+tests true),?_⟩
  intro x pc src
  refine HighCert.ATrackC.bind (HighCert.ATrackC.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.send
      st pc src.sp) phys_kstack) ?_
  intro a call
  have arg : Direct.UserCopy.Bulk.user (!true) a = buf :=
    (call.regs 2 (by decide) (by decide)).trans src.src
  have rdx : a.regs[2] = buf := by simpa [Direct.UserCopy.Bulk.user] using arg
  have low := src.low st ctx call size
  have log : ∀ q v, Direct.UserCopy.Bulk.journal true a.ram i va buf (bump n).toNat q v →
      target m i va n q v := by
    rintro q v ⟨d,hd,hit,_⟩
    rw [bump,addr_nat (by omega)] at hd
    exact ⟨d,hd,mapped st ctx.tree (src.stored st call) hit⟩
  refine HighCert.ATrackC.bind
    (run (q := buf) (src.request st ctx call) (fun _ _ => by rw [arg]; exact low.buffers _ true)
      (fun _ _ => log) Ci
      (fun _ j hj => SysTransition.low_private (by
        rw [PrepCopy.Pipe.buf_nat (show j < 4096 by omega)]
        omega))
      phys_kstack (fun p hp => by have := hp.bounds; omega)
      (fun j hj => SysTransition.PhysKeep.not_buf (by omega)) (fun _ _ => low.offKey hw)
      (by rw [rdx]; exact Secure.buf_rxOut)) ?_
  intro v c
  refine (HighCert.ATrackC.ofStack
    (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.test_copy
      (file := true) c.pc) phys_kstack).weaken ?_
  intro y t
  exact ⟨a,v,call,c,t⟩

private theorem file_copyTC (hw : valid w) (Ci : C → i ≠ 0) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (j : Fin 128) :
    ∃ k, ∀ {y}, FileBuffer i s ret j x y → Track w C x.ram i x.regs[2] (actual x j) k y (FileCopyResult i j s ret x) := by
  have le := actual_le x j
  obtain ⟨n,run⟩ := fileOut hw Ci st ctx x.regs[2] le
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

private theorem fetch_fileTC (hw : valid w) (st : Stack s) (ctx : Resident x.ram i)
    (src : FsRun.Read.Source w x (inode x.ram j))
    (g : FileReady s ret j x y) (c : FileCall s j y z) :
    Track w C x.ram i x.regs[2] (actual x j) (readCost x j) z (FetchedFile s j x z) := by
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
    (J := ProcessPipeCall.target x.ram i x.regs[2] (actual x j)) here stack c.pc sp arg (by decide) target
    (fun _ => ⟨dst,FsRun.Read.Stores.low area⟩) phys_kstack
    (fun k hk => SysTransition.PhysKeep.not_buf (show k < 4096 by omega))
    (by change 0x629980 + _ ≤ _; omega)
  rw [same.cost_eq here] at run
  exact (HighCert.ATrackX.toC run).weaken fun _ r => ⟨r,same.len⟩

private theorem buffer_fileTC (hw : valid w) (h : Caller s ret x) (st : Stack s) (ctx : Resident x.ram i)
    (arg : x.regs[7] = proc lm i) (src : FsRun.Read.Source w x (inode x.ram j))
    (g : FileReady s ret j x y) :
    Track w C x.ram i x.regs[2] (actual x j) (5+(readCost x j+5)) y (FileBuffer i s ret j x) := by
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
      Track w C x.ram i x.regs[2] (actual x j) k y (FileResult i j s ret x) := by
  by_cases bad : mode x.ram j = 1
  · refine ⟨13,?_⟩
    intro y pc a
    refine (HighCert.ATrackC.ofStack (StackCopyX.Local.Kernel.Proofs.Direct.SlotModel.StackCopy.Local.Kernel.Proofs.Direct.SlotModel.SysRead.write_only h st pc a bad) phys_kstack).weaken ?_
    rintro z ⟨back,mem⟩
    rw [FileResult,ite_eq_left bad]
    exact Stopped.spilled h st back mem
  obtain ⟨k,run⟩ := Secure.guardFileX h st ctx arg (openFileAddr lm j.val) (bump (count x))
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

end Kernel.Proofs.Direct.SlotModel.SysRead.Suspended
