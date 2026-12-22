import Kernel.Proofs.ProcessFileRegularCountFrame
import Kernel.Proofs.ProcessFilePoolDirectory
import Kernel.Proofs.AssemblySliceCostRelease

namespace Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
open X86 X86.Machine X86Proofs X86Proofs.Refine Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Spec.Statement Kernel.Spec.Guarantees Kernel.Proofs.Checked.Execution
open Kernel.Proofs.KernelObjects.Ramfs
open Kernel.Proofs.KernelObjects.FdPipe (openFile)
open ProcessView.Files (Description Inode)
open Kernel.Proofs.SymbolRegions
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000

theorem debit {m r : Ram} (old : account m) (lost : Nat → Prop)
    (effect : ∀ i, i < 256 → ProcessFilePool.Accounting.Debit m r i (lost i))
    (minus : ∀ u : Inode, 4 ≤ u.val → lost u.val → count r u + 1 = count m u)
    (same : ∀ u : Inode, 4 ≤ u.val → ¬ lost u.val → count r u = count m u) :
    account r := by
  refine ⟨?_,?_⟩
  · rw [(effect 0 (by decide)).ident (.inr (.inl rfl))]
    exact old.1
  intro u hi
  have h := effect u.val u.isLt
  obtain ⟨balance,live⟩ := old.2 u hi
  by_cases gone : lost u.val
  · have before := minus u hi gone
    have id := live (by omega)
    have e := balance id
    have countEq : (inoRefs r u.val).toNat = count r u := by
      rw [h.dec gone,BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega))]
      change (inoRefs m u.val).toNat - 1 = _
      omega
    refine ⟨fun _ => countEq,fun pos => ?_⟩
    have nz : inoRefs r u.val ≠ 0 := by
      intro z
      rw [z] at countEq
      change 0 = count r u at countEq
      omega
    rw [h.ident (.inr (.inr (.inl nz)))]
    exact id
  · rw [h.ident (.inl gone),h.same gone,same u hi gone]
    exact ⟨balance,live⟩

theorem descNat (m : Ram) (u : Inode) (k : Description) :
    desc m u k = if (openFile m k).refs ≠ 0 ∧
      ((openFile m k).kind = 1 ∨ (openFile m k).kind = 2) ∧
      (openFile m k).obj = u.val then 1 else 0 := by
  unfold desc
  rw [Kernel.Proofs.Registry.file_kind,Kernel.Proofs.Registry.file_obj]
  have one (x : BitVec 32) : x.toNat = 1 ↔ x = 1 :=
    ⟨fun h => BitVec.eq_of_toNat_eq h,fun h => by subst x; rfl⟩
  have two (x : BitVec 32) : x.toNat = 2 ↔ x = 2 :=
    ⟨fun h => BitVec.eq_of_toNat_eq h,fun h => by subst x; rfl⟩
  simp only [one,two]

theorem putAccount {m n : Ram} {s bp bx : Addr} {j : Description} {words : Nat}
    (old : account m) (h : SlotModel.FsRecovery.Close.PutEffect m s bp bx j words n)
    (room : SlotModel.FsRecovery.Close.Room s 40) : account n := by
  let lost := fun u : Nat => (openFile m j).refs = 1 ∧
    ((openFile m j).kind = 1 ∨ (openFile m j).kind = 2) ∧ (openFile m j).obj = u
  have refs := h.references room
  have diff (u : Inode) : count n u + desc m u j = count m u + desc n u j := by
    have rows := exchange (desc m u) (desc n u) j (by
      intro k ne
      rw [descNat,descNat,h.other room ne])
    have dirs : dir n u = dir m u := by
      funext v
      have st : SlotModel.Schedule.stateWord n v = SlotModel.Schedule.stateWord m v :=
        ProcessFilePool.Accounting.stateLow (h.low room) v
      unfold dir
      rw [st,ProcessFilePool.Accounting.cwdLow (h.low room) v]
    unfold count
    rw [dirs]
    omega
  apply debit old lost (fun _ hi => ProcessFilePool.Accounting.put hi h room)
  · intro u _ gone
    unfold lost at gone
    have step := diff u
    have before : desc m u j = 1 := by
      rw [descNat]
      exact ite_eq_left ⟨h.live,gone.2⟩
    have after : desc n u j = 0 := by
      have zero : (openFile n j).refs = 0 := by have := gone.1; omega
      rw [descNat]
      exact ite_eq_right (fun yes => yes.1 zero)
    rw [before,after,Nat.add_zero] at step
    exact step
  intro u _ keep
  have eq : desc m u j = desc n u j := by
    rw [descNat,descNat]
    by_cases zero : (openFile n j).refs = 0
    · have one : (openFile m j).refs = 1 := by omega
      exact Eq.trans (ite_eq_right (fun yes => keep ⟨one,yes.2⟩))
        (Eq.symm (ite_eq_right (fun yes => yes.1 zero)))
    obtain ⟨was,kind,obj⟩ := h.survivor room zero
    rw [kind,obj]
    simp only [was,zero,ne_eq,not_false_eq_true,true_and]
  have step := diff u
  rw [eq] at step
  exact Nat.add_right_cancel step

theorem dropAccount {x y : View} {i : Fin 16} {a : Addr} {words : Nat}
    (old : account x.ram) (ha : SlotModel.FaultDispatch.ExitStack a)
    (small : (SlotModel.ProcessRun.cwd x.ram i).toNat < 256)
    (active : 4 ≤ (SlotModel.ProcessRun.cwd x.ram i).toNat →
      SlotModel.Schedule.stateWord x.ram i = 1 ∨ SlotModel.Schedule.stateWord x.ram i = 2)
    (done : SlotModel.ProcessRun.DirectoryDone x i a words y) : account y.ram := by
  let lost := fun u : Nat => u = (SlotModel.ProcessRun.cwd x.ram i).toNat
  obtain ⟨files,dirs⟩ := ProcessFilePool.Accounting.directoryFields ha small done
  have state (v : Fin 16) :
      SlotModel.Schedule.stateWord y.ram v = SlotModel.Schedule.stateWord x.ram v :=
    ProcessFilePool.Accounting.directoryState ha small done v
  have diff (u : Inode) (hi : 4 ≤ u.val) :
      count y.ram u + dir x.ram u i = count x.ram u := by
    have rows : desc y.ram u = desc x.ram u := by
      funext k
      rw [descNat,descNat,files k]
    have slots := exchange (dir x.ram u) (dir y.ram u) i (by
      intro v ne
      unfold dir
      rw [state v,dirs v,ite_eq_right ne])
    have zero : dir y.ram u i = 0 := by
      unfold dir
      rw [dirs i,ite_eq_left rfl]
      apply ite_eq_right
      rintro ⟨_,bad⟩
      change 0 = u.val at bad
      omega
    rw [zero] at slots
    unfold count
    rw [rows]
    omega
  apply debit old lost (fun _ hu => ProcessFilePool.Accounting.directory hu ha small done)
  · intro u hi gone
    have step := diff u hi
    have one : dir x.ram u i = 1 := by
      unfold dir
      unfold lost at gone
      exact ite_eq_left ⟨active (by omega),gone.symm⟩
    rw [one] at step
    exact step
  intro u hi keep
  have step := diff u hi
  have zero : dir x.ram u i = 0 := by
    unfold dir
    exact ite_eq_right (fun yes => keep yes.2.symm)
  rw [zero,Nat.add_zero] at step
  exact step

theorem clearAccount {m : Ram} (old : account m) (i : Fin 16) (d : Fin 32) :
    account (SlotModel.FsRecovery.Close.clear m i d) := by
  refine stable ((SlotModel.FsRecovery.Close.clear_fixed m i d).mono ?_) old
  intro p hp
  have loc := FsRecovery.descriptor_nat i d
  unfold SlotModel.FsRecovery.Close.OffCell
  rcases hp with (inode | ⟨k,row⟩ | ⟨v,cwd⟩) | ⟨v,state⟩
  · omega
  · unfold Window at row
    omega
  · unfold Window at cwd
    omega
  · unfold Window at state
    omega

theorem saveAccount {m : Ram} {s : Addr} (old : account m)
    (st : FsRecovery.Inode.Stack s) (dest : Addr) :
    account (FsRecovery.Inode.saved m s dest) := by
  refine stable ?_ old
  intro p hp
  have := (inside hp).2
  have := st.prev
  unfold FsRecovery.Inode.Stack at st
  apply (FsRecovery.Inode.saved_frame st m dest).outside
  simp only [outside_cons,outside_nil]
  omega

theorem cellAccount {m n : Ram} {execOnly : Bool} {s bp : Addr}
    {i : Fin 16} {d : Fin 32} {words : Nat}
    (old : account m) (st : SlotModel.FsRecovery.Close.Room s 48)
    (h : SlotModel.FsRecovery.Close.CellEffect m execOnly s bp i d words n) :
    account n := by
  cases h with
  | kept => exact old
  | empty => exact clearAccount old i d
  | put _ _ effect =>
    exact putAccount (saveAccount (clearAccount old i d) (st.inode (by decide))
      (SlotModel.FsRecovery.Close.backPc execOnly)) effect
      (SlotModel.FsRecovery.Close.Room.next (n := 40) st)

theorem sweepAccount {m n : Ram} {execOnly : Bool} {s bp : Addr}
    {i : Fin 16} {words k : Nat}
    (old : account m) (st : SlotModel.FsRecovery.Close.Room s 48)
    (h : SlotModel.FsRecovery.Close.Sweep m execOnly s bp i words k n) :
    account n := by
  induction h with
  | zero => exact old
  | step _ _ effect ih => exact cellAccount ih st effect

theorem closeAllAccount {m n : Ram} {execOnly : Bool} {s bp r14 bx : Addr}
    {i : Fin 16} {words : Nat}
    (old : account m) (st : SlotModel.FsRecovery.Close.Room s 72)
    (h : SlotModel.FsRecovery.Close.Result m execOnly s bp r14 bx i words n) :
    account n := by
  have first := stable ((SlotModel.FsRecovery.Close.saved_three_low st m bp r14 bx).mono
    (fun _ hp => (inside hp).2)) old
  exact sweepAccount first st.loop h.sweep

theorem exitAccount {x z : View} {i : Fin 16} {a ret : Addr} (old : account x.ram)
    (live : active x.ram i) (ha : SlotModel.FaultDispatch.ExitStack a)
    (done : SlotModel.ProcessRun.Released x i a ret z) : account z.ram := by
  obtain ⟨y,hc,small,hd⟩ := done.trace
  have start : account (SlotModel.ProcessRun.closeRam x a) := by
    refine framed ((SlotModel.ProcessRun.close_frame ha x).mono ?_) old
    intro p hp win
    have := ha.lo
    have := ha.word
    unfold FsRun.Records at hp
    unfold Window at win
    omega
  have room := SlotModel.FsRecovery.Close.Room.next (n := 72) (SlotModel.ProcessRun.exit_room ha)
  have before := closeAllAccount start room hc.effect
  have eq : SlotModel.Schedule.stateWord y.ram i = SlotModel.Schedule.stateWord x.ram i :=
    ProcessFilePool.Accounting.handlesState ha hc
  refine dropAccount before ha small ?_ hd
  intro _
  rw [eq]
  exact live

end Kernel.Proofs.Direct.ProcessFiles.Regular.Holders
