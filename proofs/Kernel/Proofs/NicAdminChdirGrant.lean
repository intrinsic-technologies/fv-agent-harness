import Kernel.Proofs.NicAdminChdirFree
import Kernel.Proofs.NicAdminChdirMode

namespace Kernel.Proofs.Direct.SlotModel.ProcessRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform
open Kernel.Spec.Guarantees
open Kernel.Proofs.Direct.ProcessRun Kernel.Proofs.KernelObjects.Ramfs
open Direct.LoaderBoundary (AvoidCert)
open Kernel.Proofs.Direct.SlotModel.SysTransition.History (stamp sameMx)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.structureInstances false

theorem protectedCwd (i : Fin 16) (v : BitVec 32) :
    Direct.LoaderBoundary.Avoids SysTransition.History.Protected
      (Write.store (fieldAddr i 724) v).journal := by
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  refine Direct.LoaderBoundary.Avoids.store
    (Direct.LoaderBoundary.LogCert.beforeMac (by rw [pos]; omega)) ?_ (by rw [pos]; omega)
  rw [pos]
  rintro p hp ((g | t) | files)
  · rcases g with cur | ⟨j,role⟩
    · unfold Window at hp cur
      omega
    · have := j.isLt
      unfold Window at hp role
      rcases Nat.lt_trichotomy j.val i.val with lt | eq | gt <;> omega
  · unfold BootPT.area at t
    unfold Window at hp
    omega
  · rcases files with ⟨w,fd⟩ | tables
    · have := w.isLt
      unfold Window at hp fd
      rcases Nat.lt_trichotomy w.val i.val with lt | eq | gt <;> omega
    · unfold Window at hp
      omega

def chdirIncRam (m : Ram) (i : Fin 16) (n : Nat) : Ram :=
  memStore (memStore m (inodeAddr n + 32) (inoRefs m n + 1)) (fieldAddr i 724) (BitVec.ofNat 32 n)

def chdirStoreRam (m : Ram) (i : Fin 16) (n o : Nat) : Ram :=
  memStore (chdirIncRam m i n) (inodeAddr o + 32) (inoRefs (chdirIncRam m i n) o - 1)

def chdirClearRam (r : Ram) (o : Nat) : Ram := clearSlot r o

theorem chdirStoreRam_refs (m : Ram) (i : Fin 16) (n o : Nat) :
    inoRefs (chdirStoreRam m i n o) o = inoRefs (chdirIncRam m i n) o - 1 := by
  unfold chdirStoreRam inoRefs
  exact read_back _ _ _ (by decide) (by decide)

structure ChdirFrame (rs : Direct.ProcessRun.Regs) (m : Ram) : Prop where
  bx : memLoad m 0x123ff08 64 = rs[3]
  rbp : memLoad m 0x123ff10 64 = rs[5]
  ret : memLoad m 0x123ff18 64 = 0x200cae

theorem ChdirFrame.ofBack {rs : Direct.ProcessRun.Regs} {y : View} (h : ChdirBack rs y) :
    ChdirFrame rs y.ram :=
  ⟨h.bx,h.rbp,h.ret⟩

theorem ChdirFrame.of {rs : Direct.ProcessRun.Regs} {m m' : Ram} (fr : ChdirFrame rs m)
    (same : ∀ a : Addr, 0x123ff08 ≤ a.toNat → a.toNat + 8 ≤ 0x123ff20 →
      memLoad m' a 64 = memLoad m a 64) :
    ChdirFrame rs m' :=
  ⟨(same _ (by decide) (by decide)).trans fr.bx,(same _ (by decide) (by decide)).trans fr.rbp,
    (same _ (by decide) (by decide)).trans fr.ret⟩

theorem chdirStoreRam_same (m : Ram) (i : Fin 16) {n o : Nat} (hn : n < 256) (hoo : o < 256) :
    ∀ a : Addr, 0x123ff08 ≤ a.toNat → a.toNat + 8 ≤ 0x123ff20 →
      memLoad (chdirStoreRam m i n o) a 64 = memLoad m a 64 := by
  intro a lo hi
  have b1 := inodeAddr_bounds hn
  have b2 := inodeAddr_bounds hoo
  have f1 : (inodeAddr n + 32).toNat = (inodeAddr n).toNat + 32 :=
    fieldAddr_toNat hn (c := 32) (by decide)
  have f2 : (inodeAddr o + 32).toNat = (inodeAddr o).toNat + 32 :=
    fieldAddr_toNat hoo (c := 32) (by decide)
  have pos := field_nat i (off := 724) (by decide)
  have := i.isLt
  unfold chdirStoreRam chdirIncRam
  rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_]
  all_goals unfold Separate; omega

theorem chdirClearRam_same (r : Ram) {o : Nat} (hoo : o < 256) :
    ∀ a : Addr, 0x123ff08 ≤ a.toNat → a.toNat + 8 ≤ 0x123ff20 →
      memLoad (chdirClearRam r o) a 64 = memLoad r a 64 := by
  intro a lo hi
  have b := inodeAddr_bounds hoo
  have f8 : (inodeAddr o + 8).toNat = (inodeAddr o).toNat + 8 :=
    fieldAddr_toNat hoo (c := 8) (by decide)
  have f16 : (inodeAddr o + 16).toNat = (inodeAddr o).toNat + 16 :=
    fieldAddr_toNat hoo (c := 16) (by decide)
  have f40 : (inodeAddr o + 40).toNat = (inodeAddr o).toNat + 40 :=
    fieldAddr_toNat hoo (c := 40) (by decide)
  unfold chdirClearRam clearSlot
  rw [read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,read_past _ _ _ _ _ ?_,
    read_past _ _ _ _ _ ?_]
  all_goals unfold Separate; omega

theorem chdirWalk_same {words o : Nat} {m s t : Ram} (hoo : o < 256)
    (scan : KernelTables.RuntimeInode.Release.Scan words m o 2048 s t) :
    ∀ a : Addr, 0x123ff08 ≤ a.toNat → a.toNat + 8 ≤ 0x123ff20 →
      memLoad t a 64 = memLoad s a 64 := by
  intro a lo hi
  have b := inodeAddr_bounds hoo
  refine scan.frame.load_above (hi := 0x629300) ?_ (by omega) (by omega)
  intro w hw
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hw
  rcases hw with rfl | rfl
  · show (inodeAddr o).toNat + 104 + 8192 ≤ 0x629300
    omega
  · show 0x429300 + 0x200000 ≤ 0x629300
    omega

theorem chdirScanInit {words o : Nat} {m : Ram} (inv : RamfsInv words m) :
    KernelTables.RuntimeInode.Release.Scan words m o 0 m m :=
  ⟨Freed.init inv,fun _ _ _ => rfl,fun _ _ =>
    ⟨fun h => ⟨h,fun hs => by
      obtain ⟨_,hr,_⟩ := hs
      exact absurd hr (Nat.not_lt_zero _)⟩,fun h => h.1⟩⟩

theorem chdirOldZero {o : Nat} (hoo : o < 256) :
    (BitVec.ofNat 32 o).setWidth 64 = 0 ↔ o = 0 := by
  rw [← BitVec.toNat_inj,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  simp only [BitVec.reduceToNat]
  omega

theorem chdirHeldBranch (af : Bool) (a b : BitVec 32) :
    (if condHolds 5 (orSpec af a b).2 then (0x204e6a : Addr) else 0x204dfc) =
      if a ||| b = 0 then 0x204dfc else 0x204e6a := by
  change (if !(a ||| b == 0) then _ else _) = _
  by_cases h : a ||| b = 0
  · simp only [h,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  · have hb : (a ||| b == 0) = false := beq_eq_false_iff_ne.mpr h
    simp only [hb,Bool.not_false,↓reduceIte,h]

theorem chdirUnwindAtRam {rs : Direct.ProcessRun.Regs} {regs : Direct.ProcessRun.Regs}
    {fl : Addr} {m : Ram} (sp : regs[4] = 0x123ff00) (bx : memLoad m 0x123ff08 64 = rs[3])
    (rbp : memLoad m 0x123ff10 64 = rs[5]) (ret : memLoad m 0x123ff18 64 = 0x200cae) :
    SysTransition.History.Safe.Proof 4 ⟨0x204d4f,regs,fl,m⟩
      (fun z => ∃ u, ChdirReturned rs u z ∧ u.regs = regs ∧ u.ram = m) :=
  (chdirUnwind (y := ⟨0x204d4f,regs,fl,m⟩) ⟨rfl,sp,bx,rbp,ret⟩).weaken fun _ hz => ⟨_,hz,rfl,rfl⟩

structure ChdirSwapped (R : Ram) (i : Fin 16) (n o : Nat) (w : View) : Prop where
  pc : w.pc = 0x204dc9
  sp : w.regs[4] = 0x123ff00
  si : w.regs[6] = (BitVec.ofNat 32 o).setWidth 64
  ram : w.ram = chdirIncRam R i n

structure ChdirFront (R : Ram) (i : Fin 16) (n o : Nat) (w : View) : Prop where
  pc : w.pc = 0x204dde
  sp : w.regs[4] = 0x123ff00
  ax : w.regs[0] = BitVec.ofNat 64 (8296*o)
  cx : w.regs[1] = (inoRefs (chdirIncRam R i n) o - 1).setWidth 64
  si : w.regs[6] = (BitVec.ofNat 32 o).setWidth 64
  ram : w.ram = chdirStoreRam R i n o

theorem chdirTestOld {x : View} {o : Nat} (hoo : o < 256) (pc : x.pc = 0x204dde)
    (si : x.regs[6] = (BitVec.ofNat 32 o).setWidth 64) :
    SysTransition.History.Safe.Proof 2 x (fun y =>
      y.pc = (if o = 0 then 0x204e6a else 0x204de7) ∧ y.regs = x.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204dde rfl sameMx) with []
  refine AvoidCert.jcc32 (stamp _ _ SlotModel.ProcessRun.ip204de1 rfl sameMx) 0x204e6a
    0x204de7 (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,rfl,rfl⟩)
  simp only [StatusFlags.ofRFLAGS_store,Direct.PrepParams.test_je,beq_iff_eq,si,
    chdirOldZero hoo]
  all_goals first | rfl | simp

theorem chdirTestUsed {x : View} {o : Nat} (hoo : o < 256) (pc : x.pc = 0x204de7)
    (ax : x.regs[0] = BitVec.ofNat 64 (8296*o)) :
    SysTransition.History.Safe.Proof 3 x (fun y =>
      y.pc = (if inoId x.ram o = 0 then 0x204e6a else 0x204df4) ∧
        y.regs[2] = inodeAddr o ∧ KeepsRegs [2] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204de7 rfl sameMx) with
    [ax,Direct.FsRecovery.Inode.id_ea]
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204dee rfl sameMx) with
    [Direct.Form.cmpMem8]
  · exact (SlotModel.FsRecovery.Inode.first hoo).mono fun _ => Workspace.input
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204df2 rfl sameMx) 0x204e6a
    0x204df4 (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store]
    first
      | exact Direct.FsRecovery.Inode.cmp_zero _ _ _
      | (simp only [Direct.PrepParams.cmp_je,beq_iff_eq]; rfl)
      | (simp [Direct.PrepParams.cmp_je,inoId])
  · simp
  · intro k hk free
    have ne : 2 ≠ k := fun e => free (by simp [e])
    simp [ne]

theorem chdirTestHeld {x : View} {o : Nat} {c : BitVec 32} (hoo : o < 256)
    (pc : x.pc = 0x204df4) (ax : x.regs[0] = BitVec.ofNat 64 (8296*o))
    (cx : x.regs[1] = c.setWidth 64) :
    SysTransition.History.Safe.Proof 2 x (fun y =>
      y.pc = (if c ||| inoNlink x.ram o = 0 then 0x204dfc else 0x204e6a) ∧
        KeepsRegs [1] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204df4 rfl sameMx) with
    [SlotModel.FsRecovery.Close.orLoad32,ax,cx,Direct.FsRecovery.Inode.links_ea,zext32_low]
  · exact ((SlotModel.FsRecovery.Inode.inode hoo).sub 28 4 (by decide)).mono
      fun _ => Workspace.input
  refine AvoidCert.jcc (stamp _ _ SlotModel.ProcessRun.ip204dfa rfl sameMx) 0x204e6a
    0x204dfc (by decide +kernel) rfl (by decide) rfl (.done ⟨?_,?_,rfl⟩)
  · simp only [StatusFlags.ofRFLAGS_store]
    rw [chdirHeldBranch]
    simp [KernelObjects.Ramfs.inoNlink]
    split
    · simp_all
    · next h => exact (ite_eq_right h).symm
  · intro k hk free
    have ne : 1 ≠ k := fun e => free (by simp [e])
    simp [ne]

theorem chdirBeginFree {x : View} (pc : x.pc = 0x204dfc) :
    SysTransition.History.Safe.Proof 2 x (fun y => y.pc = 0x204e0c ∧ y.regs[6] = 0 ∧
      KeepsRegs [6] x.regs y.regs ∧ y.ram = x.ram) := by
  apply AvoidCert.atPc pc
  slot_avoid_step (stamp _ _ SlotModel.ProcessRun.ip204dfc rfl sameMx) with
    [Direct.Form.xor_self]
  refine AvoidCert.jump (stamp _ _ SlotModel.ProcessRun.ip204dfe rfl sameMx) 0x204e0c
    (by decide +kernel) (by decide) rfl ?_
  apply AvoidCert.done
  refine ⟨rfl,?_,?_,rfl⟩
  · simp
  · intro k hk free
    have ne : 6 ≠ k := fun e => free (by simp [e])
    simp [ne]

end Kernel.Proofs.Direct.SlotModel.ProcessRun
