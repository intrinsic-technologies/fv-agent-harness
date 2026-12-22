import Kernel.Proofs.ProcessOutRenameStores

namespace Kernel.Proofs.Direct.ProcessOutside.RenameRun
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (poolWords RuntimeTables)
open Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove (detached)
open Kernel.Proofs.Registry.PC
open Kernel.Proofs.Registry.PC.Avoid (markOther)
open Kernel.Proofs.Registry.PC.Mx (unchanged)
open Direct.LoaderBoundary (AvoidCert)
open SlotModel SlotModel.FsRun SlotModel.FsRun.Rename
open SlotModel.FsRun.Paths (PathResultF)
open SlotModel.FsRun.Paths.Remove (Room Change)
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
set_option pp.structureInstances false

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {x v : View} {o t d : Nat}

theorem Steps.call {pc : Addr} {d : BitVec 32} {cost : Nat} {Q : View → Prop}
    (site : Avoid.OtherSite pc (SlotModel.Form.call d)) (dest ret : Addr)
    (hd : pc+5+d.signExtend 64 = dest) (hf : pc+5 = ret) (low : dest.toNat < 2^30)
    (ip : x.pc = pc) (safe : Inside SlotModel.Workspace (x.sp-8) 8)
    (log : LoaderBoundary.Avoids ResolveWalk.kept (Write.store (x.sp-8) ret).journal)
    (cont : Steps cost ⟨dest,x.put 4 (x.sp-8),x.flags,memStore x.ram (x.sp-8) ret⟩ Q) :
    Steps (cost+1) x Q := by
  have first : ResolveWalk.Cert 1 x (fun y => Steps cost y Q) :=
    AvoidCert.call site dest ret hd hf low ip safe log (.done cont)
  rw [Nat.add_comm]
  exact (quiet first).bind fun _ h => h

theorem release (put : InodePut) (lo : 4 ≤ t) (ht : t < 256) (old : RuntimeTables w n) {y : View}
    (pc : y.pc = 0x2032e0) (sp : y.regs[4] = 0x123fed8)
    (arg : y.regs[7].setWidth 32 = BitVec.ofNat 32 t)
    (ram : y.ram = memStore (detached n t) 0x123fed8 (0x204cd7#64)) {bp : Addr}
    (hbp : y.regs[5] = bp) :
    Steps (Direct.FsRecovery.Inode.cost (memStore (detached n t) 0x123fed8 (0x204cd7#64))
      0x123fed8 bp t) y (fun z => z.pc = 0x204cd7 ∧ z.regs[4] = 0x123fee0 ∧
        KeepsRegs [0,1,2,4,6,7] y.regs z.regs ∧ Change t 0x123fed8 n z.ram ∧
        z.ram = SlotModel.FsRecovery.Inode.output (memStore (detached n t) 0x123fed8 (0x204cd7#64))
          0x123fed8 bp t) := by
  have room : Room 0x123fed8 := ⟨by decide,by decide⟩
  have start : Change t 0x123fed8 n (memStore (detached n t) 0x123fed8 (0x204cd7#64)) :=
    (Change.detach n lo ht room).trans (Change.call _ t room 0x204cd7)
  have inv := (start.effect.tables old).boot.fs
  have run := put
    (words := poolWords) (dest := 0x204cd7#64) ht (by decide)
    (by rw [ram]; exact inv) room.stack (by decide) pc sp arg (by rw [ram]; exact word64_at _ _ _)
  have code := releasing lo ht run (Frame.refl _)
  rw [ram,hbp] at code
  refine code.weaken ?_
  rintro z ⟨out,exact⟩
  refine ⟨out.pc,by rw [out.sp]; rfl,out.regs,?_,exact⟩
  have e := out.effects
  rw [ram,hbp] at e
  exact start.trans (Change.put lo ht room e)

theorem invokePut (put : InodePut) (h : PutCall t n v) (lo : 4 ≤ t) (ht : t < 256) (old : RuntimeTables w n) :
    Steps (Direct.FsRecovery.Inode.cost (memStore (detached n t) 0x123fed8 (0x204cd7#64))
      0x123fed8 v.regs[5] t + 1) v (fun y => y.pc = 0x204cd7 ∧ y.regs[4] = 0x123fee0 ∧
        KeepsRegs [0,1,2,4,6,7] v.regs y.regs ∧ Change t 0x123fed8 n y.ram ∧
        y.ram = SlotModel.FsRecovery.Inode.output (memStore (detached n t) 0x123fed8 (0x204cd7#64))
          0x123fed8 v.regs[5] t) := by
  have sp8 : v.sp - 8 = 0x123fed8#64 := by simp [View.sp,View.reg,h.sp]
  refine Steps.call (markOther _ _ ip204cd2 rfl unchanged rfl) 0x2032e0 0x204cd7
    (by decide +kernel) rfl (by decide) h.pc ?_ ?_ ?_
  · rw [sp8]
    slot_guard []
  · rw [sp8]
    exact ResolveWalk.above (by decide) (by decide)
  rw [sp8]
  refine (release put lo ht old rfl (by simp [View.put]) (by simp [View.put,h.arg]) (by simp [h.ram])
    (by simp [View.put])).weaken ?_
  rintro z ⟨pc,sp,keep,ch,out⟩
  have first : KeepsRegs [0,1,2,4,6,7] v.regs (v.put 4 0x123fed8#64) := by
    intro j hj free
    simp at free
    simp (disch := omega) [View.put]
  exact ⟨pc,sp,first.trans keep,ch,out⟩

theorem moveInode (n : Ram) (lo : 4 ≤ o) (ho : o < 256) (hd : 3 ≤ d ∧ d < 256) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cd7 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      Steps cost x (PathResultF rs m) := by
  have room : Room 0x123fed8 := ⟨by decide,by decide⟩
  obtain ⟨cost,last,ch,run⟩ := copyName (parentRam n o d) lo ho room 60 (j := 0) rfl (by decide)
  have pch : Change o 0x123fed8 n (parentRam n o d) :=
    parentChange lo ho room (BitVec.ofNat 32 d) (by simp; omega)
  refine ⟨2+(cost+(2+7)),fun x h ram pc r15 r14 => ?_⟩
  have wr : Writing n o x := ⟨h.sp,h.bp,r15,ram⟩
  refine (writeParent lo hd wr pc ho r14).bind ?_
  rintro y ⟨ypc,ax,wy⟩
  refine (run y wy ypc ax).bind ?_
  rintro z ⟨zpc,zsp,zbp,zram⟩
  exact quiet (Kernel.Proofs.OutRenameReplay.Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Live.succeed
    (h.change ho (ram ▸ pch.trans ch) zsp zbp zram) zpc)

theorem replaceTarget (put : InodePut) (n : Ram) (lo : 4 ≤ t) (ht : t < 256) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : 3 ≤ d ∧ d < 256) (rt : RuntimeTables w n) :
    ∃ cost, ∀ x, Live rs m x → x.ram = n → x.pc = 0x204cc4 →
      x.regs[12] = BitVec.ofNat 64 (8296*t) → x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      Steps cost x (PathResultF rs m) := by
  let after := SlotModel.FsRecovery.Inode.output (memStore (detached n t) 0x123fed8 (0x204cd7#64))
    0x123fed8 0x123ff10 t
  obtain ⟨cost,run⟩ := moveInode (rs := rs) (m := m) after lo' ho hd
  refine ⟨2+((Direct.FsRecovery.Inode.cost (memStore (detached n t) 0x123fed8 (0x204cd7#64))
    0x123fed8 0x123ff10 t + 1)+cost),fun x h ram pc r12 bx r15 r14 => ?_⟩
  refine (unlinkTarget lo pc ht r12 bx h.sp).bind ?_
  rintro v ⟨call,vkeep⟩
  have vbp : v.regs[5] = 0x123ff10 := (vkeep 5 (by decide) (by decide)).trans h.bp
  have call' : PutCall t n v := by rw [← ram]; exact call
  have code := invokePut put call' lo ht rt
  rw [vbp] at code
  refine code.bind ?_
  rintro y ⟨ypc,ysp,ykeep,ch,yram⟩
  have keep := vkeep.mono (d := [0,1,2,4,6,7]) (by intro j hj; simp at hj ⊢; omega) |>.trans ykeep
  have ybp : y.regs[5] = 0x123ff10 := (ykeep 5 (by decide) (by decide)).trans vbp
  have live : Live rs m y := h.change ht (ram ▸ ch) ysp ybp rfl
  exact run y live yram ypc ((keep 15 (by decide) (by decide)).trans r15)
    ((keep 14 (by decide) (by decide)).trans r14)

theorem suffix (put : InodePut) (stop : RenameChecks.Stop rs m x) :
    ∃ cost, Steps cost x (PathResultF rs m) := by
  cases stop with
  | returned out => exact ⟨0,.done out⟩
  | move mv pc =>
    obtain ⟨cost,run⟩ := moveInode (rs := rs) (m := m) x.ram mv.lo mv.hi mv.parent
    exact ⟨cost,run x mv.live rfl pc mv.source mv.dest⟩
  | release mv pc lo ht rt addr idx =>
    obtain ⟨cost,run⟩ := replaceTarget (rs := rs) (m := m) put x.ram lo ht mv.lo mv.hi mv.parent rt
    exact ⟨cost,run x mv.live rfl pc addr idx mv.source mv.dest⟩

end Kernel.Proofs.Direct.ProcessOutside.RenameRun
