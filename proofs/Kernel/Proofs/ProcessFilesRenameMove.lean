import Kernel.Proofs.ProcessFilesRenamePut

namespace Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
open X86 X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Platform Kernel.Spec.World
open Kernel.Proofs.Direct.ProcessRun (Regs)
open Kernel.Proofs.Direct.FsRun (RuntimeTables)
open Kernel.Proofs.Direct.SlotModel.FsRun.Paths.Remove (detached)
open Kernel.Proofs.Registry.PC
open Paths (PathResultF nameUpdate)
open Paths.Remove (Room Change)
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

variable {w : InitialWorld} {rs : Regs} {m n : Ram} {x : View} {o t d j : Nat}
  {P Q : Ram → Prop}

inductive NameStores (o : Nat) : Ram → Nat → Ram → Prop where
  | nul {a : Ram} {k : Nat} (small : k < 60) (zero : newByte a k = 0) :
      NameStores o a k (nameUpdate a o k 0)
  | limit (a : Ram) : NameStores o a 60 (nameUpdate a o 60 0)
  | step {a b : Ram} {k : Nat} (small : k < 60) (live : newByte a k ≠ 0)
      (rest : NameStores o (nameUpdate a o k (newByte a k)) (k+1) b) :
      NameStores o a k b

def Unchanged (n a : Ram) : Prop := a = n ∨ a = Child.callRam n

def Released (n : Ram) (t : Nat) (a : Ram) : Prop :=
  4 ≤ t ∧ t < 256 ∧ ∃ r, Unchanged n r ∧ Change t 0x123fed8 r a ∧
    Direct.FsRecovery.Inode.Effects Direct.FsRun.poolWords t
      (memStore (detached r t) 0x123fed8 (0x204cd7#64)) 0x123fed8 0x123ff10 a ∧
    a = SlotModel.FsRecovery.Inode.output (memStore (detached r t) 0x123fed8 (0x204cd7#64))
      0x123fed8 0x123ff10 t

def Edited (n : Ram) (o t d : Nat) (last : Ram) : Prop :=
  ∃ a, ((t = 0xffffffff ∧ a = n) ∨ Released n t a) ∧ NameStores o (parentRam a o d) 0 last

def Returned (rs : Regs) (m n : Ram) (P : Ram → Prop) (x : View) : Prop :=
  PathResultF rs m x ∧ ((x.regs[0].toInt < 0 ∧ Unchanged n x.ram) ∨
    (x.regs[0] = 0 ∧ P x.ram))

theorem Returned.map (h : Returned rs m n P x) (f : ∀ a, P a → Q a) : Returned rs m n Q x :=
  ⟨h.1,h.2.imp_right fun p => ⟨p.1,f _ p.2⟩⟩

theorem fail (h : Live rs m x) (pc : x.pc = 0x204b0e)
    (neg : x.regs[0].toInt < 0) (ram : Unchanged n x.ram) :
    PhysicalJournal.Cert 7 x (Returned rs m n P) := by
  have nb : x.regs[0] ≠ 0x4000000000000000 := by
    intro eq
    rw [eq] at neg
    exact absurd neg (by decide)
  exact (renameReturn pc h.sp h.saved h.ret).weaken fun _ ret =>
    ⟨ret.resultF nb h.effect,.inl ⟨by rw [ret.value]; exact neg,by rw [ret.ram]; exact ram⟩⟩

theorem invalid (h : Live rs m x) (pc : x.pc = 0x204bfb) (ram : x.ram = n) :
    PhysicalJournal.Cert (2+7) x (Returned rs m n P) := by
  refine (Rename.invalid pc).bind ?_
  rintro y ⟨ypc,ax,keep,mem⟩
  exact fail (h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) mem)
    ypc (by rw [ax]; decide) (.inl (mem.trans ram))

theorem succeed (h : Live rs m x) (pc : x.pc = 0x204d0c) (post : P x.ram) :
    PhysicalJournal.Cert (2+7) x (Returned rs m n P) := by
  refine (same pc).bind ?_
  rintro y ⟨ypc,ax,keep,mem⟩
  have live : Live rs m y := h.keep (keep 4 (by decide) (by decide)) (keep 5 (by decide) (by decide)) mem
  refine (renameReturn ypc live.sp live.saved live.ret).weaken ?_
  intro z ret
  exact ⟨ret.resultF (by rw [ax]; decide) live.effect,
    .inr ⟨ret.value.trans ax,by rw [ret.ram,mem]; exact post⟩⟩

theorem nameLoop (m : Ram) (lo : 4 ≤ o) (ho : o < 256) {s : Addr} (room : Room s)
    (fuel : Nat) (stop : j + fuel = 60) (hj : j < 60) :
    ∃ cost n, Change o s m n ∧ NameStores o m j n ∧
      ∀ x, Writing m o x → x.pc = 0x204ce0 → x.regs[0] = bump j →
        PhysicalJournal.Cert cost x (Moved n) := by
  induction fuel generalizing j m with
  | zero => omega
  | succ remaining ih =>
    by_cases nul : newByte m j = 0
    · refine ⟨3+2,_,nameChange lo ho room (Nat.le_of_lt hj) 0,.nul hj nul,
        fun x h pc ax => (h.probe pc ax hj).bind ?_⟩
      rintro y ⟨ip,atJ,_,r⟩
      exact r.finish (ip.trans (ite_eq_left nul)) atJ ho (Nat.le_of_lt hj)
    have written := nameChange (m := m) lo ho room (Nat.le_of_lt hj) (newByte m j)
    have advance : ∀ x, Writing m o x → x.pc = 0x204ce0 → x.regs[0] = bump j →
        PhysicalJournal.Cert (3+4) x (fun y =>
          y.pc = (if j+1 = 60 then 0x204cfc else 0x204ce0) ∧ y.regs[0] = bump (j+1) ∧
          Writing (nameUpdate m o j (newByte m j)) o y) := by
      intro x h pc ax
      refine (h.probe pc ax hj).bind ?_
      rintro y ⟨ip,atJ,cl,r⟩
      exact r.store (ip.trans (ite_eq_right nul)) atJ cl ho hj
    by_cases last : j+1 = 60
    · refine ⟨7+(1+2),_,written.trans (nameChange lo ho room (j := 60) (by decide) 0),
        .step hj nul (by rw [last]; exact .limit _),
        fun x h pc ax => (advance x h pc ax).bind ?_⟩
      rintro y ⟨ip,_,r⟩
      refine (r.limit (ip.trans (ite_eq_left last))).bind ?_
      rintro z ⟨endPc,atLimit,t⟩
      exact t.finish endPc atLimit ho (by decide)
    obtain ⟨cost,n,change,stores,run⟩ :=
      ih (j := j+1) (nameUpdate m o j (newByte m j)) (by omega) (by omega)
    refine ⟨7+cost,n,written.trans change,.step hj nul stores,fun x h pc ax => (advance x h pc ax).bind ?_⟩
    rintro y ⟨ip,atNext,r⟩
    exact run y r (ip.trans (ite_eq_right last)) atNext

theorem moveTail (a : Ram) (lo : 4 ≤ o) (ho : o < 256) (hd : d < 256)
    (post : ∀ last, NameStores o (parentRam a o d) 0 last → P last) :
    ∃ cost, ∀ x, Live rs m x → x.ram = a → x.pc = 0x204cd7 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (Returned rs m n P) := by
  have room : Room 0x123fed8 := ⟨by decide,by decide⟩
  obtain ⟨cost,last,ch,stores,run⟩ := nameLoop (parentRam a o d) lo ho room 60 (j := 0) rfl (by decide)
  have pch : Change o 0x123fed8 a (parentRam a o d) :=
    parentChange lo ho room (BitVec.ofNat 32 d) (by simp; omega)
  refine ⟨2+(cost+(2+7)),fun x h ram pc r15 r14 => ?_⟩
  have wr : Writing a o x := ⟨h.sp,h.bp,r15,ram⟩
  refine (wr.parent pc ho r14).bind ?_
  rintro y ⟨ypc,ax,wy⟩
  refine (run y wy ypc ax).bind ?_
  rintro z ⟨zpc,zsp,zbp,zram⟩
  exact succeed (h.change ho (ram ▸ pch.trans ch) zsp zbp zram) zpc (by rw [zram]; exact post last stores)

theorem putThenMove (r : Ram) (lo : 4 ≤ t) (ht : t < 256) (lo' : 4 ≤ o) (ho : o < 256)
    (hd : d < 256) (rt : RuntimeTables w r) (start : Unchanged n r) :
    ∃ cost, ∀ x, Live rs m x → x.ram = r → x.pc = 0x204cc4 →
      x.regs[12] = BitVec.ofNat 64 (8296*t) → x.regs[3] = (BitVec.ofNat 32 t).setWidth 64 →
      x.regs[15] = BitVec.ofNat 64 (8296*o) → x.regs[14] = (BitVec.ofNat 32 d).setWidth 64 →
      PhysicalJournal.Cert cost x (Returned rs m n (Edited n o t d)) := by
  let after := SlotModel.FsRecovery.Inode.output (memStore (detached r t) 0x123fed8 (0x204cd7#64))
    0x123fed8 0x123ff10 t
  obtain ⟨cost,run⟩ := moveTail (rs := rs) (m := m) (n := n)
    (P := fun last => NameStores o (parentRam after o d) 0 last) after lo' ho hd (fun _ p => p)
  refine ⟨2+((Direct.FsRecovery.Inode.cost (memStore (detached r t) 0x123fed8 (0x204cd7#64))
    0x123fed8 0x123ff10 t + 1)+cost),fun x h ram pc r12 bx r15 r14 => ?_⟩
  refine (clearTarget pc ht r12 bx h.sp).bind ?_
  rintro v ⟨call,vkeep⟩
  have vbp : v.regs[5] = 0x123ff10 := (vkeep 5 (by decide) (by decide)).trans h.bp
  have call' : PutCall t r v := by rw [← ram]; exact call
  have code := releaseCall call' lo ht rt
  rw [vbp] at code
  refine code.bind ?_
  rintro y ⟨ypc,ysp,ykeep,ch,eff,yram⟩
  have keep := vkeep.mono (d := [0,1,2,4,6,7]) (by intro j hj; simp at hj ⊢; omega) |>.trans ykeep
  have ybp : y.regs[5] = 0x123ff10 := (ykeep 5 (by decide) (by decide)).trans vbp
  have live : Live rs m y := h.change ht (ram ▸ ch) ysp ybp rfl
  refine (run y live yram ypc ((keep 15 (by decide) (by decide)).trans r15)
    ((keep 14 (by decide) (by decide)).trans r14)).weaken ?_
  intro z out
  exact out.map fun _ p => ⟨after,.inr ⟨lo,ht,r,start,by rw [yram] at ch; exact ch,
    by rw [yram] at eff; exact eff,rfl⟩,p⟩

end Kernel.Proofs.Direct.SlotModel.FsRun.Rename.Trace
