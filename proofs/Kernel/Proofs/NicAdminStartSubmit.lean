import Kernel.Proofs.NicAdminMark
import Kernel.Proofs.NicAdminSpill

namespace Kernel.Proofs.Direct.NicAdmin.Submit
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout
open NicExec (GuardCert)
open EntryRestore.Nic
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 400000

variable {s ret a : Addr} {x : View} {h : Nat}

structure Start (s a : Addr) (h : Nat) (x y : View) : Prop where
  pc : y.pc = 0x209db9
  offset : y.regs[0] = bump (h*64)
  owner : y.regs[3] = 1
  sp : y.regs[4] = s-72
  bp : y.regs[5] = s-8
  base : y.regs[6] = 0x1601000
  cmd : y.regs[7] = a
  reply : y.regs[12] = x.regs[6]
  tag : y.regs[13] = bump h
  count : y.regs[14] = (x.regs[1].setWidth 32).setWidth 64
  limit : y.regs[15] = x.regs[2]
  keep : KeepsRegs [0,3,4,5,6,12,13,14,15] x.regs y.regs
  ram : y.ram = patch (Wait.spill s x) a h

theorem start (hs : Slot s) (pc : x.pc = 0x209d70) (sp : x.regs[4] = s)
    (di : x.regs[7] = a) (buf : Inside Workspace a 64) (high : 0x62a9dc ≤ a.toNat)
    (tail : memLoad x.ram 0x62a9e0 16 = BitVec.ofNat 16 h) (hh : h < 13) :
    GuardCert 25 x (Start s a h x) := by
  refine (save hs pc sp).bind (m := 17) fun u save => ?_
  have rd : memLoad u.ram 0x62a9e0 16 = BitVec.ofNat 16 h := by
    rw [save.ram]
    refine ((spill_frame hs x).load ?_).trans tail
    rcases hs with rfl | rfl | rfl <;> simp [Inside,Window] <;> intros <;> omega
  refine (arguments save.pc hh rd).bind (m := 12) fun v args => ?_
  refine (index args.pc hh args.ax).bind (m := 7) fun z ord => ?_
  have src : z.regs[7] = a := by
    rw [ord.keep 7 (by decide) (by decide),args.keep 7 (by decide) (by decide),
      save.keep 7 (by decide) (by decide),di]
  refine (mark ord.pc src ord.index ord.owner hh buf high).weaken fun y out => ?_
  have kept : KeepsRegs [0,3,13] v.regs y.regs :=
    (ord.keep.mono (by simp)).trans (out.keep.mono (by simp))
  refine ⟨out.pc,out.offset,(out.keep 3 (by decide) (by decide)).trans ord.owner,
    ?_,?_,(kept 6 (by decide) (by decide)).trans args.base,
    (out.keep 7 (by decide) (by decide)).trans src,?_,
    (out.keep 13 (by decide) (by decide)).trans ord.index,?_,?_,?_,?_⟩
  · rw [kept 4 (by decide) (by decide),args.keep 4 (by decide) (by decide),save.sp]
  · rw [kept 5 (by decide) (by decide),args.keep 5 (by decide) (by decide),save.bp]
  · rw [kept 12 (by decide) (by decide),args.reply,save.keep 6 (by decide) (by decide)]
  · rw [kept 14 (by decide) (by decide),args.count,save.keep 1 (by decide) (by decide)]
  · rw [kept 15 (by decide) (by decide),args.limit,save.keep 2 (by decide) (by decide)]
  · exact (save.keep.mono (by simp)).trans
      ((args.keep.mono (by simp)).trans (kept.mono (by simp)))
  · rw [out.ram,ord.ram,args.ram,save.ram]

def outside (s a p : Addr) : Prop := ¬ Window (s-48).toNat 48 p ∧ preserved a p

theorem Start.frame {y : View} (out : Start s a h x y) (hs : Slot s)
    (buf : Inside Workspace a 64) : Frame (outside s a) x.ram y.ram := by
  rw [out.ram]
  exact ((spill_frame hs x).mono (fun _ hp => hp.1)).trans
    ((patch_frame buf h _).mono (fun _ hp => hp.2))

theorem Start.saved {y : View} (out : Start s a h x y) (hs : Slot s)
    (buf : Inside Workspace a 64) (sep : s.toNat+8 ≤ a.toNat) (back : memLoad x.ram s 64 = ret) :
    Saved s ret x.regs y.ram := by
  rw [out.ram]
  apply (spill_saved hs back).frame hs
  apply (patch_frame buf h _).mono
  have lim := buf.1
  have loc : (s-48).toNat+56 = s.toNat+8 := by
    rcases hs with rfl | rfl | rfl <;> decide
  intro p hp
  unfold Window at hp
  unfold preserved Window
  constructor
  · omega
  · rintro rfl
    have off : (a+3).toNat = a.toNat+3 := addr_sum a 3 (by omega)
    omega

end Kernel.Proofs.Direct.NicAdmin.Submit
