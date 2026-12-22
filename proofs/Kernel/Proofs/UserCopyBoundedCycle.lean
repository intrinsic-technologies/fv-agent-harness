import Kernel.Proofs.UserCopyBoundedMemcpy
import Kernel.Proofs.UserCopyBoundedLeaf
import Kernel.Proofs.UserCopyBoundedVa
import Kernel.Proofs.UserCopyRunSlotSuccess

namespace Kernel.Proofs.Direct.SlotModel.Bounded
open X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000

namespace UserCopy
namespace Bulk
open Kernel.Proofs.Direct.UserCopy.Bulk (memcpyRet outArg inArg count)
structure ToCopy (W : Addr → Prop) (wr : Bool) (s dptr sptr remain p : Addr) (x y : View) : Prop extends
    HighCopy.Args W (s-16) (memcpyRet wr) (outArg wr dptr p) (inArg wr sptr p)
      (count wr dptr sptr remain) y where
  mem : y.ram = memStore x.ram (s-8) (memcpyRet wr)
  bp : y.regs[5] = s+64
  bx : y.regs[3] = remain
  src : y.regs[14] = sptr
  dst : y.regs[15] = dptr
  pa : y.regs[12] = p
  size : y.regs[13] = bump (count wr dptr sptr remain)
end Bulk
end UserCopy

bounded_copy_rule UserCopy.Bulk.lookup using room
bounded_copy_rule UserCopy.Bulk.physical using plain
bounded_copy_rule UserCopy.Bulk.size using plain
bounded_copy_rule UserCopy.Bulk.copyCall using plain
bounded_copy_rule UserCopy.Bulk.ToCopy.resume using plain
bounded_copy_rule UserCopy.Bulk.advance using plain

namespace UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy (CallData)
open Kernel.Proofs.Direct.UserCopy.Bulk (Cursors loopPC lookupPC Translated vaOf offCall
  beforeCopy)
open Kernel.Proofs.Direct.UserMap (translatePA translateCost translate_frame)
structure Head (W : Addr → Prop) (m : Ram) (wr : Bool) (i : Fin 16) (s dst src len : Addr) (x : View) : Prop extends
    Cursors s dst src len x where
  pc : x.pc = loopPC wr
  slot : memLoad x.ram (s+12) 32 = BitVec.ofNat 32 i.val
  data : CallData i s x.ram
  hi : s.toNat + 80 ≤ 0x123fff8
  area : Inside (Workspace W) (s-16) 16
  image : Frame (SlotInit.pages i) m x.ram

structure Calling (W : Addr → Prop) (wr : Bool) (s dst src len p : Addr) (x z : View) : Prop where
  atCall : ∃ y, ToCopy W wr s dst src len p y z
  frame : Frame (offCall s) x.ram z.ram

variable {W : Addr → Prop} {m : Ram} {wr : Bool} {i : Fin 16} {s dst src len p : Addr} {x : View}

theorem translate (pc : x.pc = lookupPC wr) (c : Cursors s dst src len x)
    (slot : memLoad x.ram (s+12) 32 = BitVec.ofNat 32 i.val)
    (data : CallData i s x.ram) (hi : s.toNat + 80 ≤ 0x123fff8)
    (f : Frame (SlotInit.pages i) m x.ram) (area : Inside (Workspace W) (s-16) 16) :
    Cert W (3 + translateCost m i (vaOf wr dst src)) x
      (Translated wr s dst src len (translatePA m i (vaOf wr dst src)) x) := by
  refine (lookup pc c slot data hi (splitRoom area).1).bind ?_
  intro y a
  have run := UserMap.translate_leaf a.toTranslateCaller (splitRoom area).2
  rw [(translate_frame _ (a.unchanged data f)).2] at run
  exact run.weaken fun _ t => a.resume data f c t

end UserCopy.Bulk

bounded_copy_rule UserCopy.Bulk.ToCopy.frame using plain
bounded_copy_rule UserCopy.Bulk.Calling.invoke using plain
bounded_copy_rule UserCopy.Bulk.Calling.step using plain

namespace UserCopy.Bulk
open Kernel.Proofs.Direct.UserCopy (CallData)
open Kernel.Proofs.Direct.UserCopy.Bulk (vaOf beforeCopy)
open Kernel.Proofs.Direct.UserMap (translatePA)
variable {W : Addr → Prop} {m : Ram} {wr : Bool} {i : Fin 16} {s dst src len p : Addr} {x : View}
theorem prepare (h : Head W m wr i s dst src len x) (ne : len ≠ 0)
    (pa : translatePA m i (vaOf wr dst src) = p) (high : 2^32 ≤ p.toNat) :
    Cert W (beforeCopy m i (vaOf wr dst src)) x (Calling W wr s dst src len p x) := by
  have nz : p ≠ 0 := by intro eq; simp [eq] at high
  unfold beforeCopy
  refine (test h.pc h.toCursors).bind ?_
  intro t r
  have data : CallData i s t.ram := r.mem.symm ▸ h.data
  have slot : memLoad t.ram (s+12) 32 = BitVec.ofNat 32 i.val := r.mem.symm ▸ h.slot
  have image : Frame (SlotInit.pages i) m t.ram := r.mem.symm ▸ h.image
  refine (translate (r.pc.trans (ite_eq_right ne)) r.toCursors slot data h.hi image h.area).bind ?_
  intro v a
  refine (physical a.pc a.toCursors (a.result.trans pa)).bind ?_
  intro w b
  refine (size b nz).bind ?_
  intro y c
  refine (copyCall c high h.area).weaken ?_
  intro z call
  refine ⟨⟨v,call⟩,call.frame h.data ?_⟩
  rw [← r.mem]
  exact a.frame

end UserCopy.Bulk

bounded_copy_rule UserCopy.Bulk.cycle using plain
bounded_copy_rule UserCopy.Bulk.Request.space using plain
bounded_copy_rule UserCopy.Bulk.Progress.head using plain
bounded_copy_rule UserCopy.Bulk.Progress.done using plain
bounded_copy_rule UserCopy.Bulk.Progress.run using plain
bounded_copy_rule UserCopy.Bulk.loop using plain
bounded_copy_rule UserCopy.Bulk.success using plain
end Kernel.Proofs.Direct.SlotModel.Bounded
