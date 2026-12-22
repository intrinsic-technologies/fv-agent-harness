import Kernel.Proofs.UserCopyRunStrRead
import Kernel.Proofs.UserCopyRunStrStore
import Kernel.Proofs.UserCopyRunMapping
import Kernel.Proofs.UserCopyRunTranslate
import Kernel.Proofs.HighCertSites
import Kernel.Proofs.HighCopyRanges

namespace Kernel.Proofs.Direct.UserCopy.Str
open X86 X86.Helpers X86.Machine X86Proofs Kernel.Spec Kernel.Spec.Layout Kernel.Spec.Platform
open Kernel.Spec.PageTable SlotMap
open scoped X86.Runtime.Syntax X86.Machine.Hardware
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000

variable {m : Ram} {i : Fin 16} {s va k p : Addr} {x y z : View}

theorem translated_byte (tree : UserState.Tree m i) (ne : UserMap.translatePA m i va ≠ 0) :
    userByteAddress m i va.toNat true (UserMap.translatePA m i va) := by
  by_cases small : UserMap.Small va
  · rcases tree.leaf4K (UserMap.dir va) (UserMap.idx va) small.dir_lt with absent | hit
    · have miss : memLoad m (UserMap.pte i va) 64 = 0 := WordAt.read absent
      exact (ne (by rw [UserMap.translatePA,ite_eq_left small,ite_eq_left miss])).elim
    · have ok : UserMap.Mapped m i va := hit
      rw [ok.translate small]
      exact ok.byte small tree.holds
  by_cases big : UserMap.Large i va
  · rcases tree.leaf2M (UserMap.largeDir va) (UserMap.largeIdx va) big.dir_lt with absent | hit
    · have miss : memLoad m (UserMap.pde i va) 64 = 0 := WordAt.read absent
      exact (ne (by rw [UserMap.translatePA,ite_eq_right small,ite_eq_left big,ite_eq_left miss])).elim
    · exact Leaf.large_byte big hit.2 tree.holds
  exact (ne (by rw [UserMap.translatePA,ite_eq_right small,ite_eq_right big])).elim

structure Translated (i : Fin 16) (s k p : Addr) (x y z : View) : Prop extends Live i s k x z where
  pc : z.pc = 0x205dfc
  result : z.regs[0] = p
  frame : Frame (Bulk.offCall s) y.ram z.ram

theorem Lookup.spill (a : Lookup i s k x y z) (data : CallData i s y.ram) :
    Frame (Bulk.offCall s) y.ram z.ram := by
  have lo := data.lo
  have sub := data.sub
  have top : (s-16).toNat+16 = s.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  rw [a.mem]
  refine (data.frame _).mono ?_
  intro q h
  unfold Bulk.offCall Window at h
  unfold Window
  omega

theorem translate (pc : y.pc = 0x205df0) (live : Live i s k x y)
    (data : CallData i s y.ram) (image : Frame (SlotInit.pages i) m y.ram) :
    Cert (3 + UserMap.translateCost m i (x.regs[2]+k)) y
      (Translated i s k (UserMap.translatePA m i (x.regs[2]+k)) x y) := by
  refine (lookup pc live data).bind ?_
  intro z a
  have first := a.spill data
  have pages : Frame (SlotInit.pages i) m z.ram := by
    refine image.trans (first.mono ?_)
    intro q h
    have := (BootPT.slot_bounds i).1
    have := data.hi
    have := data.sub
    have lo := data.lo
    unfold SlotInit.pages Window at h
    unfold Bulk.offCall Window
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp; omega
  have eq := UserMap.translate_frame (x.regs[2]+k) pages
  have run := UserMap.translate_leaf a.toTranslateCaller
  rw [eq.2] at run
  refine run.weaken ?_
  intro w t
  refine ⟨a.resume live t.sp t.regs,t.pc,t.result.trans eq.1,first.trans (t.frame.mono ?_)⟩
  intro q h
  unfold UserMap.offStack
  rw [show s-8#64-8#64 = s-16 by bv_kernel]
  unfold Bulk.offCall Window at h
  unfold Window
  omega

theorem read_track {D : Addr → Prop} {J : Addr → UInt8 → Prop} (a : Live i s k x y) (pc : y.pc = 0x205dfc) (pa : y.regs[0] = p)
    (inside : (c6iMetalLayout.slotRange i).contains p)
    (back : UserRun.SlotBacked y.ram i) : HighCert.Track D J 9 y (ByteAt i s k p x y) := by
  have lo : (c6iMetalLayout.slotBase i).toNat ≤ p.toNat := inside.1
  have hi : p.toNat + 1 ≤ (c6iMetalLayout.slotBase i).toNat + c6iMetalLayout.slotSize i := inside.2
  have high := (HighCopy.slot i lo hi).lo
  have data : HighCert.Read y.ram (HighCopy.kva p) p 1 := HighCopy.slot_region lo hi back
  have stable : HighCert.Dma p → D p := by unfold HighCert.Dma; omega
  refine HighCert.Track.bind (k := 1) (HighCert.Track.ofDirect (direct_map a pc pa high)) ?_
  intro u h
  obtain ⟨b,ip,ptr,mem⟩ := h
  refine HighCert.Track.memory (HighCert.ip205e1c p stable) ip ?_ (by intro _ _ _ h; contradiction) fun _ => ?_
  · change HighCert.Read u.ram (u.regs[2]+0) p 1
    simpa [mem,ptr] using data
  apply HighCert.Track.done
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩
  all_goals simp [HighCert.Form.read8,Effect.apply,Write.ram,View.put,gprNumber,
    AddrMode.tail,Disp.bytes,b.sp,b.bp,b.slot,b.va,b.len,b.pos,mem,ip]

end Kernel.Proofs.Direct.UserCopy.Str
